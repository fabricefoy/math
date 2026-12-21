import KerrMetricAtlas

open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

theorem metric_middle_pole (e : PoleSign) (ψ : ℝ) (z : X)
    (hz : z ∈ (metricChart (.inr ψ)).target) :
    (metricChart (.inl e)) ((metricChart (.inr ψ)).symm z) =
      polePoint (z 0) (z 1) (z 2) (z 3) := by
  have ht : (modelLinear.symm z).2 ∈ (sphereMiddleChart ψ).target := by
    have h : modelLinear.symm z ∈ (productChart (.inr ψ)).target := by
      simpa [metricChart, PartialHomeomorph.trans_target] using hz
    exact h.2
  change modelLinear ((modelLinear.symm z).1,
    spherePolePairChart e ((sphereMiddleChart ψ).symm (modelLinear.symm z).2)) = _
  rw [middle_to_pole_formula e ψ _ ht.1]
  rfl

theorem derivative_on_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {w : F}
    (hf : DifferentiableAt ℝ f x)
    (hw : HasDerivAt (fun t : ℝ => f (x + t • v)) w 0) :
    fderiv ℝ f x v = w := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hf.hasFDerivAt
  have hh := hd.comp_hasDerivAt 0 hl
  exact hh.unique hw

theorem metric_middle_pole_derivative (e : PoleSign) (ψ : ℝ) (z v : X)
    (hz : z ∈ (metricChart (.inr ψ)).target)
    (hj : (metricChart (.inr ψ)).symm z ∈ (metricChart (.inl e)).source) :
    fderiv ℝ ((metricChart (.inl e)) ∘ (metricChart (.inr ψ)).symm) z v =
      poleVel (v 0) (v 1) (z 2) (z 3) (v 2) (v 3) := by
  have ht : z 2 * z 2 < 1 := by
    have h : modelLinear.symm z ∈ (productChart (.inr ψ)).target := by
      simpa [metricChart, PartialHomeomorph.trans_target] using hz
    exact h.2.1
  have hf : DifferentiableAt ℝ ((metricChart (.inl e)) ∘ (metricChart (.inr ψ)).symm) z :=
    (metricChart_transition_smooth (.inr ψ) (.inl e) z hz hj).differentiableAt (by simp)
  apply derivative_on_line hf
  have hl := polePoint_deriv (z 0) (z 1) (z 2) (z 3) (v 0) (v 1) (v 2) (v 3) ht
  have he : (fun t : ℝ => ((metricChart (.inl e)) ∘ (metricChart (.inr ψ)).symm)
      (z+t • v)) =ᶠ[𝓝 0]
      (fun t => polePoint (z 0+t*(v 0)) (z 1+t*(v 1)) (z 2+t*(v 2)) (z 3+t*(v 3))) := by
    have hc : ContinuousAt (fun t : ℝ => z+t • v) 0 := by fun_prop
    have hm : ∀ᶠ t : ℝ in 𝓝 0, z+t • v ∈ (metricChart (.inr ψ)).target :=
      hc (by simpa using (metricChart (.inr ψ)).open_target.mem_nhds hz)
    filter_upwards [hm] with t ht'
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using metric_middle_pole e ψ (z+t • v) ht'
  exact hl.congr_of_eventuallyEq he

theorem metric_middle_pole_overlap (e : PoleSign) (ψ : ℝ) (z v w : X)
    (hz : z ∈ (metricChart (.inr ψ)).target)
    (hj : (metricChart (.inr ψ)).symm z ∈ (metricChart (.inl e)).source) :
    (gluedMetric (.inl e)).g ((metricChart (.inl e)) ((metricChart (.inr ψ)).symm z))
      (fderiv ℝ ((metricChart (.inl e)) ∘ (metricChart (.inr ψ)).symm) z v)
      (fderiv ℝ ((metricChart (.inl e)) ∘ (metricChart (.inr ψ)).symm) z w) =
        (gluedMetric (.inr ψ)).g z v w := by
  have ht : (modelLinear.symm z).2 ∈ (sphereMiddleChart ψ).target := by
    have h : modelLinear.symm z ∈ (productChart (.inr ψ)).target := by
      simpa [metricChart, PartialHomeomorph.trans_target] using hz
    exact h.2
  have hs : z 2 * z 2 < 1 := ht.1
  have hn : z 2 ≠ 0 := by
    have h : 0 < e.val * z 2 := by
      have hh : (productChart (.inr ψ)).symm (modelLinear.symm z) ∈
          (productChart (.inl e)).source := by
        simpa [metricChart, PartialHomeomorph.trans_source] using hj
      have hh' := hh.2
      have hv := congrArg Prod.snd (middleWrite_val _ ht.1)
      change (sphereMiddleChart ψ).symm (modelLinear.symm z).2 ∈
        (spherePolePairChart e).source at hh'
      simp only [spherePolePairChart, PartialHomeomorph.trans_source] at hh'
      have hh'' := hh'.1
      change 0 < e.val * ((sphereMiddleChart ψ).symm (modelLinear.symm z).2).val.2 at hh''
      change 0 < e.val * (middleWrite (modelLinear.symm z).2).val.2 at hh''
      rw [hv] at hh''
      exact hh''
    intro he
    rw [he, mul_zero] at h
    exact (lt_irrefl _ h)
  have hzv (q : X) : ![q 0,q 1,q 2,q 3] = q := by
    funext i
    fin_cases i <;> rfl
  rw [metric_middle_pole e ψ z hz,
    metric_middle_pole_derivative e ψ z v hz hj,
    metric_middle_pole_derivative e ψ z w hz hj]
  change cornerConnection.g _ _ _ = cartConnection.g _ _ _
  simpa only [hzv] using
    pole_metric_middle (z 0) (z 1) (v 0) (v 1) (z 2) (z 3) (v 2) (v 3)
      (w 0) (w 1) (w 2) (w 3) hn hs

#print axioms metric_middle_pole
#print axioms metric_middle_pole_derivative
#print axioms metric_middle_pole_overlap
end KKM.KerrBolt
