import KerrOverlapReverse

open KKM KKM.Kerr KKM.GaussLemma
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

noncomputable def angleChange (φ θ : ℝ) : ℝ :=
  φ + Real.arctan (Real.sin (θ-φ) / Real.cos (θ-φ))

theorem angleChange_deriv (φ θ : ℝ) (h : Real.cos (θ-φ) ≠ 0) :
    HasDerivAt (angleChange φ) 1 θ := by
  have ht : HasDerivAt (fun t : ℝ => t-φ) 1 θ := (hasDerivAt_id θ).sub_const φ
  have hs := ht.sin
  have hc := ht.cos
  have hh := ((hs.div hc h).arctan).const_add φ
  have he : (1 / (1+(Real.sin (θ-φ) / Real.cos (θ-φ))^2)) *
      ((Real.cos (θ-φ)*1*Real.cos (θ-φ) -
        Real.sin (θ-φ)*(-Real.sin (θ-φ)*1)) / Real.cos (θ-φ)^2) = 1 := by
    have ht' := Real.sin_sq_add_cos_sq (θ-φ)
    field_simp
    nlinarith only [ht']
  change HasDerivAt (fun t => φ + Real.arctan (Real.sin (t-φ) / Real.cos (t-φ))) _ θ
  convert hh using 1
  simpa only [Function.comp_apply, Pi.div_apply, one_mul] using he.symm

theorem metric_middle_middle (φ ψ : ℝ) (z : X)
    (hz : z ∈ (metricChart (.inr ψ)).target) :
    (metricChart (.inr φ)) ((metricChart (.inr ψ)).symm z) =
      ![z 0,z 1,z 2,angleChange φ (z 3)] := by
  have ht : (modelLinear.symm z).2 ∈ (sphereMiddleChart ψ).target := by
    have h : modelLinear.symm z ∈ (productChart (.inr ψ)).target := by
      simpa [metricChart, PartialHomeomorph.trans_target] using hz
    exact h.2
  have hx : z 2 * z 2 < 1 := ht.1
  have hr : 0 < Real.sqrt (1-z 2*z 2) := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hd : diskDot φ (diskFromMiddle (z 2) (z 3)) =
      Real.sqrt (1-z 2*z 2)*Real.cos (z 3-φ) := by
    unfold diskDot diskFromMiddle
    rw [Real.cos_sub]
    ring
  have hc : diskCross φ (diskFromMiddle (z 2) (z 3)) =
      Real.sqrt (1-z 2*z 2)*Real.sin (z 3-φ) := by
    unfold diskCross diskFromMiddle
    rw [Real.sin_sub]
    ring
  change modelLinear ((modelLinear.symm z).1,
    middleRead φ (middleWrite (modelLinear.symm z).2)) = _
  have hxy : sphereXY (middleWrite (modelLinear.symm z).2) =
      diskFromMiddle (z 2) (z 3) := by
    simp [sphereXY, middleWrite_val _ ht.1]
    rfl
  have hv := congrArg Prod.snd (middleWrite_val _ ht.1)
  unfold middleRead
  rw [hxy, hd, hc, mul_div_mul_left _ _ hr.ne']
  rw [hv]
  rfl

theorem metric_middle_middle_derivative (φ ψ : ℝ) (z v : X)
    (hz : z ∈ (metricChart (.inr ψ)).target)
    (hj : (metricChart (.inr ψ)).symm z ∈ (metricChart (.inr φ)).source) :
    fderiv ℝ ((metricChart (.inr φ)) ∘ (metricChart (.inr ψ)).symm) z v = v := by
  have ht : (modelLinear.symm z).2 ∈ (sphereMiddleChart ψ).target := by
    have h : modelLinear.symm z ∈ (productChart (.inr ψ)).target := by
      simpa [metricChart, PartialHomeomorph.trans_target] using hz
    exact h.2
  have hr : 0 < Real.sqrt (1-z 2*z 2) := Real.sqrt_pos.2 (sub_pos.mpr ht.1)
  have hd : 0 < diskDot φ (diskFromMiddle (z 2) (z 3)) := by
    have hh : (productChart (.inr ψ)).symm (modelLinear.symm z) ∈
        (productChart (.inr φ)).source := by
      simpa [metricChart, PartialHomeomorph.trans_source] using hj
    have hh' := hh.2
    change 0 < diskDot φ (sphereXY (middleWrite (modelLinear.symm z).2)) at hh'
    have he : sphereXY (middleWrite (modelLinear.symm z).2) = diskFromMiddle (z 2) (z 3) := by
      simp [sphereXY, middleWrite_val _ ht.1]
      rfl
    rwa [he] at hh'
  have hc : Real.cos (z 3-φ) ≠ 0 := by
    have he : diskDot φ (diskFromMiddle (z 2) (z 3)) =
        Real.sqrt (1-z 2*z 2)*Real.cos (z 3-φ) := by
      unfold diskDot diskFromMiddle
      rw [Real.cos_sub]
      ring
    rw [he] at hd
    exact (pos_of_mul_pos_right hd hr.le).ne'
  have hf : DifferentiableAt ℝ ((metricChart (.inr φ)) ∘ (metricChart (.inr ψ)).symm) z :=
    (metricChart_transition_smooth (.inr ψ) (.inr φ) z hz hj).differentiableAt (by simp)
  apply derivative_on_line hf
  have ha : HasDerivAt (fun t : ℝ => angleChange φ (z 3+t*v 3)) (v 3) 0 := by
    have hl : HasDerivAt (fun t : ℝ => z 3+t*v 3) (v 3) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 3)).const_add (z 3)
    have hh : HasDerivAt (angleChange φ) 1 ((fun t : ℝ => z 3+t*v 3) 0) := by
      simpa using angleChange_deriv φ (z 3) hc
    simpa using hh.comp 0 hl
  have hl (i : Fin 4) : HasDerivAt (fun t : ℝ => z i+t*v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)
  have hp : HasDerivAt (fun t : ℝ => ![z 0+t*v 0,z 1+t*v 1,z 2+t*v 2,
      angleChange φ (z 3+t*v 3)]) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hl 0
    · exact hl 1
    · exact hl 2
    · exact ha
  have he : (fun t : ℝ => ((metricChart (.inr φ)) ∘ (metricChart (.inr ψ)).symm)
      (z+t • v)) =ᶠ[𝓝 0] (fun t => ![z 0+t*v 0,z 1+t*v 1,z 2+t*v 2,
        angleChange φ (z 3+t*v 3)]) := by
    have hct : ContinuousAt (fun t : ℝ => z+t • v) 0 := by fun_prop
    have hm : ∀ᶠ t : ℝ in 𝓝 0, z+t • v ∈ (metricChart (.inr ψ)).target :=
      hct (by simpa using (metricChart (.inr ψ)).open_target.mem_nhds hz)
    filter_upwards [hm] with t ht'
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using metric_middle_middle φ ψ _ ht'
  exact hp.congr_of_eventuallyEq he

#print axioms angleChange_deriv
#print axioms metric_middle_middle
#print axioms metric_middle_middle_derivative
end KKM.KerrBolt
