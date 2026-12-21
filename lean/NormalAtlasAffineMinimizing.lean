import HadamardAtlasComparison
import MetricGeodesicChart

open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace NNReal

namespace KKM.NormalAtlasAffineMinimizing

open GaussLemma ManifoldLength InterpolationRauch NormalChartLength
open ShortGeodesicChart VariationalFlow

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M] {A : MetricAtlas ι E M}

private abbrev J := Icc (0:ℝ) 1
private theorem zeroJ : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
private theorem oneJ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩

omit [CompleteSpace E] in
set_option maxSynthPendingDepth 12 in
private theorem phase_ray {i : ι} (H : NormalAtlasData A i) {a b : E}
    (γ : ChartCurve (A.chart i).target a b) (hγ : IsAffine (A.metric i) γ) (h₀ : γ.pos 0 = 0) :
    EqOn (fun t => (γ.pos t,γ.vel t)) (fun t : ℝ => (t • γ.vel 0,γ.vel 0)) J := by
  let v := γ.vel 0
  let m := A.metric i
  let F := spray (christoffelAcceleration m.Γ)
  let f (t : ℝ) := (γ.pos t,γ.vel t)
  let g (t : ℝ) := (t • v,v)
  have hf (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt f (F (f t)) J t :=
    (γ.deriv t ht).prodMk (hγ t ht)
  have hg (t : ℝ) : HasDerivAt g (F (g t)) t := by
    have hh := ((hasDerivAt_id t).smul_const v).prodMk (hasDerivAt_const t v)
    have hz : m.Γ (t • v) v v = 0 := H.radial t v
    simpa only [g,F,spray,christoffelAcceleration,hz,neg_zero,id_eq,one_smul] using hh
  have hF : ContDiff ℝ 1 F := by
    have hΓ := H.smoothSymbols.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    have h₁ := hΓ.comp (contDiff_fst (𝕜 := ℝ) (n := 1) (E := E) (F := E))
    have h₂ : ContDiff ℝ 1 (Prod.snd : E × E → E) := contDiff_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  have hfc : ContinuousOn f J := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g J := fun t _ => (hg t).continuousAt.continuousWithinAt
  have hfK : IsCompact (f '' J) := isCompact_Icc.image_of_continuousOn hfc
  have hgK : IsCompact (g '' J) := isCompact_Icc.image_of_continuousOn hgc
  obtain ⟨r,hr⟩ := (hfK.union hgK).isBounded.subset_closedBall (0 : E × E)
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≤ 1)
  have hK : (closedBall (0 : E × E) r).Nonempty := ⟨f 0,hr (Or.inl ⟨0,zeroJ,rfl⟩)⟩
  have hnorm : Continuous (fun x => ‖fderiv ℝ F x‖) := hc.norm
  obtain ⟨q,_,hmax⟩ := (isCompact_closedBall (0 : E × E) r).exists_isMaxOn hK hnorm.continuousOn
  let K : ℝ≥0 := ‖fderiv ℝ F q‖₊
  have hLip : LipschitzOnWith K F (closedBall 0 r) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun t _ => hF.differentiable (by decide) t)
      (fun t ht => hmax ht)
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => F) (s := fun _ => closedBall 0 r) (K := K)
    (fun _ _ => hLip) hfc
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hr (Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩))
    hgc (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => hr (Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩))
  simp [f,g,v,h₀]

/-- Every affine geodesic has length equal to its endpoint distance in an
atlas with global centered normal charts. -/
theorem affineChord_length_eq_dist
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p)
    {a b : M} (C : AffineChord A a b) : C.length = dist a b := by
  let j := i a
  let m := A.metric j
  have ha0 : A.chart j a = 0 := by
    rw [← hc a, (A.chart j).right_inv (by simp [j, (hi a).target])]
  have hs : MapsTo C.pos (Icc 0 1) (A.chart j).source := by
    intro t ht
    rw [show (A.chart j).source = univ from (hi a).source]
    trivial
  obtain ⟨γ,hγ,hlen,_⟩ := C.in_chart j 0 1 zeroJ oneJ zero_lt_one hs
  have hstart : γ.pos 0 = 0 := γ.start.trans ((congrArg (A.chart j) C.start).trans ha0)
  have hfinish : A.chart j (C.pos 1) = A.chart j b := congrArg (A.chart j) C.finish
  have hv := phase_ray (hi a) γ hγ hstart
  have hv₁ : γ.vel 0 = A.chart j b := by
    have h := congrArg Prod.fst (hv oneJ)
    change γ.pos 1 = (1:ℝ) • γ.vel 0 at h
    rw [one_smul] at h
    exact h.symm.trans (γ.finish.trans hfinish)
  have hdom (t : ℝ) (ht : t ∈ J) : γ.pos t ∈ m.domain := by
    change γ.pos t ∈ (A.metric j).domain
    rw [A.domain j]
    exact γ.mem ht
  have hlen' : γ.length m.g = ‖γ.vel 0‖ := by
    have he (t : ℝ) (ht : t ∈ J) : Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t)) = ‖γ.vel 0‖ := by
      rw [m.geodesic_speed_sq hdom γ.deriv hγ ht,hstart,(hi a).metricZero,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    unfold ChartCurve.length
    rw [intervalIntegral.integral_congr (a := (0:ℝ)) (b := 1)
      (fun t ht => he t (by rwa [uIcc_of_le zero_le_one] at ht)),intervalIntegral.integral_const]
    simp
  have hdist := (hi a).radialDistance b
  rw [hc a] at hdist
  simp only [sub_zero,one_mul] at hlen
  rw [← hlen,hlen',hv₁,hdist]

/-- The affine chord minimizes against all ambient piecewise paths. -/
theorem affineChord_minimizing
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p)
    {a b : M} (C : AffineChord A a b) : C.Minimizing := by
  intro P
  rw [affineChord_length_eq_dist i hi hc C,(hi a).pathDistance]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro l ⟨Q,rfl⟩
    exact Finset.sum_nonneg fun j _ => (Q.piece j).length_nonneg
  · exact ⟨P,rfl⟩

#print axioms affineChord_minimizing

end KKM.NormalAtlasAffineMinimizing
