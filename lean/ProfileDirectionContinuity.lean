import ProjectiveCirclePersistence

open Set Filter Metric
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence

namespace KKM.ProfileDirectionContinuity

open PlanarContactSelection

private theorem second_deriv_eq (p : ℝ → ℝ) :
    iteratedDeriv 2 p = deriv (deriv p) := by
  rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- The divided difference is close to the corresponding coefficient of a
quadratic whenever the second derivative is close on the intervening segment. -/
theorem extendedSlopeKernel_near_quadratic {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {t s d ε : ℝ} (h : ∀ x ∈ uIcc t s, |deriv (deriv p) x-d| ≤ ε) :
    |extendedSlopeKernel p t s-d/2| ≤ ε := by
  let q (x : ℝ) := d/2*x^2
  have hq (x : ℝ) : HasDerivAt q (d*x) x := by
    have hf := ((hasDerivAt_id x).pow 2).const_mul (d/2)
    convert hf using 1
    simp [q,pow_one]
    ring
  have hq₂ (x : ℝ) : HasDerivAt (fun x => d*x) d x := by
    simpa using (hasDerivAt_id x).const_mul d
  by_cases he : s = t
  · have H := h t left_mem_uIcc
    rw [he, extendedSlopeKernel, if_pos rfl, second_deriv_eq, ← sub_div, abs_div]
    norm_num
    linarith [(abs_nonneg _).trans H]
  have hK : slopeKernel q (fun x => d*x) t s = d/2 := by
    unfold slopeKernel q
    field_simp [sub_ne_zero.mpr he]
    ring
  rw [extendedSlopeKernel, if_neg he, ← hK]
  have hp₁ := hp.differentiable (by simp)
  have hp₂ := (contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)
  exact KKM.SprayFiveArcDescent.slopeKernel_perturbation he
    (fun x _ => (hp₁ x).hasDerivAt) (fun x _ => hq x)
    (fun x _ => (hp₂ x).hasDerivAt) (fun x _ => hq₂ x) h

/-- The extended divided difference is jointly continuous through the diagonal. -/
theorem continuous_extendedSlopeKernel {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    Continuous (fun x : ℝ × ℝ => extendedSlopeKernel p x.1 x.2) := by
  have hp₁ : Continuous (deriv p) := (contDiff_infty_iff_deriv.mp hp).2.continuous
  have hp₂ : Continuous (deriv (deriv p)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hp).2).2.continuous
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,s⟩
  by_cases h : s = t
  · subst s
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (hp₂.continuousAt (x := t)) (ε/2) (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro x hx
    have h₁ : x.1 ∈ ball t δ := (max_lt_iff.mp hx).1
    have h₂ : x.2 ∈ ball t δ := (max_lt_iff.mp hx).2
    have hI : uIcc x.1 x.2 ⊆ ball t δ := by
      rw [Real.ball_eq_Ioo] at h₁ h₂ ⊢
      intro y hy
      change min x.1 x.2 ≤ y ∧ y ≤ max x.1 x.2 at hy
      exact ⟨(lt_min h₁.1 h₂.1).trans_le hy.1, hy.2.trans_lt (max_lt h₁.2 h₂.2)⟩
    have H := extendedSlopeKernel_near_quadratic hp (t := x.1) (s := x.2)
      (fun y hy => (by simpa only [Real.dist_eq] using (hsmall (hI hy)).le :
        |deriv (deriv p) y - deriv (deriv p) t| ≤ ε/2))
    change dist (extendedSlopeKernel p x.1 x.2) (extendedSlopeKernel p t t) < ε
    have hdiag : extendedSlopeKernel p t t = deriv (deriv p) t / 2 := by
      simp [extendedSlopeKernel,second_deriv_eq]
    rw [Real.dist_eq,hdiag]
    exact H.trans_lt (half_lt_self hε)
  · have hf : ContinuousAt (fun x : ℝ × ℝ => slopeKernel p (deriv p) x.1 x.2) (t,s) := by
      unfold slopeKernel
      have hpS := hp.continuous.continuousAt.comp (x := (t,s)) continuous_snd.continuousAt
      have hpT := hp.continuous.continuousAt.comp (x := (t,s)) continuous_fst.continuousAt
      have hdT := hp₁.continuousAt.comp (x := (t,s)) continuous_fst.continuousAt
      exact ((hpS.sub hpT).sub (hdT.mul (continuous_snd.sub continuous_fst).continuousAt)).div
        ((continuous_snd.sub continuous_fst).pow 2).continuousAt
        (pow_ne_zero 2 (sub_ne_zero.mpr h))
    refine hf.congr ?_
    have hne : ∀ᶠ x : ℝ × ℝ in 𝓝 (t,s), x.2 ≠ x.1 :=
      (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds h
    filter_upwards [hne] with x hx
    exact (if_neg hx).symm

theorem continuous_value_on_unitPair {p q : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    Continuous (fun z : ℝ × UnitPair => projectiveValue p q z.1 z.2.val.1 z.2.val.2) := by
  let x (z : ℝ × UnitPair) := z.2.val.1
  let y (z : ℝ × UnitPair) := z.2.val.2
  have hx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : x z = 0
  · have hz : y z ≠ 0 := by
      intro hyz
      have hunit := z.2.property
      change x z ^ 2+y z^2 = 1 at hunit
      simp [h,hyz] at hunit
    have hden : d z.1 (x z/y z) ≠ 0 := by simp [d,h]
    have hk := KKM.SprayContactSelectionSmooth.kernel_smooth
      (z := (z.1,x z/y z)) hp hq (by exact hden)
    have H := hk.continuousAt.comp (f := fun z => (z.1,x z/y z))
      (continuous_fst.continuousAt.prodMk (hx.continuousAt.div hy.continuousAt hz))
    refine H.congr ?_
    have h₁ := hy.continuousAt.eventually (isOpen_ne.mem_nhds hz)
    have hf : ContinuousAt (fun w => d w.1 (x w/y w)) z := by
      exact continuousAt_const.sub (continuous_fst.continuousAt.mul (hx.continuousAt.div hy.continuousAt hz))
    have h₂ := hf.eventually (isOpen_ne.mem_nhds hden)
    filter_upwards [h₁,h₂] with w hw hw'
    exact (projectiveValue_reciprocal hw hw' hpq).symm
  · have H := (continuous_extendedSlopeKernel hp).continuousAt.comp (f := fun z => (z.1,y z/x z))
      (continuous_fst.continuousAt.prodMk (hy.continuousAt.div hx.continuousAt h))
    refine H.congr ?_
    filter_upwards [hx.continuousAt.eventually (isOpen_ne.mem_nhds h)] with w hw
    exact (if_neg hw).symm

theorem direction_open : IsOpenMap direction := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (direction ⁻¹' (direction '' U))
  have he : direction ⁻¹' (direction '' U) = U ∪ antipode ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,hw,he⟩
      rcases direction_eq.mp he with rfl | he
      · exact Or.inl hw
      · exact Or.inr (by simpa only [he,antipode_antipode] using hw)
    · rintro (hz|hz)
      · exact ⟨z,hz,rfl⟩
      · exact ⟨antipode z,hz,direction_eq.mpr (Or.inr rfl)⟩
  rw [he]
  have hc : Continuous antipode := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).neg.prodMk
      (continuous_snd.comp continuous_subtype_val).neg
  exact hU.union (hU.preimage hc)

/-- The normalized projective objective is jointly continuous in base slope
and direction on the compact antipodal quotient. -/
theorem continuous_directionValue {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    Continuous (fun z : ℝ × Directions => directionValue p q z.1 z.2) := by
  have hi : IsOpenMap (id : ℝ → ℝ) := fun s hs => by simpa only [image_id] using hs
  have hd : IsOpenMap (Prod.map (id : ℝ → ℝ) direction) := hi.prodMap direction_open
  have hs : Function.Surjective direction := Quotient.mk_surjective
  have hQ := hd.isQuotientMap
    (continuous_id.prodMap (show Continuous direction from continuous_quot_mk))
    (Function.Surjective.prodMap Function.surjective_id hs)
  exact hQ.continuous_iff.mpr (continuous_value_on_unitPair hp hq hpq)

#print axioms continuous_extendedSlopeKernel
#print axioms continuous_directionValue

end KKM.ProfileDirectionContinuity
