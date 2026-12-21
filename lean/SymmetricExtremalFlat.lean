import SymmetricProductSelection
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

open Set Metric
open scoped InnerProductSpace
noncomputable section

namespace KKM.SymmetricExtremalFlat

open SymmetricProductCurvatureAlgebra SymmetricProductSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

private def bilinearLift : (E →ₗ[ℝ] E →ₗ[ℝ] E) →ₗ[ℝ] E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.compRight
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).toLinearMap)

private def trilinearLift (R : Tensor E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap ((LinearMap.compRight bilinearLift) R)

private def flow (D : E →L[ℝ] E) (x : E) (t : ℝ) : E :=
  NormedSpace.exp ℝ (t • D) x

omit [FiniteDimensional ℝ E] in
private theorem flow_deriv (D : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (flow D x) (D (flow D x t)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) D t).clm_apply
    (hasDerivAt_const t x)
  simpa [flow,ContinuousLinearMap.mul_apply] using h

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem flow_zero (D : E →L[ℝ] E) (x : E) : flow D x 0 = x := by
  simp [flow]

private theorem flow_norm (T : Curvature E) (a b x : E) (t : ℝ) :
    ‖flow (T.R a b).toContinuousLinearMap x t‖ = ‖x‖ := by
  let D := (T.R a b).toContinuousLinearMap
  have hd (s : ℝ) : HasDerivAt (fun s => ‖flow D x s‖ ^ 2) 0 s := by
    have h := (flow_deriv D x s).norm_sq
    have hm : ⟪flow D x s,D (flow D x s)⟫_ℝ = 0 := by
      have he := T.metric a b (flow D x s) (flow D x s)
      change ⟪D (flow D x s),flow D x s⟫_ℝ = -⟪flow D x s,D (flow D x s)⟫_ℝ at he
      nth_rw 1 [real_inner_comm] at he
      linarith
    simpa [hm] using h
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  rw [flow_zero] at hh
  nlinarith [norm_nonneg (flow D x t),norm_nonneg x]

set_option maxSynthPendingDepth 12 in
set_option synthInstance.maxSize 512 in
private theorem flow_sectional (T : Curvature E) (a b u h : E) (t : ℝ) :
    let D := (T.R a b).toContinuousLinearMap
    ⟪T.R (flow D u t) (flow D h t) (flow D h t),flow D u t⟫_ℝ = ⟪T.R u h h,u⟫_ℝ := by
  let D := (T.R a b).toContinuousLinearMap
  let U := flow D u
  let H := flow D h
  let R := trilinearLift T.R
  have hr (s : ℝ) : HasDerivAt (fun t => T.R (U t) (H t) (H t))
      (D (T.R (U s) (H s) (H s))) s := by
    have hU := flow_deriv D u s
    have hH := flow_deriv D h s
    have hR : HasDerivAt (fun _ : ℝ => R) (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) s :=
      hasDerivAt_const s R
    have hRu := hR.clm_apply hU
    have hRuh := hRu.clm_apply hH
    have hh := hRuh.clm_apply hH
    have he := T.deriv a b (U s) (H s) (H s)
    change D (T.R (U s) (H s) (H s)) =
      T.R (D (U s)) (H s) (H s) + T.R (U s) (D (H s)) (H s) +
        T.R (U s) (H s) (D (H s)) at he
    convert hh using 1
    simp only [ContinuousLinearMap.zero_apply, zero_add, ContinuousLinearMap.add_apply]
    exact he
  have hd (s : ℝ) : HasDerivAt (fun t => ⟪T.R (U t) (H t) (H t),U t⟫_ℝ) 0 s := by
    have hh := (hr s).inner ℝ (flow_deriv D u s)
    have hm := T.metric a b (T.R (U s) (H s) (H s)) (U s)
    change ⟪D (T.R (U s) (H s) (H s)),U s⟫_ℝ = -⟪T.R (U s) (H s) (H s),D (U s)⟫_ℝ at hm
    simpa [hm,U] using hh
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  simpa only [U,H,flow_zero] using hh

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem flat_partner_of_zero (T : Curvature E)
    (hsec : ∀ x y : E, ⟪T.R x y y,x⟫_ℝ ≤ 0)
    (a b h : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hh : ‖h‖ = 1)
    (hab : ⟪a,b⟫_ℝ = 0) (hflat : T.R b a a = 0)
    (hzero : ⟪T.R a h h,a⟫_ℝ = 0) :
    ∃ s : E, ‖s‖ = 1 ∧ ⟪h,s⟫_ℝ = 0 ∧ T.R h s h = 0 := by
  have hself : ⟪h,h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hh]; norm_num
  have hsk (x z : E) : T.R x x z = 0 := by
    have hd : (2 : ℝ) • T.R x x z = 0 := by
      rw [two_smul ℝ]
      exact add_eq_zero_iff_eq_neg.mpr (T.skew x x z)
    exact (smul_eq_zero.mp hd).resolve_left (by norm_num)
  have hz : T.J h a = 0 := by
    have H := eigen_of_min (-T.J h) 0 a
      (by intro x y; simp [T.J_symmetric h])
      (by intro x; simpa [Curvature.J] using hsec x h)
      (by simp [Curvature.J,hzero])
    simpa using H
  let c := ⟪a,h⟫_ℝ
  let v := a - c • h
  by_cases hv : v = 0
  · have hv' : a = c • h := sub_eq_zero.mp hv
    have hc : c ≠ 0 := by
      intro hc
      simp [hc] at hv'
      simp [hv'] at ha
    have hh' : h = c⁻¹ • a := by rw [hv',smul_smul,inv_mul_cancel₀ hc,one_smul]
    refine ⟨b,hb,?_,?_⟩
    · rw [hh',real_inner_smul_left,hab,mul_zero]
    · calc
        T.R h b h = T.R (c⁻¹ • a) b (c⁻¹ • a) := by rw [← hh']
        _ = 0 := by simp only [map_smul,LinearMap.smul_apply,T.skew a b a,hflat,neg_zero,smul_zero]
  · let s := ‖v‖⁻¹ • v
    refine ⟨s,?_,?_,?_⟩
    · simp [s,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
    · have he : ⟪h,v⟫_ℝ = 0 := by
        simp [v,c,inner_sub_right,real_inner_smul_right,hself,real_inner_comm h a]
      simp [s,real_inner_smul_right,he]
    · have hJ : T.J h s = 0 := by
        have hhJ : T.J h h = 0 := hsk h h
        simp [s,v,map_sub,map_smul,hz,hhJ]
      exact (T.skew h s h).trans (by change -(T.J h s) = 0; simp [hJ])

/-- A single flat plane suffices to choose a most negative sectional plane
with a flat partner at one of its axes. -/
theorem exists_extremal_with_flat_partner (T : Curvature E)
    (hsec : ∀ x y : E, ⟪T.R x y y,x⟫_ℝ ≤ 0)
    (hne : ∃ u h : E, ‖u‖ = 1 ∧ ‖h‖ = 1 ∧ ⟪T.R u h h,u⟫_ℝ < 0)
    (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫_ℝ = 0)
    (hflat : T.R b a a = 0) :
    ∃ u h s : E, ‖u‖ = 1 ∧ ‖h‖ = 1 ∧ ‖s‖ = 1 ∧ ⟪h,s⟫_ℝ = 0 ∧
      T.R h s h = 0 ∧ ⟪T.R u h h,u⟫_ℝ < 0 ∧
      ∀ x y : E, ⟪T.R u h h,u⟫_ℝ * ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ ≤ ⟪T.R x y y,x⟫_ℝ := by
  obtain ⟨u₀,h₀,hu₀,hh₀,hneg,hlower⟩ := exists_sectional_min T.R hne
  let μ := ⟪T.R u₀ h₀ h₀,u₀⟫_ℝ
  let F (p : E × E) := ⟪T.R p.1 p.2 p.2,p.1⟫_ℝ
  let S := sphere (0 : E) 1
  let K := (S ×ˢ S) ∩ {p | F p = μ}
  have hm (x : E) : x ∈ S ↔ ‖x‖ = 1 := by simp [S, Metric.mem_sphere, dist_zero_right]
  have hc : Continuous F := by
    have h : Continuous (fun p : E × E => trilinearLift T.R p.1 p.2 p.2) :=
      ((((trilinearLift T.R).continuous.comp continuous_fst).clm_apply
        continuous_snd).clm_apply continuous_snd)
    exact h.inner continuous_fst
  have hk : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _) |>.inter_right
    (isClosed_eq hc continuous_const)
  have hnk : K.Nonempty := ⟨(u₀,h₀),⟨(hm _).mpr hu₀,(hm _).mpr hh₀⟩,rfl⟩
  obtain ⟨p,hp,hmax⟩ := hk.exists_isMaxOn hnk (continuous_snd.inner continuous_const).continuousOn
    (f := fun p : E × E => ⟪p.2,a⟫_ℝ)
  let u := p.1
  let h := p.2
  let D := (T.R h a).toContinuousLinearMap
  have hu : ‖u‖ = 1 := (hm _).mp hp.1.1
  have hh : ‖h‖ = 1 := (hm _).mp hp.1.2
  have he : ⟪T.R u h h,u⟫_ℝ = μ := hp.2
  have hf (t : ℝ) : (flow D u t,flow D h t) ∈ K :=
    ⟨⟨(hm _).mpr ((flow_norm T h a u t).trans hu),
      (hm _).mpr ((flow_norm T h a h t).trans hh)⟩, (flow_sectional T h a u h t).trans he⟩
  have hfmax : IsLocalMax (fun t => ⟪flow D h t,a⟫_ℝ) (0:ℝ) := by
    apply Filter.Eventually.of_forall
    intro t
    have hle := hmax (hf t)
    change ⟪flow D h t,a⟫_ℝ ≤ ⟪p.2,a⟫_ℝ at hle
    simpa only [flow_zero] using hle
  have hder : HasDerivAt (fun t => ⟪flow D h t,a⟫_ℝ) ⟪D h,a⟫_ℝ 0 := by
    simpa [flow_zero] using (flow_deriv D h 0).inner ℝ (hasDerivAt_const (0:ℝ) a)
  have hz : ⟪T.R a h h,a⟫_ℝ = 0 := by
    rw [T.skew a h h,inner_neg_left]
    exact neg_eq_zero.mpr (hfmax.hasDerivAt_eq_zero hder)
  obtain ⟨s,hns,hos,hs⟩ := flat_partner_of_zero T hsec a b h ha hb hh hab hflat hz
  exact ⟨u,h,s,hu,hh,hns,hos,hs,he.symm ▸ hneg,
    fun x y => he.symm ▸ hlower x y⟩

#print axioms exists_extremal_with_flat_partner

end KKM.SymmetricExtremalFlat
