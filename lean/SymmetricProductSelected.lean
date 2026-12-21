import SymmetricProductTangent

/-! A prescribed extremal plane with a flat partner suffices for the
product frame. The existence of such a plane is a separate selection step. -/
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductSelected

open KKM.SymmetricProductCurvatureAlgebra KKM.SymmetricProductSelection
  KKM.SymmetricProductTangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (T : Curvature E)

private theorem diagonal (x z : E) : T.R x x z = 0 := by
  have hz : (2 : ℝ) • T.R x x z = 0 := by
    rw [two_smul]
    nth_rw 1 [T.skew x x z]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem skew_pair_zero (x y : E) : ⟪T.R x y x,x⟫_ℝ = 0 := by
  have hh := T.metric x y x x
  have he : ⟪x,T.R x y x⟫_ℝ = ⟪T.R x y x,x⟫_ℝ := real_inner_comm _ _
  rw [he] at hh
  linarith only [hh]

/-- Passing from a homogeneous bound to its sectional (Gram determinant)
form by subtracting the component parallel to x. -/
private theorem gram_bound (μ : ℝ)
    (hb : ∀ x y : E, μ * ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ ≤ ⟪T.R x y y,x⟫_ℝ) :
    ∀ x y : E, μ * (⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ - ⟪x,y⟫_ℝ^2) ≤
      ⟪T.R x y y,x⟫_ℝ := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  have hxx : ⟪x,x⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  let d := ⟪x,y⟫_ℝ / ⟪x,x⟫_ℝ
  let z := y - d • x
  have hn : ⟪x,x⟫_ℝ * ⟪z,z⟫_ℝ =
      ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ - ⟪x,y⟫_ℝ^2 := by
    simp only [z,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right]
    have hyx : ⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ := real_inner_comm _ _
    rw [hyx]
    dsimp only [d]
    field_simp
    ring
  have hr : ⟪T.R x z z,x⟫_ℝ = ⟪T.R x y y,x⟫_ℝ := by
    simp only [z,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      diagonal,smul_zero,sub_zero,inner_sub_left,real_inner_smul_left,
      skew_pair_zero,mul_zero]
  calc
    μ * (⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ - ⟪x,y⟫_ℝ^2) =
        μ * ⟪x,x⟫_ℝ * ⟪z,z⟫_ℝ := by rw [mul_assoc,hn]
    _ ≤ ⟪T.R x z z,x⟫_ℝ := hb x z
    _ = _ := hr

/-- A minimizing sectional plane and its orthogonal flat partner generate
the hyperbolic-plane times line curvature tensor. -/
theorem productFrame_of_extremal (u h s : E)
    (hu' : ⟪u,u⟫_ℝ = 1) (hh' : ⟪h,h⟫_ℝ = 1)
    (hs : ⟪s,s⟫_ℝ = 1) (hhs : ⟪h,s⟫_ℝ = 0) (hf : T.R h s h = 0)
    (hμ : ⟪T.R u h h,u⟫_ℝ < 0)
    (hw : ∀ x y, ⟪T.R u h h,u⟫_ℝ * ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ ≤ ⟪T.R x y y,x⟫_ℝ)
    (hnp : ∀ x y : E, ⟪T.R x y y,x⟫_ℝ ≤ 0) :
    Nonempty (ProductFrame T) := by
  let μ := ⟪T.R u h h,u⟫_ℝ
  have hw' (x y : E) : μ * ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ ≤ ⟪T.R x y y,x⟫_ℝ := hw x y
  have hb := gram_bound T μ hw'
  have hlow (x : E) : μ * ⟪x,x⟫_ℝ ≤ ⟪T.J h x,x⟫_ℝ := by
    change _ ≤ ⟪T.R x h h,x⟫_ℝ
    simpa only [hh',mul_one] using hw' x h
  have hju : T.J h u = μ • u := eigen_of_min (T.J h) μ u
    (T.J_symmetric h) hlow (by
      change μ = μ * ⟪u,u⟫_ℝ
      rw [hu',mul_one])
  have hl2 (x : E) : μ * ⟪x,x⟫_ℝ ≤ ⟪T.J u x,x⟫_ℝ := by
    change _ ≤ ⟪T.R x u u,x⟫_ℝ
    simpa only [hu',mul_one] using hw' x u
  have hpair : ⟪T.R h u u,h⟫_ℝ = μ := by
    rw [T.pair h u u h]
  have hjh : T.J u h = μ • h := eigen_of_min (T.J u) μ h
    (T.J_symmetric u) hl2 (by change ⟪T.R h u u,h⟫_ℝ = _; rw [hpair,hh',mul_one])
  have rhuh : T.R h u h = (-μ) • u := by
    rw [T.skew h u h]
    change -(T.J h u) = _
    rw [hju,neg_smul]
  have rhuu : T.R h u u = μ • h := hjh
  have jh : T.J h h = 0 := diagonal T h h
  have js : T.J h s = 0 := by change T.R s h h = 0; rw [T.skew s h h,hf,neg_zero]
  have huorth : ⟪h,u⟫_ℝ = 0 := by
    have he := T.J_symmetric h h u
    rw [jh,hju,inner_zero_left,real_inner_smul_right] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hμ.ne
  have usorth : ⟪u,s⟫_ℝ = 0 := by
    have he := T.J_symmetric h u s
    rw [hju,js,real_inner_smul_left,inner_zero_right] at he
    exact (mul_eq_zero.mp he).resolve_left hμ.ne
  obtain ⟨hk,hc⟩ := T.extremal_mixed_vanishes h s hf hh' hs hhs μ hμ.ne hb u hju
  have rhsu : T.R h s u = 0 := hk
  have ruhs : T.R u h s = 0 := hc
  have rhus : T.R h u s = 0 := by rw [T.skew h u s,ruhs,neg_zero]
  have hflat : ⟪T.R h s s,h⟫_ℝ = 0 := by
    rw [T.pair h s s h,T.skew s h h,hf,neg_zero,inner_zero_left]
  have rhss := jacobi_zero_of_flat T hnp h s hflat
  have russ : T.R u s s = 0 := by
    have hd := T.deriv h u h s s
    rw [rhss,map_zero,rhuh,rhus] at hd
    simp only [map_smul,LinearMap.smul_apply,map_zero,LinearMap.zero_apply,
      add_zero] at hd
    exact (smul_eq_zero.mp hd.symm).resolve_left (neg_ne_zero.mpr hμ.ne)
  have rush : T.R u s h = 0 := by
    have hd := T.bianchi u h s
    rw [ruhs,rhsu,zero_add,zero_add] at hd
    rw [T.skew u s h,hd,neg_zero]
  have hflat' : ⟪T.R s u u,s⟫_ℝ = 0 := by
    rw [T.pair s u u s,russ,inner_zero_left]
  have rsuu := jacobi_zero_of_flat T hnp s u hflat'
  have rusu : T.R u s u = 0 := by rw [T.skew u s u,rsuu,neg_zero]
  exact ⟨{
    h := h, u := u, s := s, μ := μ, negative := hμ,
    hh := hh', uu := hu', ss := hs, hu := huorth, hs := hhs, us := usorth,
    rhuh := rhuh, rhuu := rhuu, rhus := rhus, rhsh := hf, rhss := rhss,
    rhsu := rhsu, rush := rush, russ := russ, rusu := rusu
  }⟩


#print axioms productFrame_of_extremal
end KKM.SymmetricProductSelected
