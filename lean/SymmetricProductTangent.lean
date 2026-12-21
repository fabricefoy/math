import SymmetricProductSelection
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The infinitesimal hyperbolic plane times a line, from a flat partner
for the extremal direction. The rank-to-flat-partner step is explicit. -/
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductTangent

open KKM.SymmetricProductCurvatureAlgebra
open KKM.SymmetricProductSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : Curvature E)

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

/-- For nonpositive sectional curvature a zero sectional numerator forces
the corresponding Jacobi operator to kill the direction. -/
theorem jacobi_zero_of_flat
    (hnp : ∀ x y : E, ⟪T.R x y y,x⟫_ℝ ≤ 0)
    (x y : E) (hxy : ⟪T.R x y y,x⟫_ℝ = 0) : T.R x y y = 0 := by
  have he : ⟪(-T.J y) x,x⟫_ℝ = (0 : ℝ) * ⟪x,x⟫_ℝ := by
    change ⟪-(T.R x y y),x⟫_ℝ = _
    rw [inner_neg_left,hxy]
    simp
  have hl (z : E) : (0 : ℝ) * ⟪z,z⟫_ℝ ≤ ⟪(-T.J y) z,z⟫_ℝ := by
    change _ ≤ ⟪-(T.R z y y),z⟫_ℝ
    rw [inner_neg_left,zero_mul]
    exact neg_nonneg.mpr (hnp z y)
  have hs (a b : E) : ⟪(-T.J y) a,b⟫_ℝ = ⟪a,(-T.J y) b⟫_ℝ := by
    simp only [LinearMap.neg_apply,inner_neg_left,inner_neg_right,T.J_symmetric]
  have hz := eigen_of_min (-T.J y) 0 x hs hl he
  change -(T.R x y y) = (0 : ℝ) • x at hz
  simpa using hz

#print axioms jacobi_zero_of_flat

/-- An orthonormal tangent frame with the curvature of a hyperbolic plane
and a Euclidean line. The displayed identities include the mixed slots. -/
structure ProductFrame where
  h : E
  u : E
  s : E
  μ : ℝ
  negative : μ < 0
  hh : ⟪h,h⟫_ℝ = 1
  uu : ⟪u,u⟫_ℝ = 1
  ss : ⟪s,s⟫_ℝ = 1
  hu : ⟪h,u⟫_ℝ = 0
  hs : ⟪h,s⟫_ℝ = 0
  us : ⟪u,s⟫_ℝ = 0
  rhuh : T.R h u h = (-μ) • u
  rhuu : T.R h u u = μ • h
  rhus : T.R h u s = 0
  rhsh : T.R h s h = 0
  rhss : T.R h s s = 0
  rhsu : T.R h s u = 0
  rush : T.R u s h = 0
  russ : T.R u s s = 0
  rusu : T.R u s u = 0

section
variable [FiniteDimensional ℝ E]

/-- Select the hyperbolic plane and commuting line at the tangent space.
The rank input is the existence of a perpendicular flat partner to each
unit direction; proving it from manifold rank is a separate step. -/
theorem exists_productFrame
    (hnf : ∃ u h : E, ‖u‖ = 1 ∧ ‖h‖ = 1 ∧ ⟪T.R u h h,u⟫_ℝ < 0)
    (hnp : ∀ x y : E, ⟪T.R x y y,x⟫_ℝ ≤ 0)
    (hrank : ∀ h : E, ⟪h,h⟫_ℝ = 1 →
      ∃ s : E, ⟪s,s⟫_ℝ = 1 ∧ ⟪h,s⟫_ℝ = 0 ∧ T.R h s h = 0) :
    Nonempty (ProductFrame T) := by
  obtain ⟨u,h,hu,hh,hneg,hw⟩ := exists_sectional_min T.R hnf
  let μ := ⟪T.R u h h,u⟫_ℝ
  have hμ : μ < 0 := hneg
  have hu' : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hh' : ⟪h,h⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hh]; norm_num
  have hw' (x y : E) : μ * ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ ≤ ⟪T.R x y y,x⟫_ℝ := hw x y
  have hb := gram_bound T μ hw'
  obtain ⟨s,hs,hhs,hf⟩ := hrank h hh'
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

end
#print axioms exists_productFrame

namespace ProductFrame
variable {T} (F : ProductFrame T)

/-- Linear coordinates on the tangent three-plane. -/
def coords : (ℝ × ℝ × ℝ) →ₗ[ℝ] E where
  toFun x := x.1 • F.h + x.2.1 • F.u + x.2.2 • F.s
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add,
      RingHom.id_apply]

@[simp] theorem coords_apply (a b c : ℝ) :
    F.coords (a,b,c) = a • F.h + b • F.u + c • F.s := rfl

/-- The induced metric is exactly the Euclidean product metric. -/
theorem metric_coords (a b c d e f : ℝ) :
    ⟪F.coords (a,b,c), F.coords (d,e,f)⟫_ℝ = a*d + b*e + c*f := by
  have uh : ⟪F.u,F.h⟫_ℝ = 0 := (real_inner_comm _ _).trans F.hu
  have sh : ⟪F.s,F.h⟫_ℝ = 0 := (real_inner_comm _ _).trans F.hs
  have su : ⟪F.s,F.u⟫_ℝ = 0 := (real_inner_comm _ _).trans F.us
  simp only [coords_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,F.hh,F.uu,F.ss,F.hu,F.hs,
    F.us,uh,sh,su]
  ring

theorem coords_injective : Function.Injective F.coords := by
  intro x y he
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  have ha := congrArg (fun z : E => ⟪z,F.coords (1,0,0)⟫_ℝ) he
  have hb := congrArg (fun z : E => ⟪z,F.coords (0,1,0)⟫_ℝ) he
  have hc := congrArg (fun z : E => ⟪z,F.coords (0,0,1)⟫_ℝ) he
  change ⟪F.coords (a,b,c),F.coords (1,0,0)⟫_ℝ =
    ⟪F.coords (d,e,f),F.coords (1,0,0)⟫_ℝ at ha
  change ⟪F.coords (a,b,c),F.coords (0,1,0)⟫_ℝ =
    ⟪F.coords (d,e,f),F.coords (0,1,0)⟫_ℝ at hb
  change ⟪F.coords (a,b,c),F.coords (0,0,1)⟫_ℝ =
    ⟪F.coords (d,e,f),F.coords (0,0,1)⟫_ℝ at hc
  simp only [metric_coords,mul_one,mul_zero,add_zero,zero_add] at ha hb hc
  exact Prod.ext ha (Prod.ext hb hc)

/-- The full curvature tensor on the plane and line, not merely its
sectional numerator. -/
theorem curvature_coords (a b c d e f i j k : ℝ) :
    T.R (F.coords (a,b,c)) (F.coords (d,e,f)) (F.coords (i,j,k)) =
      (F.μ * (a*e-b*d)) • (j • F.h - i • F.u) := by
  have uh (z : E) : T.R F.u F.h z = -(T.R F.h F.u z) := T.skew _ _ _
  have sh (z : E) : T.R F.s F.h z = -(T.R F.h F.s z) := T.skew _ _ _
  have su (z : E) : T.R F.s F.u z = -(T.R F.u F.s z) := T.skew _ _ _
  simp only [coords_apply,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,diagonal,uh,sh,su,F.rhuh,F.rhuu,F.rhus,F.rhsh,
    F.rhss,F.rhsu,F.rush,F.russ,F.rusu,neg_zero,smul_zero,add_zero,zero_add]
  module

/-- The three-plane is closed under curvature. -/
theorem curvature_mem (x y z : ℝ × ℝ × ℝ) :
    T.R (F.coords x) (F.coords y) (F.coords z) ∈ LinearMap.range F.coords := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases z with ⟨i,j,k⟩
  refine ⟨(F.μ * (a*e-b*d)*j, -(F.μ * (a*e-b*d)*i), 0), ?_⟩
  rw [curvature_coords,coords_apply]
  module

#print axioms metric_coords
#print axioms coords_injective
#print axioms curvature_coords
#print axioms curvature_mem
end ProductFrame
end KKM.SymmetricProductTangent
