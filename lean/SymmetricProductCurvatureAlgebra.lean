import SymmetricProductEigenspace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Curvature identities for a flat pair, in the curvature convention
R(x,y)z. No existence of the extremal pair is assumed here. -/
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductCurvatureAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Tensor (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E

/-- The algebraic identities used from parallel Riemannian curvature. -/
structure Curvature (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  R : Tensor E
  skew : ∀ x y z, R x y z = -(R y x z)
  metric : ∀ x y z w, ⟪R x y z,w⟫_ℝ = -⟪z,R x y w⟫_ℝ
  pair : ∀ x y z w, ⟪R x y z,w⟫_ℝ = ⟪R z w x,y⟫_ℝ
  bianchi : ∀ x y z, R x y z + R y z x + R z x y = 0
  deriv : ∀ a b x y z, R a b (R x y z) =
    R (R a b x) y z + R x (R a b y) z + R x y (R a b z)

namespace Curvature
variable (T : Curvature E) (h s : E)

/-- The Jacobi operator in direction h. -/
def J : E →ₗ[ℝ] E := (T.R.flip h).flip h

/-- The mixed operator R(·,h)s. -/
def C : E →ₗ[ℝ] E := (T.R.flip h).flip s

/-- The curvature endomorphism of the flat plane. -/
def K : E →ₗ[ℝ] E := T.R h s

private theorem bianchi_swap (x : E) :
    T.R x s h = T.R x h s + T.R h s x := by
  have hb := T.bianchi x h s
  rw [T.skew s x h] at hb
  calc
    T.R x s h = (T.R x h s + T.R h s x) -
        (T.R x h s + T.R h s x + -(T.R x s h)) := by abel
    _ = _ := by rw [hb]; simp


theorem J_symmetric (x y : E) :
    ⟪T.J h x,y⟫_ℝ = ⟪x,T.J h y⟫_ℝ := by
  change ⟪T.R x h h,y⟫_ℝ = ⟪x,T.R y h h⟫_ℝ
  rw [T.pair x h h y, T.skew h y x, inner_neg_left, T.metric y h x h, neg_neg]

theorem C_adjoint (x y : E) :
    ⟪T.C h s x,y⟫_ℝ = ⟪x,T.C h s y + T.K h s y⟫_ℝ := by
  change ⟪T.R x h s,y⟫_ℝ = ⟪x,T.R y h s + T.R h s y⟫_ℝ
  rw [T.pair x h s y, T.skew s y x, inner_neg_left, T.metric y s x h,
    neg_neg, T.bianchi_swap h s y]

/-- The curvature of a flat pair commutes with its Jacobi operator. -/
theorem J_K_commute (hf : T.R h s h = 0) (x : E) :
    T.J h (T.K h s x) = T.K h s (T.J h x) := by
  change T.R (T.R h s x) h h = T.R h s (T.R x h h)
  have hd := T.deriv h s x h h
  simpa only [hf, map_zero, LinearMap.zero_apply, add_zero] using hd.symm

/-- The mixed curvature commutator, before taking any eigenspaces. -/
theorem J_C_commutator (hf : T.R h s h = 0) (x : E) :
    T.J h (T.C h s x) - T.C h s (T.J h x) =
      (2 : ℝ) • T.K h s (T.J h x) := by
  change T.R (T.R x h s) h h - T.R (T.R x h h) h s =
    (2 : ℝ) • T.R h s (T.R x h h)
  have hd := T.deriv x h h s h
  rw [hf, map_zero, T.bianchi_swap h s (T.R x h h),
    T.skew h (T.R x h s) h] at hd
  calc
    T.R (T.R x h s) h h - T.R (T.R x h h) h s =
        (2 : ℝ) • T.R h s (T.R x h h) -
          ((T.R (T.R x h h) h s + T.R h s (T.R x h h)) +
            -(T.R (T.R x h s) h h) + T.R h s (T.R x h h)) := by
              rw [two_smul ℝ]; abel
    _ = _ := by rw [← hd]; simp

/-- At a nonzero extremal Jacobi eigenvalue both mixed operators vanish.
The last hypothesis is the first variation of sectional curvature at the
selected pair. -/
theorem mixed_curvature_vanishes (hf : T.R h s h = 0)
    (μ : ℝ) (hμ : μ ≠ 0)
    (hq : ∀ x, T.J h x = μ • x → ⟪T.C h s x,x⟫_ℝ = 0) :
    ∀ x, T.J h x = μ • x → T.K h s x = 0 ∧ T.C h s x = 0 :=
  KKM.SymmetricProductEigenspace.mixed_vanishes (T.J h) (T.K h s) (T.C h s)
    μ hμ (T.J_symmetric h) (T.J_K_commute h s hf)
    (T.J_C_commutator h s hf) (T.C_adjoint h s) hq

#print axioms J_symmetric
#print axioms C_adjoint
#print axioms J_K_commute
#print axioms J_C_commutator
#print axioms mixed_curvature_vanishes

/-- A nonnegative quadratic vanishing at zero has no linear term. -/
private theorem linear_term_zero (a b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a * t^2 + b * t) : b = 0 := by
  have hm : IsLocalMin (fun t : ℝ => a * t^2 + b * t) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using h t
  have hd : HasDerivAt (fun t : ℝ => a * t^2 + b * t) b 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul a).add
      ((hasDerivAt_id (0 : ℝ)).const_mul b) using 1 <;> simp
  exact hm.hasDerivAt_eq_zero hd

/-- The first variation of the sectional bound along a unit flat pair
vanishes on a nonzero extremal Jacobi eigenspace. -/
theorem extremal_quadratic (hf : T.R h s h = 0)
    (hh : ⟪h,h⟫_ℝ = 1) (hs : ⟪s,s⟫_ℝ = 1) (hhs : ⟪h,s⟫_ℝ = 0)
    (μ : ℝ) (hμ : μ ≠ 0)
    (hbound : ∀ x y : E, μ * (⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ - ⟪x,y⟫_ℝ ^ 2) ≤
      ⟪T.R x y y,x⟫_ℝ) :
    ∀ x, T.J h x = μ • x → ⟪T.C h s x,x⟫_ℝ = 0 := by
  have jh : T.J h h = 0 := by
    change T.R h h h = 0
    have hz : (2 : ℝ) • T.R h h h = 0 := by
      rw [two_smul]
      nth_rw 1 [T.skew h h h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have js : T.J h s = 0 := by
    change T.R s h h = 0
    rw [T.skew s h h, hf, neg_zero]
  intro x hx
  have orth (y : E) (hy : T.J h y = 0) : ⟪x,y⟫_ℝ = 0 := by
    have he := T.J_symmetric h x y
    rw [hx,hy,real_inner_smul_left,inner_zero_right] at he
    exact (mul_eq_zero.mp he).resolve_left hμ
  have xh := orth h jh
  have xs := orth s js
  have sh : ⟪s,h⟫_ℝ = 0 := by rw [real_inner_comm, hhs]
  have hzero : ⟪T.R h s x,x⟫_ℝ = 0 := by
    have he := T.metric h s x x
    have heq : ⟪x,T.R h s x⟫_ℝ = ⟪T.R h s x,x⟫_ℝ := real_inner_comm _ _
    rw [heq] at he
    linarith only [he]
  have hcross : ⟪T.R x s h,x⟫_ℝ = ⟪T.R x h s,x⟫_ℝ := by
    rw [T.bianchi_swap h s x,inner_add_left,hzero,add_zero]
  have hxx : ⟪T.R x h h,x⟫_ℝ = μ * ⟪x,x⟫_ℝ := by
    change ⟪T.J h x,x⟫_ℝ = _
    rw [hx,real_inner_smul_left]
  have hpoly (t : ℝ) :
      0 ≤ (⟪T.R x s s,x⟫_ℝ - μ * ⟪x,x⟫_ℝ) * t^2 +
        (2 * ⟪T.R x h s,x⟫_ℝ) * t := by
    have he := hbound x (h + t • s)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      xh,xs,hh,hs,hhs,sh,hcross,hxx] at he
    nlinarith only [he]
  have hz := linear_term_zero _ _ hpoly
  change ⟪T.R x h s,x⟫_ℝ = 0
  linarith only [hz]

/-- Mixed terms vanish under the extremal sectional bound, without assuming
any Lie group or restricted-root decomposition. -/
theorem extremal_mixed_vanishes (hf : T.R h s h = 0)
    (hh : ⟪h,h⟫_ℝ = 1) (hs : ⟪s,s⟫_ℝ = 1) (hhs : ⟪h,s⟫_ℝ = 0)
    (μ : ℝ) (hμ : μ ≠ 0)
    (hbound : ∀ x y : E, μ * (⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ - ⟪x,y⟫_ℝ ^ 2) ≤
      ⟪T.R x y y,x⟫_ℝ) :
    ∀ x, T.J h x = μ • x → T.K h s x = 0 ∧ T.C h s x = 0 :=
  T.mixed_curvature_vanishes h s hf μ hμ (T.extremal_quadratic h s hf hh hs hhs μ hμ hbound)

#print axioms extremal_quadratic
#print axioms extremal_mixed_vanishes
end Curvature
end KKM.SymmetricProductCurvatureAlgebra
