import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! The mixed-slot elimination on a extremal Jacobi eigenspace. -/
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductEigenspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic elimination for the operators J, K and C of a flat pair.
The quadratic hypothesis is the first variation of the extremal sectional
curvature. This lemma does not assert existence of an extremal flat pair. -/
theorem mixed_vanishes (J K C : E →ₗ[ℝ] E) (μ : ℝ) (hμ : μ ≠ 0)
    (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ)
    (hK : ∀ x, J (K x) = K (J x))
    (hJC : ∀ x, J (C x) - C (J x) = (2 : ℝ) • K (J x))
    (hC : ∀ x y, ⟪C x,y⟫_ℝ = ⟪x,C y + K y⟫_ℝ)
    (hquad : ∀ x, J x = μ • x → ⟪C x,x⟫_ℝ = 0) :
    ∀ x, J x = μ • x → K x = 0 ∧ C x = 0 := by
  have hk : ∀ x, J x = μ • x → K x = 0 := by
    intro x hx
    have hkx : J (K x) = μ • K x := by rw [hK,hx,map_smul]
    have hz : ⟪J (C x) - C (J x),K x⟫_ℝ = 0 := by
      rw [inner_sub_left,hJ,hkx,hx,map_smul,real_inner_smul_right,
        real_inner_smul_left,sub_self]
    have he := congrArg (fun z : E => ⟪z,K x⟫_ℝ) (hJC x)
    change ⟪J (C x) - C (J x),K x⟫_ℝ = ⟪(2 : ℝ) • K (J x),K x⟫_ℝ at he
    rw [hz,hx,map_smul,smul_smul,real_inner_smul_left] at he
    have hn : ⟪K x,K x⟫_ℝ = 0 :=
      (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by norm_num) hμ)
    exact inner_self_eq_zero.mp hn
  have hc : ∀ x, J x = μ • x → J (C x) = μ • C x := by
    intro x hx
    have he := hJC x
    rw [hx,map_smul,map_smul,hk x hx,smul_zero] at he
    exact sub_eq_zero.mp (by simpa using he)
  intro x hx
  refine ⟨hk x hx, ?_⟩
  have hcx := hc x hx
  have hsum : J (x + C x) = μ • (x + C x) := by
    rw [map_add,hx,hcx,smul_add]
  have h0 := hquad x hx
  have h1 := hquad (C x) hcx
  have h2 := hquad (x + C x) hsum
  have h3 : ⟪C (C x),x⟫_ℝ = ⟪C x,C x⟫_ℝ := by
    rw [hC,hk x hx,add_zero]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h0,h1,h3] at h2
  have hn : ⟪C x,C x⟫_ℝ = 0 := by linarith only [h2]
  exact inner_self_eq_zero.mp hn

#print axioms mixed_vanishes
end KKM.SymmetricProductEigenspace
