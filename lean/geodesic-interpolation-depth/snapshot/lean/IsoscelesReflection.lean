import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The algebraic reflection of an isosceles triple

The manuscript's reflection is an involution of the complex span of the two
non-apex vectors. This file checks the antiunitary involution on a
two-dimensional complex inner product space. Mathlib uses the convention
that the Hermitian product is conjugate-linear in its first argument.
-/

namespace KKM.IsoscelesReflection

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def swapConj (v : Basis (Fin 2) ℂ E) (x : E) : E :=
  v.equivFun.symm (fun i => star (v.equivFun x i.rev))

private theorem swapConj_involutive (v : Basis (Fin 2) ℂ E) :
    Function.Involutive (swapConj v) := by
  intro x
  apply v.equivFun.injective
  funext i
  simp only [swapConj, LinearEquiv.apply_symm_apply, Fin.rev_rev, star_star]

private theorem swapConj_basis (v : Basis (Fin 2) ℂ E) (i : Fin 2) :
    swapConj v (v i) = v i.rev := by
  apply v.equivFun.injective
  funext j
  fin_cases i <;> fin_cases j <;> simp [swapConj, Basis.equivFun_self]

private theorem swapConj_smul_add (v : Basis (Fin 2) ℂ E) (a : ℂ) (x y : E) :
    swapConj v (a • x + y) = star a • swapConj v x + swapConj v y := by
  apply v.equivFun.injective
  funext i
  simp only [swapConj, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    LinearEquiv.apply_symm_apply, star_add, smul_eq_mul, star_mul]
  ring

private theorem swapConj_inner (v : Basis (Fin 2) ℂ E) (h : ‖v 0‖ = ‖v 1‖)
    (x y : E) : ⟪swapConj v x, swapConj v y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  obtain ⟨x, rfl⟩ := v.equivFun.symm.surjective x
  obtain ⟨y, rfl⟩ := v.equivFun.symm.surjective y
  have hDiag : ⟪v 0, v 0⟫_ℂ = ⟪v 1, v 1⟫_ℂ := by
    simpa only [inner_self_eq_norm_sq_to_K] using congrArg (fun t : ℝ => (t : ℂ) ^ 2) h
  have hConj (i j : Fin 2) : star ⟪v i, v j⟫_ℂ = ⟪v j, v i⟫_ℂ := by
    simpa only [starRingEnd_apply] using (inner_conj_symm (𝕜 := ℂ) (v j) (v i))
  have hRev0 : (0 : Fin 2).rev = 1 := rfl
  have hRev1 : (1 : Fin 2).rev = 0 := rfl
  simp only [swapConj, LinearEquiv.apply_symm_apply]
  simp only [Basis.equivFun_symm_apply, Fin.sum_univ_two, hRev0, hRev1,
    inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_add, star_mul,
    star_star, hConj, hDiag]
  ring

/-- Equal-norm independent vectors in complex dimension two are exchanged by an
antilinear involution that conjugates the Hermitian product. -/
theorem exists_isosceles_reflection (hDim : Module.finrank ℂ E = 2) (b c : E)
    (hInd : LinearIndependent ℂ (![b, c] : Fin 2 → E)) (hNorm : ‖b‖ = ‖c‖) :
    ∃ σ : E → E, Function.Involutive σ ∧ σ b = c ∧ σ c = b ∧
      (∀ (a : ℂ) (x y : E), σ (a • x + y) = star a • σ x + σ y) ∧
      (∀ x y, ⟪σ x, σ y⟫_ℂ = star ⟪x, y⟫_ℂ) := by
  let v := basisOfLinearIndependentOfCardEqFinrank hInd (by simp [hDim])
  have hb : v 0 = b := by simp [v]
  have hc : v 1 = c := by simp [v]
  refine ⟨swapConj v, swapConj_involutive v, ?_, ?_, swapConj_smul_add v, ?_⟩
  · rw [← hb, ← hc, swapConj_basis]
    simp
  · rw [← hb, ← hc, swapConj_basis]
    simp
  · exact swapConj_inner v (by simpa only [hb, hc] using hNorm)

/-- On the open unit ball this is the expression for the squared hyperbolic
cosine of distance in the projective model. -/
noncomputable def ballDistanceArgument (x y : E) : ℝ :=
  Complex.normSq (1 - ⟪x, y⟫_ℂ) / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))

/-- The antiunitary identity preserves the projective distance expression. -/
theorem ballDistanceArgument_invariant (σ : E → E)
    (hσ : ∀ x y, ⟪σ x, σ y⟫_ℂ = star ⟪x, y⟫_ℂ) (x y : E) :
    ballDistanceArgument (σ x) (σ y) = ballDistanceArgument x y := by
  have hNormSq (z : E) : ‖σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), hσ]
    exact Complex.conj_re _
  simp only [ballDistanceArgument, hNormSq, hσ]
  have hNumerator (z : ℂ) : Complex.normSq (1 - star z) = Complex.normSq (1 - z) := by
    have h := Complex.normSq_conj (1 - z)
    rw [map_sub, map_one] at h
    exact h
  rw [hNumerator]

#print axioms exists_isosceles_reflection
#print axioms ballDistanceArgument_invariant

end KKM.IsoscelesReflection
