import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equal-weight endpoint interpolation in normal coordinates. -/
noncomputable def endpoint (ex lg : E → E → E) (n : ℕ) (z : E × E) : E :=
  ex z.1 (((n : ℝ) + 1)⁻¹ • lg z.1 z.2)

/-- The diagonal derivative of the actual endpoint interpolation follows
    from the joint normal maps. -/
theorem endpoint_strict {ex lg : E → E → E} {x : E}
    (h0 : lg x x = 0)
    (he : HasStrictFDerivAt (fun z : E × E => ex z.1 z.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x, 0))
    (hl : HasStrictFDerivAt (fun z : E × E => lg z.1 z.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x, x))
    (n : ℕ) :
    HasStrictFDerivAt (endpoint ex lg n)
      (((n : ℝ) / (n + 1 : ℝ)) • ContinuousLinearMap.fst ℝ E E +
        ((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.snd ℝ E E) (x, x) := by
  let c : ℝ := ((n : ℝ) + 1)⁻¹
  have hg : HasStrictFDerivAt
      (fun z : E × E => (z.1, c • lg z.1 z.2))
      ((ContinuousLinearMap.fst ℝ E E).prod
        (c • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E))) (x, x) :=
    (hasStrictFDerivAt_fst).prodMk (hl.const_smul c)
  have hv : ((x, c • lg x x) : E × E) = (x, 0) := by rw [h0, smul_zero]
  have he' : HasStrictFDerivAt (fun z : E × E => ex z.1 z.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
      ((fun z : E × E => (z.1, c • lg z.1 z.2)) (x, x)) := by simpa [h0] using he
  have h := he'.comp (x, x) hg
  have hmap :
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
        ((ContinuousLinearMap.fst ℝ E E).prod
          (c • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E))) =
      (((n : ℝ) / (n + 1 : ℝ)) • ContinuousLinearMap.fst ℝ E E +
        ((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.snd ℝ E E) := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hc : 1 - c = (n : ℝ) / (n + 1 : ℝ) := by
      dsimp [c]
      field_simp
    apply ContinuousLinearMap.ext
    intro z
    change z.1 + c • (z.2 - z.1) =
      ((n : ℝ) / (n + 1 : ℝ)) • z.1 + c • z.2
    rw [← hc, smul_sub, sub_smul, one_smul]
    abel
  exact h.congr_fderiv hmap

theorem endpoint_mem {ex lg : E → E → E} {Q : Set E}
    (hinv : ∀ a ∈ Q, ∀ b ∈ Q, ex a (lg a b) = b)
    (hscale : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1,
      ex a (t • lg a b) ∈ Q) (n : ℕ) (a b : E) (ha : a ∈ Q) (hb : b ∈ Q) :
    endpoint ex lg n (a, b) ∈ Q := by
  cases n with
  | zero => simpa [endpoint] using (hinv a ha b hb).symm ▸ hb
  | succ n =>
    apply hscale a ha b hb
    constructor
    · positivity
    · rw [inv_lt_one₀]
      · exact_mod_cast (show 1 < n.succ + 1 by omega)
      · positivity

end Innami
