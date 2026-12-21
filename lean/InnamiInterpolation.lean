import Mathlib.Analysis.Calculus.FDeriv.Prod

open Set Filter
open scoped Topology

namespace Innami

variable {E P ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Successive equal-weight interpolation, adding one endpoint at a time. -/
def interpolate (x : E) (S : ℕ → E × E → E) (g : ι → P → E) :
    List ι → P → E
  | [], _ => x
  | i :: l, t => S l.length (interpolate x S g l t, g i t)

theorem interpolate_zero {x : E} {S : ℕ → E × E → E} {g : ι → P → E}
    (hS : ∀ n, S n (x, x) = x) (hg : ∀ i, g i 0 = x) (l : List ι) :
    interpolate x S g l 0 = x := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [interpolate, ih, hg] using hS l.length

theorem interpolate_mem {x : E} {S : ℕ → E × E → E} {g : ι → P → E}
    {Q : Set E} {t : P} (hx : x ∈ Q)
    (hS : ∀ n a b, a ∈ Q → b ∈ Q → S n (a, b) ∈ Q)
    (hg : ∀ i, g i t ∈ Q) (l : List ι) :
    interpolate x S g l t ∈ Q := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact hS _ _ _ ih (hg i)

/-- The differential at the diagonal is the mean of the endpoint
    differentials. This is the derivative used for the positive cube seed. -/
theorem interpolate_strict {x : E} {S : ℕ → E × E → E} {g : ι → P → E}
    {g' : ι → P →L[ℝ] E}
    (hS : ∀ n, HasStrictFDerivAt (S n)
      (((n : ℝ) / (n + 1 : ℝ)) • (ContinuousLinearMap.fst ℝ E E) +
        ((n + 1 : ℝ)⁻¹) • (ContinuousLinearMap.snd ℝ E E)) (x, x))
    (hS0 : ∀ n, S n (x, x) = x)
    (hg0 : ∀ i, g i 0 = x) (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) 0)
    (l : List ι) :
    HasStrictFDerivAt (interpolate x S g l)
      ((l.length : ℝ)⁻¹ • (l.map g').sum) 0 := by
  induction l with
  | nil => simpa [interpolate] using (hasStrictFDerivAt_const (x := (0 : P)) x)
  | cons i l ih =>
    have hval : (interpolate x S g l 0, g i 0) = (x, x) := by
      rw [interpolate_zero hS0 hg0, hg0]
    have hs := ((hval ▸ hS l.length).comp 0 (ih.prodMk (hg i)))
    change HasStrictFDerivAt (fun t => S l.length (interpolate x S g l t, g i t)) _ 0
    apply hs.congr_fderiv
    ext t
    simp [ContinuousLinearMap.comp_apply]
    cases l with
    | nil => simp
    | cons j l =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [smul_smul, show
        (((l.length : ℝ) + 1) / ((l.length : ℝ) + 1 + 1)) *
            ((l.length : ℝ) + 1)⁻¹ = ((l.length : ℝ) + 1 + 1)⁻¹ by
              field_simp
              ring]
      simp only [smul_add, add_comm]

/-- The derivative on the full finite parameter cube. -/
theorem interpolate_fin_strict {d : ℕ} {x : E} {S : ℕ → E × E → E}
    {g : Fin d → P → E} {g' : Fin d → P →L[ℝ] E}
    (hS : ∀ n, HasStrictFDerivAt (S n)
      (((n : ℝ) / (n + 1 : ℝ)) • (ContinuousLinearMap.fst ℝ E E) +
        ((n + 1 : ℝ)⁻¹) • (ContinuousLinearMap.snd ℝ E E)) (x, x))
    (hS0 : ∀ n, S n (x, x) = x)
    (hg0 : ∀ i, g i 0 = x) (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) 0) :
    HasStrictFDerivAt (interpolate x S g (List.finRange d))
      ((d : ℝ)⁻¹ • ∑ i, g' i) 0 := by
  have h := interpolate_strict hS hS0 hg0 hg (List.finRange d)
  rw [List.length_finRange, ← List.sum_toFinset g' (List.nodup_finRange d),
    List.toFinset_finRange] at h
  exact h

end Innami
