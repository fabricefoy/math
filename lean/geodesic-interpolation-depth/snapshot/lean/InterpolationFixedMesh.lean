import InterpolationAdaptivePhase
import InterpolationSparseSlope

open scoped BigOperators

namespace InterpolationFixedMesh

noncomputable def average (p : ℝ) (l r : ℤ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  (1 - p) * f (k - l) + p * f (k + r)

noncomputable def difference (l r : ℤ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  f (k + r) - f (k - l)

/-- The same secant may be moved through any translation-invariant stencil. -/
theorem difference_average (p : ℝ) (l r a b : ℤ) (f : ℤ → ℝ) (k : ℤ) :
    difference a b (average p l r f) k = average p l r (difference a b f) k := by
  have h₁ : k + b - l = k - l + b := by omega
  have h₂ : k + b + r = k + r + b := by omega
  have h₃ : k - a - l = k - l - a := by omega
  have h₄ : k - a + r = k + r - a := by omega
  simp only [difference, average, h₁, h₂, h₃, h₄]
  ring

/-- Site-dependent stencils fail to commute even on the unit mesh. -/
theorem site_dependent_difference_control :
    let a : ℤ → ℤ := fun k => if k = 1 then 2 else 1
    let P : (ℤ → ℝ) → ℤ → ℝ := fun f k => average (1 / 2) (a k) (a k) f k
    let f : ℤ → ℝ := fun k => (k : ℝ)^2
    difference 1 1 (P f) 0 - P (difference 1 1 f) 0 = 3 := by
  norm_num [difference, average]

/-- A cut with too few repetitions is charged to its block and stencil type. -/
theorem count_ineligible {I K : Type*} [Fintype K] [DecidableEq K]
    (bad : Finset I) (key : I → K) (m : ℕ)
    (h : ∀ k, (bad.filter (fun i => key i = k)).card ≤ m) :
    bad.card ≤ Fintype.card K * m := by
  classical
  calc
    bad.card = ∑ k : K, (bad.filter (fun i => key i = k)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : K, m := Finset.sum_le_sum (fun k _ => h k)
    _ = Fintype.card K * m := by simp

theorem shift_multiple_bound (f : ℤ → ℝ) (s : ℤ) (ε : ℝ)
    (h : ∀ k, |f (k + s) - f k| ≤ ε) (m : ℕ) (k : ℤ) :
    |f (k + (m : ℤ) * s) - f k| ≤ (m : ℝ) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : k + ((m + 1 : ℕ) : ℤ) * s = (k + (m : ℤ) * s) + s := by
      push_cast
      ring
    rw [hc, show f (k + (m : ℤ) * s + s) - f k =
      (f (k + (m : ℤ) * s + s) - f (k + (m : ℤ) * s)) +
      (f (k + (m : ℤ) * s) - f k) by ring]
    exact (abs_add_le _ _).trans <| (add_le_add (h _) ih).trans (by push_cast; ring_nf; exact le_rfl)

/-- For equal first and last stencils, every fictitious terminal secant center
is reached at the last source cut by swapping the last step to the beginning. -/
theorem reachable_terminal_center (k : ℤ) (middle : List ℤ) (lastStep : ℤ) :
    k + (middle ++ [lastStep]).sum = (k + lastStep) + middle.sum := by
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  omega

theorem bounded_terminal_secant (f : ℤ → ℝ) (k l r step : ℤ) (middle : List ℤ)
    (B : ℝ) (h : |difference l r f ((k + step) + middle.sum)| ≤ B) :
    |difference l r f (k + (middle ++ [step]).sum)| ≤ B := by
  rwa [reachable_terminal_center]

theorem center_branch_residual (c L R l r p : ℝ) (hp : p * (l + r) = l) :
    let d := c - ((1 - p) * L + p * R)
    (l + r) * (L - c + d) = -l * (R - L) ∧
    (l + r) * (R - c + d) = r * (R - L) := by
  dsimp
  constructor <;> linear_combination -(R - L) * hp

theorem residue_successors (k l r Q : ℤ) :
    (k - l) % Q = (k % Q - l) % Q ∧ (k + r) % Q = (k % Q + r) % Q := by
  constructor
  · rw [Int.sub_emod k l, Int.sub_emod (k % Q) l, Int.emod_emod]
  · rw [Int.add_emod k r, Int.add_emod (k % Q) r, Int.emod_emod]

/-- Fit a fixed residue class by linear interpolation between mesh sites. -/
theorem interpolated_slope_variation {L R t t' ε : ℝ} (h : |R - L| ≤ ε)
    (ht : |t - t'| ≤ 1) :
    |((1 - t) * L + t * R) - ((1 - t') * L + t' * R)| ≤ ε := by
  rw [show ((1 - t) * L + t * R) - ((1 - t') * L + t' * R) =
    (t - t') * (R - L) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa using h)

/-- The square budget includes the exact pairing with the center defect. -/
theorem centered_square_identity (y L R c cL cR t : ℝ) :
    let u := y - c
    let uL := L - cL
    let uR := R - cR
    let du := u - ((1 - t) * uL + t * uR)
    let dy := y - ((1 - t) * L + t * R)
    let dc := c - ((1 - t) * cL + t * cR)
    t * (1 - t) * (uR - uL)^2 + du^2 + u^2 =
      (1 - t) * uL^2 + t * uR^2 + 2 * u * dy - 2 * u * dc := by
  dsimp
  ring

theorem nominal_center_pairing_error {u L R t p M B : ℝ}
    (hu : |u| ≤ M) (hLR : |R - L| ≤ B) :
    |u * (((1 - t) * L + t * R) - ((1 - p) * L + p * R))|
      ≤ M * B * |t - p| := by
  rw [show ((1 - t) * L + t * R) - ((1 - p) * L + p * R) =
    (R - L) * (t - p) by ring, abs_mul, abs_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_mul hu hLR (abs_nonneg _) ((abs_nonneg _).trans hu)

end InterpolationFixedMesh
