import InterpolationMeshCoupling

open scoped BigOperators

namespace InterpolationAperiodicCoupling

/-- The collinearity determinant of three points on a profile. -/
def det (x y z A B C : ℝ) : ℝ :=
  (z - y) * A + (x - z) * B + (y - x) * C

theorem det_eq_secants (x y z A B C : ℝ) :
    det x y z A B C = (y - x) * (C - B) - (z - y) * (B - A) := by
  unfold det
  ring

theorem det_zero_of_collision (f : ℝ → ℝ) {x y z : ℝ}
    (h : x = y ∨ y = z ∨ x = z) : det x y z (f x) (f y) (f z) = 0 := by
  rcases h with h | h | h <;> subst_vars <;> unfold det <;> ring

theorem abs_det_le {x y z A B C L : ℝ}
    (h₁ : |B - A| ≤ L * |y - x|) (h₂ : |C - B| ≤ L * |z - y|) :
    |det x y z A B C| ≤ 2 * L * |y - x| * |z - y| := by
  rw [det_eq_secants]
  calc
    _ ≤ |(y - x) * (C - B)| + |(z - y) * (B - A)| := abs_sub _ _
    _ ≤ |y - x| * (L * |z - y|) + |z - y| * (L * |y - x|) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    _ = _ := by ring

section FiniteLaw

variable {I : Type*} (s : Finset I) (w : I → ℝ)

private theorem expectation_add (f g : I → ℝ) :
    (∑ i ∈ s, w i * (f i + g i)) =
    (∑ i ∈ s, w i * f i) + (∑ i ∈ s, w i * g i) := by
  simp only [mul_add, Finset.sum_add_distrib]

private theorem expectation_sub (f g : I → ℝ) :
    (∑ i ∈ s, w i * (f i - g i)) =
    (∑ i ∈ s, w i * f i) - (∑ i ∈ s, w i * g i) := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- The mixed terms factor under independent walks at a live block. -/
theorem determinant_expectation (x y z A B C : ℝ) (X Y Z a b c : I → ℝ)
    (hZa : ∑ i ∈ s, w i * (Z i * a i) = z * A)
    (hYa : ∑ i ∈ s, w i * (Y i * a i) = y * A)
    (hXb : ∑ i ∈ s, w i * (X i * b i) = x * B)
    (hZb : ∑ i ∈ s, w i * (Z i * b i) = z * B)
    (hYc : ∑ i ∈ s, w i * (Y i * c i) = y * C)
    (hXc : ∑ i ∈ s, w i * (X i * c i) = x * C) :
    (∑ i ∈ s, w i * det (X i) (Y i) (Z i) (a i) (b i) (c i)) =
      det x y z A B C := by
  simp only [det, sub_mul, expectation_add, expectation_sub, hZa, hYa, hXb, hZb, hYc, hXc]

/-- Adjacent gaps share only the middle increment, with opposite signs. -/
theorem gap_product_expectation (g h : ℝ) (dx dy dz : I → ℝ)
    (hm : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * dx i = 0) (hy : ∑ i ∈ s, w i * dy i = 0)
    (hz : ∑ i ∈ s, w i * dz i = 0)
    (hxy : ∑ i ∈ s, w i * (dx i * dy i) = 0)
    (hxz : ∑ i ∈ s, w i * (dx i * dz i) = 0)
    (hyz : ∑ i ∈ s, w i * (dy i * dz i) = 0) :
    (∑ i ∈ s, w i * ((g + dy i - dx i) * (h + dz i - dy i))) =
      g * h - ∑ i ∈ s, w i * (dy i)^2 := by
  calc
    _ = ∑ i ∈ s, w i * (g * h + (g * dz i - g * dy i) +
        (h * dy i - h * dx i) + ((dy i * dz i - dx i * dz i) +
        (dx i * dy i - (dy i)^2))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [expectation_add, expectation_sub, ← Finset.sum_mul, hm,
        one_mul, hxy, hxz, hyz, zero_sub, sub_zero, zero_add]
      have hc (t : ℝ) (v : I → ℝ) :
          (∑ i ∈ s, w i * (t * v i)) = t * (∑ i ∈ s, w i * v i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp [hc, hx, hy, hz, sub_eq_add_neg]

/-- The centered second moments of independent coordinates determine the
initial and final mean of the shared-gap product. -/
theorem gap_product_drop (g h v : ℝ) (dx dy dz : I → ℝ)
    (hm : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * dx i = 0) (hy : ∑ i ∈ s, w i * dy i = 0)
    (hz : ∑ i ∈ s, w i * dz i = 0)
    (hxy : ∑ i ∈ s, w i * (dx i * dy i) = 0)
    (hxz : ∑ i ∈ s, w i * (dx i * dz i) = 0)
    (hyz : ∑ i ∈ s, w i * (dy i * dz i) = 0)
    (hv : v ≤ ∑ i ∈ s, w i * (dy i)^2) :
    (∑ i ∈ s, w i * ((g + dy i - dx i) * (h + dz i - dy i))) + v ≤ g * h := by
  rw [gap_product_expectation s w g h dx dy dz hm hx hy hz hxy hxz hyz]
  linarith only [hv]

end FiniteLaw

/-- Sum the surviving diameter bounds over successive meeting trials. -/
theorem summed_trial_diameter (n : ℕ) (q C : ℝ) (M p : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (htrial : ∀ j, M (j + 1) ≤ q * (M j + C * p j)) :
    (1 - q) * (∑ j ∈ Finset.range n, M j) ≤
      M 0 + q * C * (∑ j ∈ Finset.range n, p j) := by
  have htel : (∑ j ∈ Finset.range n, M (j + 1)) + M 0 =
      (∑ j ∈ Finset.range n, M j) + M n := by
    rw [← Finset.sum_range_succ' M n, Finset.sum_range_succ]
  have hr : (∑ j ∈ Finset.range n, q * (M j + C * p j)) =
      q * (∑ j ∈ Finset.range n, M j) + q * C * (∑ j ∈ Finset.range n, p j) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun j _ => htrial j)
  rw [hr] at hh
  nlinarith only [htel, hh, hM n]

/-- Vanishing collinearity determinants characterize affine profiles on ℤ. -/
theorem integer_affine_of_det (f : ℤ → ℝ)
    (h : ∀ x y z : ℤ, det (x : ℝ) (y : ℝ) (z : ℝ) (f x) (f y) (f z) = 0) :
    ∀ k : ℤ, f k = (k : ℝ) * (f 1 - f 0) + f 0 := by
  intro k
  have hh := h 0 1 k
  norm_num [det] at hh
  linarith only [hh]

/-- Change one stencil of the period-two example. -/
def controlWalk : ℕ → (ℤ → ℚ) → ℤ → ℚ
  | 0, f, k => f k
  | n + 1, f, k =>
    if k % 2 = 0 ∧ k ≠ 0 then (controlWalk n f (k - 1) + controlWalk n f (k + 1)) / 2
    else (2 * controlWalk n f (k - 1) + controlWalk n f (k + 2)) / 3

set_option maxRecDepth 4096 in
theorem aperiodic_control_near :
    ∀ k : Fin 25, ∀ d : Fin 3,
    (2 / 81 : ℚ) ≤ controlWalk 6
      (fun x => if x = (k.val : ℤ) - 12 + (d.val : ℤ) - 1 then 1 else 0)
      ((k.val : ℤ) - 12) := by
  decide +kernel

/-- At distance greater than twice the number of remaining steps, the
walk cannot see the changed stencil. -/
theorem controlWalk_outside (n : ℕ) (f : ℤ → ℚ) (k : ℤ)
    (hk : k < -(2 * (n : ℤ)) ∨ 2 * (n : ℤ) < k) :
    controlWalk n f k = InterpolationMeshCoupling.controlWalk n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hn : k ≠ 0 := by omega
    have h₁ : k - 1 < -(2 * (n : ℤ)) ∨ 2 * (n : ℤ) < k - 1 := by omega
    have h₂ : k + 1 < -(2 * (n : ℤ)) ∨ 2 * (n : ℤ) < k + 1 := by omega
    have h₃ : k + 2 < -(2 * (n : ℤ)) ∨ 2 * (n : ℤ) < k + 2 := by omega
    simp only [controlWalk, InterpolationMeshCoupling.controlWalk, ih _ h₁, ih _ h₂, ih _ h₃]
    by_cases hp : k % 2 = 0 <;> simp [hp, hn]

set_option maxRecDepth 4096 in
private theorem periodic_control_six :
    ∀ k : Fin 2, ∀ d : Fin 3,
    (2 / 81 : ℚ) ≤ InterpolationMeshCoupling.controlWalk 6
      (fun x => if x = (k.val : ℤ) + (d.val : ℤ) - 1 then 1 else 0) (k.val : ℤ) := by
  decide +kernel

theorem aperiodic_control_all (k d : ℤ) (hd : -1 ≤ d) (hd' : d ≤ 1) :
    (2 / 81 : ℚ) ≤ controlWalk 6 (fun x => if x = k + d then 1 else 0) k := by
  let d₀ : Fin 3 := ⟨(d + 1).toNat, by omega⟩
  have hd₀ : (d₀.val : ℤ) = d + 1 := by dsimp [d₀]; omega
  by_cases hk : -12 ≤ k ∧ k ≤ 12
  · let k₀ : Fin 25 := ⟨(k + 12).toNat, by omega⟩
    have hk₀ : (k₀.val : ℤ) - 12 = k := by dsimp [k₀]; omega
    simpa only [hk₀, hd₀, show k + (d + 1) - 1 = k + d by omega] using
      aperiodic_control_near k₀ d₀
  · rw [controlWalk_outside _ _ _ (by omega)]
    let k₀ : Fin 2 := ⟨(k % 2).toNat, by omega⟩
    have hk₀ : k = (k₀.val : ℤ) + 2 * (k / 2) := by dsimp [k₀]; omega
    rw [hk₀, InterpolationMeshCoupling.controlWalk_translate]
    simpa only [hd₀, show ∀ x : ℤ,
      x + 2 * (k / 2) = (k₀.val : ℤ) + 2 * (k / 2) + d ↔
        x = (k₀.val : ℤ) + (d + 1) - 1 by intro x; omega] using
      periodic_control_six k₀ d₀

theorem aperiodic_control_no_period (q : ℤ) (hq : 0 < q) :
    let r := fun k : ℤ => if k % 2 = 0 ∧ k ≠ 0 then (1 : ℤ) else 2
    ¬ ∀ k, r (k + q) = r k := by
  dsimp
  intro h
  have h₁ := h 0
  have h₂ := h q
  have hn : q ≠ 0 := by omega
  have hq₂ : q + q ≠ 0 := by omega
  have he : (q + q) % 2 = 0 := by omega
  simp [hn, hq₂, he] at h₁ h₂
  omega

/-- Radius three preserves each residue and hence a nonaffine bounded profile. -/
theorem three_disjoint_classes :
    let f := fun k : ℤ => if k % 3 = 0 then (1 : ℝ) else 0
    (∀ k, (f (k - 3) + f (k + 3)) / 2 = f k) ∧
      det 0 1 2 (f 0) (f 1) (f 2) = 1 := by
  dsimp
  constructor
  · intro k
    have h₁ : (k - 3) % 3 = k % 3 := by omega
    have h₂ : (k + 3) % 3 = k % 3 := by omega
    by_cases h : k % 3 = 0 <;> norm_num [h₁, h₂, h]
  · norm_num [det]

end InterpolationAperiodicCoupling
