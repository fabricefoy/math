import InterpolationFixedMesh

open scoped BigOperators

namespace InterpolationMeshCoupling

/-- If the jump rule repeats with period Q, differencing by Q commutes
with the average even when the stencil varies between residues. -/
theorem period_difference_average (Q : ℤ) (p : ℤ → ℝ) (l r : ℤ → ℤ)
    (hp : ∀ x, p (x + Q) = p x) (hl : ∀ x, l (x + Q) = l x)
    (hr : ∀ x, r (x + Q) = r x) (f : ℤ → ℝ) (k : ℤ) :
    let P := fun (g : ℤ → ℝ) x => InterpolationFixedMesh.average (p x) (l x) (r x) g x
    P f (k + Q) - P f k = P (fun x => f (x + Q) - f x) k := by
  dsimp only [InterpolationFixedMesh.average]
  rw [hp, hl, hr, show k + Q - l k = k - l k + Q by omega,
    show k + Q + r k = k + r k + Q by omega]
  ring

/-- The decrease of the quadratic potential of a stopped martingale
is its second moment of displacement. -/
theorem exit_potential_step {I : Type*} (s : Finset I) (w z : I → ℝ) (a b x : ℝ)
    (hm : ∑ i ∈ s, w i * (z i - x) = 0) :
    (∑ i ∈ s, w i * ((x + a) * (b - x) - (z i + a) * (b - z i))) =
      ∑ i ∈ s, w i * (z i - x)^2 := by
  calc
    _ = ∑ i ∈ s, (w i * (z i - x)^2 +
        (2 * x + a - b) * (w i * (z i - x))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm, mul_zero, add_zero]

theorem upper_exit_mass {I : Type*} (s : Finset I) (w z : I → ℝ) (a b x : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, -a ≤ z i)
    (hm : ∑ i ∈ s, w i = 1) (he : ∑ i ∈ s, w i * z i = x) :
    (a + b) * (∑ i ∈ s.filter (fun i => b ≤ z i), w i) ≤ x + a := by
  classical
  have h : ∀ i ∈ s, (if b ≤ z i then (a + b) * w i else 0) ≤ w i * (z i + a) := by
    intro i hi
    split
    · rename_i hb
      rw [mul_comm (a + b)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)
    · exact mul_nonneg (hw i hi) (by linarith [hz i hi])
  simpa only [Finset.sum_filter, mul_ite, mul_zero, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm, he, one_mul]
    using Finset.sum_le_sum h

/-- A joint finite law whose evaluations agree off the exceptional event
bounds the difference of the marginal expectations by the exceptional mass. -/
theorem coupling_difference {I : Type*} (s : Finset I) (bad : I → Prop)
    [DecidablePred bad] (w u v : I → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hgood : ∀ i ∈ s, ¬ bad i → u i = v i)
    (hbad : ∀ i ∈ s, bad i → |u i - v i| ≤ B) :
    |(∑ i ∈ s, w i * u i) - (∑ i ∈ s, w i * v i)| ≤
      B * (∑ i ∈ s.filter bad, w i) := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  by_cases h : bad i
  · simpa only [if_pos h, mul_comm B] using
      mul_le_mul_of_nonneg_left (hbad i hi h) (hw i hi)
  · simp [h, hgood i hi h]

theorem equal_of_small_couplings (U V B : ℝ) (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℝ, m ≤ ε ∧ |U - V| ≤ B * m) : U = V := by
  by_contra hne
  have hpos : 0 < |U - V| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |U - V| / (B + 1)
  have he : 0 < ε := div_pos hpos (by linarith)
  obtain ⟨m, hm, hdist⟩ := h ε he
  have hb := hdist.trans (mul_le_mul_of_nonneg_left hm hB)
  have hid : ε * (B + 1) = |U - V| := div_mul_cancel₀ _ (by linarith)
  nlinarith only [hid, hb, he]

/-- Subtracting the slope given by a spatially constant period difference
leaves a periodic profile. -/
theorem affine_remainder_periodic (f : ℤ → ℝ) (Q : ℤ) (s : ℝ)
    (h : ∀ k, f (k + Q) - f k = s * (Q : ℝ)) (k : ℤ) :
    f (k + Q) - s * ((k + Q : ℤ) : ℝ) = f k - s * (k : ℝ) := by
  push_cast
  linarith only [h k]

/-- A period-two control with two different stencils and exact block overlap. -/
def controlWalk : ℕ → (ℤ → ℚ) → ℤ → ℚ
  | 0, f, k => f k
  | n + 1, f, k =>
    if k % 2 = 0 then (controlWalk n f (k - 1) + controlWalk n f (k + 1)) / 2
    else (2 * controlWalk n f (k - 1) + controlWalk n f (k + 2)) / 3

theorem control_four_step_overlap :
    ∀ k : Fin 2, ∀ d : Fin 3,
      (1 / 9 : ℚ) ≤ controlWalk 4
        (fun x => if x = (k.val : ℤ) + (d.val : ℤ) - 1 then 1 else 0) (k.val : ℤ) := by
  intro k d
  fin_cases k <;> fin_cases d <;> norm_num [controlWalk]

theorem controlWalk_translate (n : ℕ) (f : ℤ → ℚ) (k q : ℤ) :
    controlWalk n f (k + 2 * q) = controlWalk n (fun x => f (x + 2 * q)) k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [controlWalk, show (k + 2 * q) % 2 = k % 2 by omega,
      show k + 2 * q - 1 = k - 1 + 2 * q by omega,
      show k + 2 * q + 1 = k + 1 + 2 * q by omega,
      show k + 2 * q + 2 = k + 2 + 2 * q by omega, ih]

theorem control_four_step_all (k d : ℤ) (hd : -1 ≤ d) (hd' : d ≤ 1) :
    (1 / 9 : ℚ) ≤ controlWalk 4 (fun x => if x = k + d then 1 else 0) k := by
  let k₀ : Fin 2 := ⟨(k % 2).toNat, by omega⟩
  let d₀ : Fin 3 := ⟨(d + 1).toNat, by omega⟩
  have hk : k = (k₀.val : ℤ) + 2 * (k / 2) := by dsimp [k₀]; omega
  have hx : (d₀.val : ℤ) = d + 1 := by dsimp [d₀]; omega
  rw [hk, controlWalk_translate]
  simpa only [hx, show ∀ x : ℤ,
    x + 2 * (k / 2) = (k₀.val : ℤ) + 2 * (k / 2) + d ↔
      x = (k₀.val : ℤ) + (d + 1) - 1 by intro x; omega] using
    control_four_step_overlap k₀ d₀

/-- On the unit mesh a centered, bounded rule may preserve two disjoint
classes forever. The period difference can see them for odd periods. -/
theorem parity_nonmixing :
    let f := fun k : ℤ => if k % 2 = 0 then (0 : ℝ) else 1
    let P := fun k : ℤ =>
      if k % 2 = 0 then (f (k - 2) + f (k + 2)) / 2
      else (f (k - 4) + f (k + 4)) / 2
    (∀ k, P k = f k) ∧ f 0 ≠ f 1 := by
  dsimp
  constructor
  · intro k
    have a : (k - 2) % 2 = k % 2 := by omega
    have b : (k + 2) % 2 = k % 2 := by omega
    have c : (k - 4) % 2 = k % 2 := by omega
    have d : (k + 4) % 2 = k % 2 := by omega
    by_cases h : k % 2 = 0 <;> norm_num [a,b,c,d,h]
  · norm_num

end InterpolationMeshCoupling
