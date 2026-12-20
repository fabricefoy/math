import Mathlib.Tactic

/-! The one-variable midpoint restriction identities. -/

open scoped BigOperators

namespace ChenTeo.BernsteinMidpoint

def step (t : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ := (1 - t) * f j + t * f (j + 1)

def casteljau : ℕ → ℝ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, f => f
  | n + 1, t, f => casteljau n t (step t f)

def basis (n k : ℕ) (t : ℝ) : ℝ :=
  (n.choose k : ℝ) * (t ^ k * (1 - t) ^ (n-k))

theorem eval_casteljau (n : ℕ) (t : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    casteljau n t f j = ∑ k ∈ Finset.range (n + 1), basis n k t * f (j + k) := by
  induction n generalizing f j with
  | zero => simp [casteljau, basis]
  | succ n hn =>
    rw [casteljau, hn]
    simp only [step, mul_add]
    rw [Finset.sum_add_distrib]
    have hA : ∀ k ∈ Finset.range (n+1), basis n k t * ((1-t)*f (j+k)) =
        (n.choose k : ℝ) * (t^k * (1-t)^(n+1-k)) * f (j+k) := by
      intro k hk
      have he : n + 1 - k = n - k + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [he, pow_succ]
      unfold basis
      ring
    have hB : ∀ k ∈ Finset.range (n+1), basis n k t * (t*f (j+k+1)) =
        (n.choose k : ℝ) * (t^(k+1) * (1-t)^(n+1-(k+1))) * f (j+(k+1)) := by
      intro k _
      rw [show n + 1 - (k+1) = n-k by omega, pow_succ]
      unfold basis
      ring_nf
    rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
    rw [Finset.sum_range_succ' (f := fun k => basis (n+1) k t * f (j+k))]
    rw [Finset.sum_range_succ' (f := fun k =>
      (n.choose k : ℝ) * (t^k * (1-t)^(n+1-k)) * f (j+k))]
    simp only [basis, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.add_zero, Nat.sub_zero]
    have hz :
        (∑ k ∈ Finset.range (n+1),
          (n.choose (k+1) : ℝ) * (t^(k+1) * (1-t)^(n+1-(k+1))) * f (j+(k+1))) =
        (∑ k ∈ Finset.range n,
          (n.choose (k+1) : ℝ) * (t^(k+1) * (1-t)^(n+1-(k+1))) * f (j+(k+1))) := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_eq_zero_of_lt]
    rw [← hz, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [basis, Nat.choose_succ_succ, Nat.cast_add]
    ring

theorem casteljau_linear (n : ℕ) (t a b : ℝ) (f g : ℕ → ℝ) (j : ℕ) :
    casteljau n t (fun k => a * f k + b * g k) j =
      a * casteljau n t f j + b * casteljau n t g j := by
  simp only [eval_casteljau, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem casteljau_shift (n : ℕ) (t : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    casteljau n t (fun k => f (k+1)) j = casteljau n t f (j+1) := by
  simp only [eval_casteljau]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show j + k + 1 = j + 1 + k by omega]

theorem casteljau_congr (n : ℕ) (t : ℝ) (f g : ℕ → ℝ) (j : ℕ)
    (h : ∀ k, j ≤ k → k ≤ j+n → f k = g k) :
    casteljau n t f j = casteljau n t g j := by
  simp only [eval_casteljau]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [h (j+k) (by omega) (by omega)]

noncomputable def left (f : ℕ → ℝ) (k : ℕ) : ℝ := casteljau k (1/2) f 0

noncomputable def right (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := casteljau (n-k) (1/2) f k

private theorem step_left (t : ℝ) (f : ℕ → ℝ) :
    step t (left f) = left (step (t/2) f) := by
  funext k
  change (1-t) * casteljau k (1/2) f 0 + t * casteljau k (1/2) (step (1/2) f) 0 = _
  rw [← casteljau_linear]
  congr 1
  funext i
  unfold step
  ring

theorem value_left (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    casteljau n t (left f) 0 = casteljau n (t/2) f 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n hn => simp only [casteljau, step_left, hn]

private theorem step_right (n j : ℕ) (hj : j < n) (t : ℝ) (f : ℕ → ℝ) :
    step t (right n f) j = right (n-1) (step ((1+t)/2) f) j := by
  unfold step right
  have he : n-j = n-(j+1)+1 := by omega
  have he' : n-1-j = n-(j+1) := by omega
  rw [he, he', casteljau, ← casteljau_shift, ← casteljau_linear]
  congr 1
  funext k
  unfold step
  ring

private theorem value_right_aux (m n j : ℕ) (h : j+m ≤ n) (t : ℝ) (f : ℕ → ℝ) :
    casteljau m t (right n f) j =
      casteljau (n-(j+m)) (1/2) (casteljau m ((1+t)/2) f) j := by
  induction m generalizing n j f with
  | zero => simp [casteljau, right]
  | succ m hm =>
    rw [casteljau, casteljau]
    calc
      _ = casteljau m t (right (n-1) (step ((1+t)/2) f)) j := by
        apply casteljau_congr
        intro k _ hk
        exact step_right n k (by omega) t f
      _ = _ := by
        rw [hm _ _ (by omega)]
        have he : n - 1 - (j+m) = n - (j+(m+1)) := by omega
        rw [he]

theorem value_right (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    casteljau n t (right n f) 0 = casteljau n ((1+t)/2) f 0 := by
  simpa [casteljau] using value_right_aux n n 0 (by omega) t f

theorem casteljau_pos (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (f : ℕ → ℝ) (j : ℕ) (hf : ∀ k, j ≤ k → k ≤ j+n → 0 < f k) :
    0 < casteljau n t f j := by
  induction n generalizing f with
  | zero => exact hf j le_rfl (by omega)
  | succ n ih =>
    apply ih (step t f)
    intro k hk hkn
    unfold step
    by_cases h0 : t = 0
    · simpa [h0] using hf k hk (by omega)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (hf k hk (by omega)).le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h0)) (hf (k+1) (by omega) (by omega)))

/-- The unnormalized row after the given number of adjacent additions. -/
def addRow : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | n+1, f => addRow n (fun k => f k + f (k+1))

theorem cast_addRow (n : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    (addRow n f j : ℝ) = 2 ^ n * casteljau n (1/2) (fun k => (f k : ℝ)) j := by
  induction n generalizing f with
  | zero => simp [addRow, casteljau]
  | succ n ih =>
    rw [addRow, ih, casteljau, pow_succ]
    simp only [Int.cast_add]
    have hfun : (fun k => (f k : ℝ) + (f (k+1) : ℝ)) =
        fun k => (2:ℝ) * step (1/2) (fun i => (f i : ℝ)) k + 0 * (0:ℝ) := by
      funext k
      unfold step
      ring
    rw [hfun, casteljau_linear]
    ring

end ChenTeo.BernsteinMidpoint
