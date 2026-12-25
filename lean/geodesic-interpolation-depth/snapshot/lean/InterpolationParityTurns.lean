import InterpolationMeshTurnSparsity

namespace InterpolationParityTurns

noncomputable def parityAverage (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then (f (k-1)+f (k+1))/2 else (2*f (k-1)+f (k+2))/3

noncomputable def twoDifference (f : ℤ → ℝ) (k : ℤ) : ℝ := f (k+2)-f k

noncomputable def pairDifference (f : ℤ → ℝ) (k : ℤ) : ℝ := f (k+1)-f k

theorem two_difference_commutes (f : ℤ → ℝ) (k : ℤ) :
    twoDifference (parityAverage f) k = parityAverage (twoDifference f) k := by
  have h₂ : (k+2) % 2 = k % 2 := by omega
  by_cases h : k % 2 = 0 <;>
    simp only [twoDifference, parityAverage, h₂, h, if_true, if_false,
      show k+2-1 = k+1 by omega, show k-1+2 = k+1 by omega,
      show k+2+1 = k+1+2 by omega] <;> ring

/-- A two-step block contains a fair same-parity translation
with probability two thirds from either parity. -/
noncomputable def fairShift (f : ℤ → ℝ) (k : ℤ) : ℝ := (f (k-2)+f k)/2

noncomputable def residualAverage (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then (f (k+1)+f (k+3))/2 else (2*f (k+1)+f (k+4))/3

theorem two_step_mixture (f : ℤ → ℝ) (k : ℤ) :
    parityAverage (parityAverage f) k =
      (2/3)*fairShift f k + (1/3)*residualAverage f k := by
  have h₂ : (k+2) % 2 = k % 2 := by omega
  by_cases h : k % 2 = 0
  · have hl : (k-1) % 2 ≠ 0 := by omega
    have hr : (k+1) % 2 ≠ 0 := by omega
    simp only [parityAverage, fairShift, residualAverage, h, hl, hr, if_true, if_false,
      show k-1-1 = k-2 by omega, show k-1+2 = k+1 by omega,
      show k+1-1 = k by omega, show k+1+2 = k+3 by omega]
    ring
  · have hl : (k-1) % 2 = 0 := by omega
    simp only [parityAverage, fairShift, residualAverage, h, hl, h₂, if_true, if_false,
      show k-1-1 = k-2 by omega, show k-1+1 = k by omega,
      show k+2-1 = k+1 by omega, show k+2+2 = k+4 by omega]
    ring

theorem residual_commutes_with_fair_shift (f : ℤ → ℝ) (k : ℤ) :
    residualAverage (fairShift f) k = fairShift (residualAverage f) k := by
  have hm : (k-2) % 2 = k % 2 := by omega
  by_cases h : k % 2 = 0 <;>
    simp only [residualAverage, fairShift, hm, h, if_true, if_false,
      show k+1-2 = k-2+1 by omega, show k+3-2 = k-2+3 by omega,
      show k+4-2 = k-2+4 by omega] <;> ring

def evenMode (k : ℤ) : ℝ := if k % 2 = 0 then 3 else -2

theorem even_mode_eigenvalue (k : ℤ) :
    parityAverage evenMode k = (-(2/3))*evenMode k := by
  by_cases h : k % 2 = 0
  · have hl : (k-1) % 2 ≠ 0 := by omega
    have hr : (k+1) % 2 ≠ 0 := by omega
    norm_num [parityAverage, evenMode, h, hl, hr]
  · have hl : (k-1) % 2 = 0 := by omega
    have hr : (k+2) % 2 ≠ 0 := by omega
    norm_num [parityAverage, evenMode, h, hl, hr]

/-- The parity discrepancy between two starting distributions decays
by the same eigenvalue even though their positions need not coincide. -/
noncomputable def evenMassIter : ℕ → ℝ → ℝ
  | 0, e => e
  | n+1, e => (2/3)*(1-evenMassIter n e)

theorem even_mass_difference (n : ℕ) (u v : ℝ) :
    evenMassIter n u-evenMassIter n v = (-(2/3 : ℝ))^n*(u-v) := by
  induction n with
  | zero => simp [evenMassIter]
  | succ n ih =>
    rw [show evenMassIter (n+1) u-evenMassIter (n+1) v =
      (-(2/3 : ℝ))*(evenMassIter n u-evenMassIter n v) by simp only [evenMassIter]; ring,
      ih,pow_succ]
    ring

/-- The one-column difference obeys a forced copy of the parity mode. -/
theorem pair_difference_recursion (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 = 0) :
    pairDifference (parityAverage f) k =
      (-(2/3))*pairDifference f k +
        (1/3)*twoDifference f (k+1) + (1/2)*twoDifference f (k-1) := by
  have hodd : (k+1) % 2 ≠ 0 := by omega
  simp only [pairDifference, parityAverage, twoDifference, hk, hodd, if_true, if_false,
    show k+1-1 = k by omega, show k-1+2 = k+1 by omega]
  ring

theorem centered_pair_recursion (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 = 0) (d : ℝ) :
    pairDifference (parityAverage f) k-d/2 =
      (-(2/3))*(pairDifference f k-d/2) +
        (1/3)*(twoDifference f (k+1)-d) + (1/2)*(twoDifference f (k-1)-d) := by
  rw [pair_difference_recursion f k hk]
  ring

/-- Once two-column differences cluster, the one-column residual is
driven by their error and the two approximate harmonic defects. -/
theorem perturbed_pair_step (f g : ℤ → ℝ) (k : ℤ) (hk : k % 2 = 0)
    {d θ ω : ℝ} (h₀ : |f k-parityAverage g k| ≤ θ)
    (h₁ : |f (k+1)-parityAverage g (k+1)| ≤ θ)
    (hL : |twoDifference g (k-1)-d| ≤ ω) (hR : |twoDifference g (k+1)-d| ≤ ω) :
    |(pairDifference f k-d/2)-(-(2/3))*(pairDifference g k-d/2)| ≤
      2*θ+(5/6)*ω := by
  have he : |pairDifference f k-pairDifference (parityAverage g) k| ≤ 2*θ := by
    rw [show pairDifference f k-pairDifference (parityAverage g) k =
      (f (k+1)-parityAverage g (k+1))-(f k-parityAverage g k) by
      unfold pairDifference; ring]
    exact (abs_sub _ _).trans (by linarith)
  have hL' : |(1/2)*(twoDifference g (k-1)-d)| ≤ (1/2)*ω := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  have hR' : |(1/3)*(twoDifference g (k+1)-d)| ≤ (1/3)*ω := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/3)]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  have h := centered_pair_recursion g k hk d
  rw [show (pairDifference f k-d/2)-(-(2/3))*(pairDifference g k-d/2) =
    (pairDifference f k-pairDifference (parityAverage g) k) +
      ((1/3)*(twoDifference g (k+1)-d)+(1/2)*(twoDifference g (k-1)-d)) by
      linarith only [h]]
  have hsum := abs_add_le ((1/3)*(twoDifference g (k+1)-d)) ((1/2)*(twoDifference g (k-1)-d))
  exact (abs_add_le _ _).trans (by linarith only [he,hL',hR',hsum])

noncomputable def normalizedSecant (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then (f (k+1)-f (k-1))/2 else (f (k+2)-f (k-1))/3

theorem even_secant (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 = 0) :
    normalizedSecant f k = twoDifference f (k-1)/2 := by
  simp [normalizedSecant,twoDifference,hk,show k-1+2 = k+1 by omega]

theorem odd_secant (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 ≠ 0) :
    normalizedSecant f k =
      (pairDifference f (k-1)+twoDifference f k)/3 := by
  simp only [normalizedSecant, hk, if_false, pairDifference, twoDifference,
    show k-1+1 = k by omega]
  ring

theorem odd_difference_from_secants (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 ≠ 0) :
    twoDifference f k = 2*normalizedSecant f (k+1) := by
  rw [even_secant _ _ (by omega)]
  simp only [show k+1-1 = k by omega]
  ring

theorem even_difference_from_secants (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 = 0) :
    twoDifference f k =
      2*normalizedSecant f (k+4)+3*(normalizedSecant f (k+1)-normalizedSecant f (k+3)) := by
  have ha : (k+1) % 2 ≠ 0 := by omega
  have hb : (k+3) % 2 ≠ 0 := by omega
  have hc : (k+4) % 2 = 0 := by omega
  simp only [twoDifference,normalizedSecant,ha,hb,hc,if_true,if_false,
    show k+4+1 = k+3+2 by omega, show k+4-1 = k+1+2 by omega,
    show k+1-1 = k by omega, show k+3-1 = k+2 by omega]
  ring

theorem pair_from_secants (f : ℤ → ℝ) (k : ℤ) (hk : k % 2 = 0) :
    pairDifference f k = 3*normalizedSecant f (k+1)-2*normalizedSecant f (k+2) := by
  have ha : (k+1) % 2 ≠ 0 := by omega
  have hb : (k+2) % 2 = 0 := by omega
  simp only [pairDifference,normalizedSecant,ha,hb,if_true,if_false,
    show k+1-1 = k by omega,show k+2+1 = k+1+2 by omega,
    show k+2-1 = k+1 by omega]
  ring

/-- A bounded per-step forcing costs at most three times its size. -/
theorem parity_mode_budget (u : ℕ → ℝ) (K j : ℕ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ i, j ≤ i → i < j+K → |u i-(-(2/3))*u (i+1)| ≤ E) :
    |u j| ≤ (2/3 : ℝ)^K*|u (j+K)|+3*E := by
  induction K generalizing j with
  | zero =>
    simp only [pow_zero, Nat.add_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ K ih =>
    have hstep : |u j| ≤ (2/3)*|u (j+1)|+E := by
      have ht := abs_add_le ((-(2/3 : ℝ))*u (j+1)) (u j-(-(2/3 : ℝ))*u (j+1))
      rw [show (-(2/3 : ℝ))*u (j+1)+(u j-(-(2/3 : ℝ))*u (j+1)) = u j by ring,
        abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2/3)] at ht
      exact ht.trans (add_le_add_left (h j le_rfl (by omega)) _)
    calc
      _ ≤ (2/3)*|u (j+1)|+E := hstep
      _ ≤ (2/3)*((2/3 : ℝ)^K*|u ((j+1)+K)|+3*E)+E :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih (j+1) (fun i h₁ h₂ => h i (by omega) (by omega))) (by norm_num)) _
      _ = _ := by rw [show j+1+K = j+(K+1) by omega,pow_succ]; ring

end InterpolationParityTurns
