import InterpolationParityTurns

open scoped BigOperators

namespace InterpolationMeshCommutator

open InterpolationParityTurns (twoDifference)
open InterpolationMeshTurnSparsity (avg)

def phase (odd : Bool) (k : ℤ) : ℤ :=
  (k - (if odd then 1 else 0)) % 3

def leftJump (odd : Bool) (z : ℤ) : ℤ := if odd || z == 1 then 1 else 2

def rightJump (odd : Bool) (z : ℤ) : ℤ := if odd && z != 2 then 2 else 1

noncomputable def average (odd : Bool) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  let l := leftJump odd (phase odd k)
  let r := rightJump odd (phase odd k)
  avg ((l : ℝ) / ((l : ℝ) + (r : ℝ))) (f (k-l)) (f (k+r))

noncomputable def envelope (odd : Bool) (k : ℤ) : ℝ :=
  if phase odd k = 0 then 1 else 0

theorem phase_bounds (odd : Bool) (k : ℤ) : 0 ≤ phase odd k ∧ phase odd k < 3 := by
  cases odd <;> simp [phase, Int.emod_nonneg, Int.emod_lt_of_pos]

theorem phase_next (odd : Bool) (k a : ℤ) :
    phase (!odd) (k+a) =
      (phase odd k + a + (if odd then 1 else -1)) % 3 := by
  cases odd <;> simp [phase] <;> omega

theorem zero_child_defect (odd : Bool) (k : ℤ) :
    envelope (!odd) (k-leftJump odd (phase odd k)) = envelope odd k ∧
    envelope (!odd) (k+rightJump odd (phase odd k)) = envelope odd k := by
  obtain ⟨ha, hb⟩ := phase_bounds odd k
  simp only [envelope, sub_eq_add_neg, phase_next]
  generalize phase odd k = z at *
  cases odd <;> interval_cases z <;> norm_num [leftJump, rightJump]

theorem zero_average_defect (odd : Bool) (k : ℤ) :
    average odd (envelope (!odd)) k = envelope odd k := by
  obtain ⟨hl, hr⟩ := zero_child_defect odd k
  simp only [average, hl, hr, avg]
  ring

/-- The conditional next expectation from the two recurrent phases B1 and B2. -/
theorem transition_B (f : ℤ → ℝ) (k : ℤ) :
    (phase false k = 1 →
      average false (fun j => f (phase true j)) k = (f 1 + f 2)/2) ∧
    (phase false k = 2 →
      average false (fun j => f (phase true j)) k = f 2) ∧
    (phase true k = 1 →
      average true (fun j => f (phase false j)) k = f 1) ∧
    (phase true k = 2 →
      average true (fun j => f (phase false j)) k = (f 1 + f 2)/2) := by
  have hEven (a : ℤ) : phase true (a+k) = (phase false k+a-1)%3 := by
    simpa [add_comm a k, sub_eq_add_neg] using phase_next false k a
  have hOdd (a : ℤ) : phase false (a+k) = (phase true k+a+1)%3 := by
    simpa [add_comm a k] using phase_next true k a
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [average, sub_eq_add_neg, h, leftJump, rightJump, avg] <;>
    ring_nf <;> simp only [hEven, hOdd, h] <;> norm_num <;> ring

theorem two_difference_B (odd : Bool) (k : ℤ) (h : phase odd k ≠ 0) :
    twoDifference (envelope odd) k = if phase odd k = 1 then 1 else 0 := by
  obtain ⟨ha, hb⟩ := phase_bounds odd k
  have hk : phase odd (k+2) = (phase odd k + 2) % 3 := by
    cases odd with
    | false => simp [phase]
    | true => simp [phase]; omega
  simp only [twoDifference, envelope, hk, h, if_false, sub_zero]
  generalize phase odd k = z at *
  interval_cases z <;> simp_all

theorem zero_secant (odd : Bool) (k : ℤ) :
    envelope (!odd) (k+rightJump odd (phase odd k)) -
      envelope (!odd) (k-leftJump odd (phase odd k)) = 0 := by
  obtain ⟨hl, hr⟩ := zero_child_defect odd k
  rw [hl, hr, sub_self]

def step (odd : Bool) (k : ℤ) (right : Bool) : ℤ :=
  if right then k+rightJump odd (phase odd k) else k-leftJump odd (phase odd k)

def endColumn (odd : Bool) (k : ℤ) : List Bool → ℤ
  | [] => k
  | b :: bs => endColumn (!odd) (step odd k b) bs

/-- Representatives of the six-step shifts; the stencil is invariant under k ↦ k+3. -/
theorem six_step_words :
    endColumn false 0 [false,false,true,false,true,false] = -3 ∧
    endColumn false 0 [true,false,true,false,true,false] = 0 ∧
    endColumn false 0 [false,false,true,true,true,true] = 3 ∧
    endColumn false 1 [false,false,false,true,false,true] = -2 ∧
    endColumn false 1 [false,true,false,true,false,true] = 1 ∧
    endColumn false 1 [false,false,true,true,true,true] = 4 ∧
    endColumn false 2 [false,false,true,false,true,false] = -1 ∧
    endColumn false 2 [true,false,true,false,true,false] = 2 ∧
    endColumn false 2 [true,true,true,true,false,false] = 5 := by
  decide

theorem step_period (odd : Bool) (k : ℤ) (b : Bool) :
    step odd (k+3) b = step odd k b+3 := by
  have h : phase odd (k+3) = phase odd k := by
    cases odd with
    | false => simp [phase]
    | true => simp [phase]; omega
  cases b <;> simp [step, h] <;> omega

theorem endColumn_period (word : List Bool) (odd : Bool) (k : ℤ) :
    endColumn odd (k+3) word = endColumn odd k word+3 := by
  induction word generalizing odd k with
  | nil => rfl
  | cons b bs ih => simp only [endColumn, step_period, ih]

/-- The unshifted commutator is the current difference minus its transported successor. -/
theorem commutator_on_harmonic (odd : Bool) (k : ℤ) :
    twoDifference (average odd (envelope (!odd))) k -
      average odd (twoDifference (envelope (!odd))) k =
      twoDifference (envelope odd) k - average odd (twoDifference (envelope (!odd))) k := by
  simp only [twoDifference, zero_average_defect]

theorem signed_window_telescope (expectation : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (expectation i - expectation (i+1))) =
      expectation 0 - expectation n := by
  induction n with
  | zero => simp
  | succ n hn => rw [Finset.sum_range_succ, hn]; ring

theorem signed_window_with_defects (difference defect contribution : ℕ → ℝ)
    (h : ∀ i, contribution i = difference i - difference (i+1) - defect i) (n : ℕ) :
    (∑ i ∈ Finset.range n, contribution i) =
      difference 0 - difference n - ∑ i ∈ Finset.range n, defect i := by
  simp_rw [h]
  rw [Finset.sum_sub_distrib, signed_window_telescope]

theorem weighted_visit_residual {ι : Type*} (visits : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ visits, 0 ≤ w i) (hc : ∀ i ∈ visits, 1/4 ≤ |c i|) :
    (1/4 : ℝ) * (∑ i ∈ visits, w i) ≤ ∑ i ∈ visits, w i * |c i| := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_comm (1/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)

/-- Mass of B1 at an even cut, after one even-to-even block. -/
noncomputable def blockMass (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n+1 => 1/2 + blockMass initial n / 4

theorem stationary_phase_masses :
    ((2/3 : ℝ)/2 = 1/3) ∧ ((1/3 : ℝ) + (1-1/3)/2 = 2/3) := by
  constructor <;> norm_num

theorem blockMass_eq (a : ℝ) (m : ℕ) :
    blockMass a m = 2/3 + (1/4 : ℝ)^m*(a-2/3) := by
  induction m with
  | zero => simp [blockMass]
  | succ m hm => rw [blockMass, hm, pow_succ]; ring

theorem both_block_residuals_ge (m : ℕ) (hm : 0 < m) :
    (1/4 : ℝ) ≤ |1-blockMass 1 m| ∧ (1/4 : ℝ) ≤ |0-blockMass 0 m| := by
  have hp : (1/4 : ℝ)^m ≤ 1/4 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [blockMass_eq, blockMass_eq]
  exact ⟨le_trans (by linarith) (le_abs_self _),
    le_trans (by linarith) (neg_le_abs _)⟩

/-- First average all future histories and sum the signed commutators, then take
the absolute value at the starting visit and average over stationary even visits. -/
theorem stationary_conditional_residual (m : ℕ) :
    (2/3 : ℝ)*|1-blockMass 1 m|+(1/3 : ℝ)*|0-blockMass 0 m| =
      (4/9 : ℝ)*(1-(1/4 : ℝ)^m) := by
  rw [blockMass_eq, blockMass_eq]
  have hlow : 0 ≤ (1/4 : ℝ)^m := pow_nonneg (by norm_num) _
  have hhigh : (1/4 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (2/3 + (1/4 : ℝ)^m*(1-2/3))),
    abs_of_nonpos (by linarith : 0 - (2/3 + (1/4 : ℝ)^m*(0-2/3)) ≤ 0)]
  ring

/-- The square-moment argument for an affine residual at stationary transport. -/
theorem stationary_residual_variance {ι : Type*} (s : Finset ι)
    (w p lo hi : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, p i < 1)
    (hstationary : ∑ i ∈ s, w i * avg (p i) (lo i ^ 2) (hi i ^ 2) =
      ∑ i ∈ s, w i * avg (p i) (lo i) (hi i) ^ 2)
    {i : ι} (hi_mem : i ∈ s) (hi_mass : 0 < w i) : lo i = hi i := by
  have hidentity (j : ι) :
      w j * avg (p j) (lo j ^ 2) (hi j ^ 2) -
        w j * avg (p j) (lo j) (hi j) ^ 2 =
      (w j * (1-p j) * p j) * (lo j-hi j)^2 := by
    unfold avg
    ring
  have hsum : ∑ j ∈ s, (w j * (1-p j) * p j) * (lo j-hi j)^2 = 0 := by
    simp_rw [← hidentity]
    rw [Finset.sum_sub_distrib, hstationary, sub_self]
  have hn (j : ι) (hj : j ∈ s) :
      0 ≤ (w j * (1-p j) * p j) * (lo j-hi j)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hw j hj) (by linarith [hq j hj]))
      (hp j hj).le) (sq_nonneg _)
  have hle := Finset.single_le_sum hn hi_mem
  rw [hsum] at hle
  by_contra hne
  have hpos := mul_pos (mul_pos (mul_pos hi_mass (by linarith [hq i hi_mem] : 0 < 1-p i))
    (hp i hi_mem)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  exact (not_lt_of_ge hle) hpos

end InterpolationMeshCommutator
