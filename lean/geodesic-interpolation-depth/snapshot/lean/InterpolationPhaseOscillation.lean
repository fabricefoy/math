
import InterpolationMovingCenters
import Mathlib.Data.Nat.Choose.Central

open scoped BigOperators

namespace KKM.InterpolationPhaseOscillation

noncomputable def centralWeight (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4^m

theorem centralWeight_nonneg (m : ℕ) : 0 ≤ centralWeight m := by
  unfold centralWeight
  positivity

/-- An elementary decay bound for the peak of the even binomial walk. -/
theorem centralWeight_square_le (m : ℕ) :
    (centralWeight m)^2 ≤ 1/((m : ℝ)+1) := by
  induction m with
  | zero => norm_num [centralWeight, Nat.centralBinom_zero]
  | succ m ih =>
    have hnat := Nat.succ_mul_centralBinom_succ m
    have hcast : ((m : ℝ)+1)*(Nat.centralBinom (m+1) : ℝ) =
        2*(2*(m : ℝ)+1)*(Nat.centralBinom m : ℝ) := by exact_mod_cast hnat
    have he : centralWeight (m+1) = ((2*(m : ℝ)+1)/(2*((m : ℝ)+1)))*centralWeight m := by
      unfold centralWeight
      rw [pow_succ]
      field_simp
      linear_combination (2 * (4 : ℝ)^m) * hcast
    have hineq : ((2*(m : ℝ)+1)/(2*((m : ℝ)+1)))^2/( (m : ℝ)+1) ≤
        1/((m : ℝ)+2) := by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hden : 0 < (m : ℝ)+1 := by positivity
      have hden' : 0 < (m : ℝ)+2 := by positivity
      rw [div_pow, div_div]
      apply (div_le_div_iff₀ (by positivity) hden').2
      nlinarith only [hm]
    rw [he, mul_pow, Nat.cast_succ, show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans
      (by simpa only [div_eq_mul_inv, one_mul] using hineq)

private noncomputable def row (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => ((2*m).choose k : ℝ)/4^m

private theorem row_start (m : ℕ) : row m 0 = 0 := rfl

private theorem row_end (m : ℕ) : row m (2*m+2) = 0 := by
  change (((2*m).choose (2*m+1) : ℕ) : ℝ)/4^m = 0
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]

private theorem row_center (m : ℕ) : row m (m+1) = centralWeight m := rfl

private theorem row_increase {m k : ℕ} (hk : k < m+1) :
    row m k ≤ row m (k+1) := by
  cases k with
  | zero => change 0 ≤ ((2*m).choose 0 : ℝ)/4^m; positivity
  | succ k =>
    change ((2*m).choose k : ℝ)/4^m ≤ ((2*m).choose (k+1) : ℝ)/4^m
    have h := Nat.choose_le_succ_of_lt_half_left (n := 2*m) (r := k) (by omega)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem row_decrease {m k : ℕ} (hk : m+1 ≤ k) :
    row m (k+1) ≤ row m k := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1,by omega⟩
  change ((2*m).choose (r+1) : ℝ)/4^m ≤ ((2*m).choose r : ℝ)/4^m
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hr : r+1 ≤ 2*m
  · have hsym := Nat.choose_symm hr
    have hsym' := Nat.choose_symm (show r ≤ 2*m by omega)
    rw [← hsym, ← hsym']
    have he : 2*m-r = (2*m-(r+1))+1 := by omega
    rw [he]
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left (n := 2*m) (r := 2*m-(r+1)) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2*m < r+1),Nat.cast_zero]
    positivity

private theorem range_diff (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a (k+1)-a k) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem row_total_variation (m : ℕ) :
    ∑ k ∈ Finset.range (2*m+2), |row m (k+1)-row m k| = 2*centralWeight m := by
  rw [show 2*m+2 = (m+1)+(m+1) by omega, Finset.sum_range_add]
  have ha : (∑ k ∈ Finset.range (m+1), |row m (k+1)-row m k|) =
      ∑ k ∈ Finset.range (m+1), (row m (k+1)-row m k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [abs_of_nonneg (sub_nonneg.mpr (row_increase (Finset.mem_range.mp hk)))]
  have hb : (∑ k ∈ Finset.range (m+1), |row m (m+1+k+1)-row m (m+1+k)|) =
      -(∑ k ∈ Finset.range (m+1), (row m (m+1+(k+1))-row m (m+1+k))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [abs_of_nonpos (sub_nonpos.mpr (row_decrease (by omega : m+1 ≤ m+1+k)))]
    ring_nf
  rw [ha,hb,range_diff]
  change row m (m+1)-row m 0 + -(∑ k ∈ Finset.range (m+1),
    ((fun k => row m (m+1+k)) (k+1) - (fun k => row m (m+1+k)) k)) = _
  rw [range_diff (fun k => row m (m+1+k)), show m+1+(m+1) = 2*m+2 by omega,add_zero,row_start,row_end,row_center]
  ring

/-- An even walk average changes by at most twice its peak atom times
the input bound when the starting column moves two lattice steps. -/
theorem even_walk_shift_le (f : ℕ → ℝ) (m : ℕ) {B : ℝ}
    (hf : ∀ k ≤ 2*m+1, |f k| ≤ B) :
    |(∑ k ∈ Finset.range (2*m+1),
        (((2*m).choose k : ℝ)/4^m)*(f (k+1)-f k))| ≤ 2*centralWeight m*B := by
  have he : (∑ k ∈ Finset.range (2*m+1), row m (k+1)*(f (k+1)-f k)) =
      ∑ k ∈ Finset.range (2*m+2), (row m k-row m (k+1))*f k := by
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
    have hleft : (∑ k ∈ Finset.range ((2*m+1)+1), row m k*f k) =
        ∑ k ∈ Finset.range (2*m+1), row m (k+1)*f (k+1) := by
      rw [Finset.sum_range_succ', row_start,zero_mul,add_zero]
    have hright : (∑ k ∈ Finset.range ((2*m+1)+1), row m (k+1)*f k) =
        ∑ k ∈ Finset.range (2*m+1), row m (k+1)*f k := by
      rw [Finset.sum_range_succ, show 2*m+1+1 = 2*m+2 by omega,row_end,zero_mul,add_zero]
    rw [show 2*m+2 = (2*m+1)+1 by omega,hleft,hright]
  change |(∑ k ∈ Finset.range (2*m+1), row m (k+1)*(f (k+1)-f k))| ≤ _
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (2*m+2), |row m (k+1)-row m k| * B := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_sub_comm (row m k) (row m (k+1))]
      exact mul_le_mul_of_nonneg_left (hf k (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, row_total_variation]


/-- Phase cancellation after a short walk, when the test varies by at most
V across its final columns. The cosine moment is supplied separately. -/
theorem phase_test_bound {I : Type*} (s : Finset I) (w ξ f : I → ℝ)
    {B V ρ f₀ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (hf₀ : |f₀| ≤ B)
    (hphase : |∑ i ∈ s, w i*Real.cos (ξ i)| ≤ ρ)
    (hvar : ∀ i ∈ s, |f i-f₀| ≤ V) :
    |∑ i ∈ s, w i*(Real.cos (ξ i)*f i)| ≤ B*ρ+V := by
  have H : (∑ i ∈ s, w i*(Real.cos (ξ i)*f i)) =
      f₀*(∑ i ∈ s, w i*Real.cos (ξ i)) +
      ∑ i ∈ s, w i*(Real.cos (ξ i)*(f i-f₀)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [H]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hf₀ hphase (abs_nonneg _) ((abs_nonneg _).trans hf₀)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, w i*V := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (hw i hi),abs_mul]
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        have hc : |Real.cos (ξ i)| ≤ 1 :=
          abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
        simpa only [one_mul] using mul_le_mul hc (hvar i hi) (abs_nonneg _) zero_le_one
      _ = _ := by rw [← Finset.sum_mul,hm,one_mul]

/-- A nonnegative cost is charged at most K times over overlapping
windows of length K. This applies to discarded mass and to defects. -/
theorem window_sum_bound (u : ℕ → ℝ) (n K : ℕ) (hu : ∀ j, 0 ≤ u j) :
    (∑ j ∈ Finset.range n, ∑ r ∈ Finset.range K, u (j+r)) ≤
      (K : ℝ)*∑ j ∈ Finset.range (n+K), u j := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range K, ∑ j ∈ Finset.range (n+K), u j := by
      apply Finset.sum_le_sum
      intro r hr
      have hs : (Finset.range (r+n)) ⊆ Finset.range (n+K) := by
        intro j hj
        have := Finset.mem_range.mp hj
        have := Finset.mem_range.mp hr
        exact Finset.mem_range.mpr (by omega)
      have h := Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hu j)
      rw [Finset.sum_range_add] at h
      have hp : 0 ≤ ∑ j ∈ Finset.range r, u j := Finset.sum_nonneg fun j _ => hu j
      simpa only [Nat.add_comm r] using (le_add_of_nonneg_left hp).trans h
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Convert the weighted square budget to a weighted absolute budget
over the same collection of active gates. -/
theorem weighted_defect_bound {I : Type*} (s : Finset I) (w d : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*|d i|)^2 ≤ (∑ i ∈ s, w i)*(∑ i ∈ s, w i*d i^2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i hi => hw i hi) (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i _
  rw [mul_pow,sq_abs]
  ring

/-- The two error sums from a finite smoothing window retain the original
mass and square-defect budgets, independent of the number of live slots. -/
theorem signed_window_budget (charge defect lost : ℕ → ℝ) (n K : ℕ)
    {S D A : ℝ} (hA : 0 ≤ A)
    (he : ∀ j, 0 ≤ defect j) (hl : ∀ j, 0 ≤ lost j)
    (heTotal : ∑ j ∈ Finset.range (n+K), defect j ≤ S)
    (hlTotal : ∑ j ∈ Finset.range (n+K), lost j ≤ 1)
    (hc : ∀ j ∈ Finset.range n, |charge j| ≤
      D+A*(∑ r ∈ Finset.range K, lost (j+r))+
        (∑ r ∈ Finset.range K, defect (j+r))) :
    |∑ j ∈ Finset.range n, charge j| ≤ (n : ℝ)*D+(K : ℝ)*A+(K : ℝ)*S := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hc).trans ?_)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  have he' := (window_sum_bound defect n K he).trans
    (mul_le_mul_of_nonneg_left heTotal (Nat.cast_nonneg _))
  have hl' := (window_sum_bound lost n K hl).trans
    (mul_le_mul_of_nonneg_left hlTotal (Nat.cast_nonneg _))
  have H := mul_le_mul_of_nonneg_left hl' hA
  rw [mul_one] at H
  nlinarith only [H,he']


/-- Balanced averaging and signed half-difference on neighboring columns. -/
noncomputable def phaseMean (f : ℤ → ℝ) (x : ℤ) : ℝ := (f (x-1)+f (x+1))/2

noncomputable def phaseDiff (f : ℤ → ℝ) (x : ℤ) : ℝ := (f (x+1)-f (x-1))/2

noncomputable def phaseWalk : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | m+1, f => phaseMean (phaseWalk m f)

/-- A balanced prefix of k steps damps the phase cosine by cos(η)^k. -/
theorem phaseWalk_cos (k : ℕ) (α η : ℝ) (x : ℤ) :
    phaseWalk k (fun z => Real.cos (α+η*(z : ℝ))) x =
      (Real.cos η)^k*Real.cos (α+η*(x : ℝ)) := by
  induction k generalizing x with
  | zero => simp [phaseWalk]
  | succ k ih =>
    simp only [phaseWalk,phaseMean,ih,Int.cast_sub,Int.cast_add,Int.cast_one,pow_succ]
    rw [show α+η*((x:ℝ)-1) = α+η*(x:ℝ)-η by ring,
      show α+η*((x:ℝ)+1) = α+η*(x:ℝ)+η by ring, Real.cos_sub (α+η*(x:ℝ)) η, Real.cos_add (α+η*(x:ℝ)) η]
    ring

private theorem phaseMean_sum (n : ℕ) (f : ℕ → ℤ → ℝ) (x : ℤ) :
    phaseMean (fun z => ∑ k ∈ Finset.range n, f k z) x =
      ∑ k ∈ Finset.range n, phaseMean (f k) x := by
  unfold phaseMean
  rw [← Finset.sum_add_distrib,Finset.sum_div]

/-- Replacing the signed difference of a center by its smoothed future
value costs only the midpoint defects encountered in the window. -/
theorem smooth_center_defect (C : ℕ → ℤ → ℝ) (j m : ℕ) (x : ℤ) :
    |phaseDiff (C j) x - phaseWalk m (phaseDiff (C (j+m))) x| ≤
      ∑ k ∈ Finset.range m, phaseWalk (k+1)
        (fun z => |C (j+k) z-phaseMean (C (j+k+1)) z|) x := by
  induction m generalizing j x with
  | zero => simp [phaseWalk]
  | succ m ih =>
    have he : phaseDiff (C j) x - phaseWalk (m+1) (phaseDiff (C (j+(m+1)))) x =
      phaseDiff (fun z => C j z-phaseMean (C (j+1)) z) x +
      phaseMean (fun z =>
        phaseDiff (C (j+1)) z-phaseWalk m (phaseDiff (C (j+1+m))) z) x := by
      rw [show j+(m+1) = j+1+m by omega]
      dsimp only [phaseWalk,phaseDiff,phaseMean]
      ring
    let cost (k : ℕ) := phaseWalk (k+1)
      (fun z => |C (j+k) z-phaseMean (C (j+k+1)) z|) x
    change _ ≤ ∑ k ∈ Finset.range (m+1), cost k
    rw [he, Finset.sum_range_succ',add_comm (∑ k ∈ Finset.range m, cost (k+1)) (cost 0)]
    calc
      _ ≤ |phaseDiff (fun z => C j z-phaseMean (C (j+1)) z) x| +
          |phaseMean (fun z =>
            phaseDiff (C (j+1)) z-phaseWalk m (phaseDiff (C (j+1+m))) z) x| := abs_add_le _ _
      _ ≤ _ := by
        apply add_le_add
        · have h := abs_sub (C j (x+1)-phaseMean (C (j+1)) (x+1))
            (C j (x-1)-phaseMean (C (j+1)) (x-1))
          simp only [cost,phaseWalk,phaseMean,phaseDiff,abs_div,
            abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_zero]
          apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
          simpa only [phaseMean] using (h.trans_eq (add_comm _ _))
        · have hl := ih (j+1) (x-1)
          have hr := ih (j+1) (x+1)
          simp only [phaseMean,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          calc
            _ ≤ (|phaseDiff (C (j+1)) (x-1)-phaseWalk m (phaseDiff (C (j+1+m))) (x-1)| +
                |phaseDiff (C (j+1)) (x+1)-phaseWalk m (phaseDiff (C (j+1+m))) (x+1)|)/2 :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
            _ ≤ ((∑ k ∈ Finset.range m, phaseWalk (k+1)
                (fun z => |C (j+1+k) z-phaseMean (C (j+1+k+1)) z|) (x-1)) +
                  (∑ k ∈ Finset.range m, phaseWalk (k+1)
                (fun z => |C (j+1+k) z-phaseMean (C (j+1+k+1)) z|) (x+1)))/2 :=
              div_le_div_of_nonneg_right (add_le_add hl hr) (by norm_num)
            _ = _ := by
              change phaseMean (fun z => ∑ k ∈ Finset.range m, phaseWalk (k+1)
                (fun w => |C (j+1+k) w-phaseMean (C (j+1+k+1)) w|) z) x = _
              rw [phaseMean_sum]
              apply Finset.sum_congr rfl
              intro k _
              rw [show j+1+k = j+(k+1) by omega]
              rfl


/-- The iterated nearest-neighbor average has the binomial weights. -/
theorem phaseWalk_eq_binomial (m : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    phaseWalk m f x = (∑ r ∈ Finset.range (m+1),
      (m.choose r : ℝ)*f (x+2*(r:ℤ)-(m:ℤ)))/2^m := by
  induction m generalizing x with
  | zero => simp [phaseWalk]
  | succ m ih =>
    let F (r : ℕ) := f (x+2*(r:ℤ)-((m+1:ℕ):ℤ))
    have hshift (r : ℕ) : f (x+1+2*(r:ℤ)-(m:ℤ)) = F (r+1) := by
      dsimp [F]
      push_cast
      congr 1
      ring
    have hstay (r : ℕ) : f (x-1+2*(r:ℤ)-(m:ℤ)) = F r := by
      dsimp [F]
      push_cast
      congr 1
      ring
    have hpascal : (∑ r ∈ Finset.range (m+1), (m.choose r : ℝ)*F r) +
        (∑ r ∈ Finset.range (m+1), (m.choose r : ℝ)*F (r+1)) =
      ∑ r ∈ Finset.range (m+2), ((m+1).choose r : ℝ)*F r := by
      rw [Finset.sum_range_succ' (n := m+1) (f := fun r => ((m+1).choose r : ℝ)*F r),
        Finset.sum_range_succ' (n := m) (f := fun r => (m.choose r : ℝ)*F r),
        Finset.sum_range_succ (n := m) (f := fun r => (m.choose r : ℝ)*F (r+1))]
      simp only [Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,one_mul]
      rw [Finset.sum_range_succ (n := m) (f := fun r => ((m+1).choose (r+1) : ℝ)*F (r+1))]
      simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_succ_succ,Nat.cast_add,add_mul,
        Finset.sum_add_distrib]
      ring
    simp only [phaseWalk,phaseMean,ih,hshift,hstay,pow_succ, ← add_div]
    change ((∑ r ∈ Finset.range (m+1), (m.choose r : ℝ)*F r) +
        (∑ r ∈ Finset.range (m+1), (m.choose r : ℝ)*F (r+1)))/2^m/2 =
      (∑ r ∈ Finset.range (m+2), ((m+1).choose r : ℝ)*F r)/(2^m*2)
    rw [hpascal, div_div]


noncomputable def binomialSmooth (m : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2*m+1), ((2*m).choose r : ℝ)/4^m * f (k+r)

private theorem binomialSmooth_bound (m k : ℕ) (f : ℕ → ℝ) {B : ℝ}
    (hf : ∀ r ≤ k+2*m, |f r| ≤ B) : |binomialSmooth m f k| ≤ B := by
  have hw : (∑ r ∈ Finset.range (2*m+1), ((2*m).choose r : ℝ)/4^m) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact div_self (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.range (2*m+1), ((2*m).choose r : ℝ)/4^m * B := by
      apply Finset.sum_le_sum
      intro r hr
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((2*m).choose r : ℝ)/4^m)]
      refine mul_le_mul_of_nonneg_left (hf _ ?_) (by positivity)
      have := Finset.mem_range.mp hr
      omega
    _ = _ := by rw [← Finset.sum_mul,hw,one_mul]

private theorem binomialSmooth_offset (m k : ℕ) (f : ℕ → ℝ) {B : ℝ}
    (hf : ∀ r ≤ k+2*m, |f r| ≤ B) :
    |binomialSmooth m f k-binomialSmooth m f 0| ≤ (k : ℝ)*(2*centralWeight m*B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift := even_walk_shift_le (fun r => f (k+r)) m
      (fun r hr => hf (k+r) (by omega))
    have hchange : |binomialSmooth m f (k+1)-binomialSmooth m f k| ≤
        2*centralWeight m*B := by
      unfold binomialSmooth
      rw [← Finset.sum_sub_distrib]
      simpa only [mul_sub, Nat.add_right_comm k 1] using hshift
    rw [show binomialSmooth m f (k+1)-binomialSmooth m f 0 =
      (binomialSmooth m f (k+1)-binomialSmooth m f k) +
        (binomialSmooth m f k-binomialSmooth m f 0) by ring,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add hchange (ih (fun r hr => hf r (by omega))) |>.trans_eq (add_comm _ _))

/-- A prefix damps the cosine and the following even walk smooths the
signed test. Only the values in the reachable interval need be bounded. -/
theorem smoothed_phase_test_bound {I : Type*} (s : Finset I) (w ξ : I → ℝ)
    (column : I → ℕ) (f : ℕ → ℝ) (m k : ℕ) {B ρ : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (hcol : ∀ i ∈ s, column i ≤ k) (hf : ∀ r ≤ k+2*m, |f r| ≤ B)
    (hphase : |∑ i ∈ s, w i*Real.cos (ξ i)| ≤ ρ) :
    |∑ i ∈ s, w i*(Real.cos (ξ i)*binomialSmooth m f (column i))| ≤
      B*(ρ+2*(k : ℝ)*centralWeight m) := by
  have h₀ := binomialSmooth_bound m 0 f (fun r hr => hf r (by omega))
  have hv (i) (hi : i ∈ s) : |binomialSmooth m f (column i)-binomialSmooth m f 0| ≤
      (k : ℝ)*(2*centralWeight m*B) := by
    refine (binomialSmooth_offset m (column i) f (fun r hr => hf r (by have := hcol i hi; omega))).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol i hi)
      (mul_nonneg (mul_nonneg (by norm_num) (centralWeight_nonneg _)) hB)
  have H := phase_test_bound s w ξ (fun i => binomialSmooth m f (column i)) hw hm h₀ hphase hv
  exact H.trans_eq (by ring)


/-- A starting slot whose window contains a stopped history can be
charged to the mass of stopped histories in that window. -/
theorem bad_window_mass_le {A W : Type*} [Fintype A] [Fintype W]
    (w : A → ℝ) (stop : A → W → Prop) [DecidableRel stop]
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i : A, if ∃ p : W, stop i p then w i else 0) ≤
      ∑ i : A, w i*((Finset.univ.filter (stop i)).card : ℝ) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ∃ p : W, stop i p
  · rw [if_pos hi]
    obtain ⟨p,hp⟩ := hi
    have hc : 0 < (Finset.univ.filter (stop i)).card :=
      Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ p,hp⟩⟩
    have h : (1:ℝ) ≤ ((Finset.univ.filter (stop i)).card : ℝ) := by exact_mod_cast hc
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw i)
  · rw [if_neg hi]
    exact mul_nonneg (hw i) (Nat.cast_nonneg _)

end KKM.InterpolationPhaseOscillation
