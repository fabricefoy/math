import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A positive majorant for the analytic first-order Cauchy problem.
The scalar weights are closed under convolution up to a fixed constant. -/

open Finset
open scoped BigOperators Topology

namespace KKM.CauchyKowalevskiMajorant

noncomputable def weight (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_zero : weight 0 = 1 / 2 := by norm_num [weight]
theorem weight_one : weight 1 = 1 / 6 := by norm_num [weight]

theorem sum_weight (n : ℕ) : (∑ i ∈ range n, weight i) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    unfold weight
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    have h₃ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem weight_le_four {i n : ℕ} (h : n ≤ 2 * i) : weight i ≤ 4 * weight n := by
  have hn : (n : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast h
  have h₁ : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by linarith
  have h₂ : (n : ℝ) + 2 ≤ 2 * ((i : ℝ) + 2) := by linarith
  have he := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  unfold weight
  rw [mul_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)

private theorem weight_mul_le (i j : ℕ) :
    weight i * weight j ≤ 4 * weight (i + j) * (weight i + weight j) := by
  by_cases h : i ≤ j
  · have hj : weight j ≤ 4 * weight (i + j) := weight_le_four (by omega)
    calc
      _ ≤ weight i * (4 * weight (i + j)) := mul_le_mul_of_nonneg_left hj (weight_pos i).le
      _ ≤ _ := by nlinarith [mul_nonneg (weight_pos (i+j)).le (weight_pos j).le]
  · have hi : weight i ≤ 4 * weight (i + j) := weight_le_four (by omega)
    calc
      _ ≤ (4 * weight (i + j)) * weight j := mul_le_mul_of_nonneg_right hi (weight_pos j).le
      _ ≤ _ := by nlinarith [mul_nonneg (weight_pos (i+j)).le (weight_pos i).le]

/-- A uniform bound for the Cauchy product of two copies of the weight. -/
theorem weight_convolution (n : ℕ) :
    (∑ ij ∈ Finset.antidiagonal n, weight ij.1 * weight ij.2) ≤ 8 * weight n := by
  calc
    _ ≤ ∑ ij ∈ Finset.antidiagonal n, 4 * weight n * (weight ij.1 + weight ij.2) := by
      apply sum_le_sum
      intro ij hij
      simpa only [Finset.mem_antidiagonal.mp hij] using weight_mul_le ij.1 ij.2
    _ = 4 * weight n * (2 * (∑ i ∈ range (n+1), weight i)) := by
      rw [← mul_sum]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => weight i + weight j)]
      rw [sum_add_distrib]
      have h : (∑ i ∈ range (n+1), weight (n-i)) = ∑ i ∈ range (n+1), weight i := by
        simpa using sum_range_reflect weight (n+1)
      rw [h]
      ring
    _ ≤ _ := by
      rw [sum_weight]
      have hp : 0 ≤ 1 / (((n+1 : ℕ) : ℝ)+1) := by positivity
      nlinarith [mul_nonneg hp (weight_pos n).le]

abbrev Series := PowerSeries ℝ

/-- Coefficients of a scalar series lie below a nonnegative multiple
of the fixed majorant profile. -/
def Bounded (a : Series) (C : ℝ) : Prop :=
  ∀ n, 0 ≤ PowerSeries.coeff ℝ n a ∧ PowerSeries.coeff ℝ n a ≤ C * weight n

theorem bounded_add {a b : Series} {A B : ℝ} (ha : Bounded a A) (hb : Bounded b B) :
    Bounded (a + b) (A + B) := by
  intro n
  rw [map_add, add_mul]
  exact ⟨add_nonneg (ha n).1 (hb n).1, add_le_add (ha n).2 (hb n).2⟩

theorem bounded_scale {a : Series} {A c : ℝ} (ha : Bounded a A) (hc : 0 ≤ c) :
    Bounded (PowerSeries.C ℝ c * a) (c * A) := by
  intro n
  rw [PowerSeries.coeff_C_mul, mul_assoc]
  exact ⟨mul_nonneg hc (ha n).1, mul_le_mul_of_nonneg_left (ha n).2 hc⟩

theorem bounded_mul {a b : Series} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Bounded a A) (hb : Bounded b B) : Bounded (a * b) (8 * A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine ⟨sum_nonneg (fun ij _ => mul_nonneg (ha ij.1).1 (hb ij.2).1), ?_⟩
  calc
    _ ≤ ∑ ij ∈ Finset.antidiagonal n, (A * weight ij.1) * (B * weight ij.2) :=
      sum_le_sum fun ij _ => mul_le_mul (ha ij.1).2 (hb ij.2).2 (hb ij.2).1
        (mul_nonneg hA (weight_pos ij.1).le)
    _ = (A * B) * (∑ ij ∈ Finset.antidiagonal n, weight ij.1 * weight ij.2) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (A * B) * (8 * weight n) :=
      mul_le_mul_of_nonneg_left (weight_convolution n) (mul_nonneg hA hB)
    _ = _ := by ring

/-- If the input has zero constant coefficient and is small in the
weighted coefficient norm, the formal geometric inverse is again
bounded by the profile. -/
theorem bounded_geometric_inverse {a : Series} {A : ℝ}
    (ha : Bounded a A) (hA : 0 ≤ A) (hsmall : A ≤ 1 / 8)
    (hzero : PowerSeries.constantCoeff ℝ a = 0) : Bounded ( (1 - a)⁻¹ ) 2 := by
  have hconst : PowerSeries.constantCoeff ℝ (1 - a) = 1 := by simp [hzero]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · subst n
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst, weight_zero]
      rw [PowerSeries.coeff_inv, if_neg hn, hconst, inv_one, neg_one_mul, ← sum_neg_distrib]
      have hchange : ∀ ij ∈ Finset.antidiagonal n,
          -(if ij.2 < n then PowerSeries.coeff ℝ ij.1 (1-a) *
              PowerSeries.coeff ℝ ij.2 (1-a)⁻¹ else 0) =
            if ij.2 < n then PowerSeries.coeff ℝ ij.1 a *
              PowerSeries.coeff ℝ ij.2 (1-a)⁻¹ else 0 := by
        intro ij hij
        split_ifs with hj
        · have hi : ij.1 ≠ 0 := by
            have := Finset.mem_antidiagonal.mp hij
            omega
          simp [PowerSeries.coeff_one, hi]
        · simp
      rw [sum_congr rfl hchange]
      refine ⟨sum_nonneg fun ij _ => ?_, ?_⟩
      · split_ifs with hj
        · exact mul_nonneg (ha ij.1).1 (ih ij.2 hj).1
        · exact le_rfl
      · calc
          _ ≤ ∑ ij ∈ Finset.antidiagonal n, (A * weight ij.1) * (2 * weight ij.2) := by
            apply sum_le_sum
            intro ij _
            split_ifs with hj
            · exact mul_le_mul (ha ij.1).2 (ih ij.2 hj).2 (ih ij.2 hj).1
                (mul_nonneg hA (weight_pos ij.1).le)
            · exact mul_nonneg (mul_nonneg hA (weight_pos ij.1).le)
                (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (weight_pos ij.2).le)
          _ = (A * 2) * (∑ ij ∈ Finset.antidiagonal n, weight ij.1 * weight ij.2) := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by ring
          _ ≤ (A * 2) * (8 * weight n) :=
            mul_le_mul_of_nonneg_left (weight_convolution n) (by positivity)
          _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (weight_pos n).le]

noncomputable def profile : Series := PowerSeries.mk weight

noncomputable def primitive : Series := PowerSeries.mk fun n =>
  if n = 0 then 0 else weight (n-1) / (n : ℝ)

noncomputable def profileTail : Series := PowerSeries.mk fun n =>
  if n = 0 then 0 else weight n

theorem bounded_profile : Bounded profile 1 := by
  intro n
  simpa [profile] using (weight_pos n).le

theorem bounded_tail : Bounded profileTail 1 := by
  intro n
  by_cases h : n = 0 <;> simp [profileTail, h, (weight_pos n).le, weight_zero]

theorem bounded_primitive : Bounded primitive 3 := by
  intro n
  cases n with
  | zero => simp [primitive, weight_zero]
  | succ n =>
    simp only [primitive, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    refine ⟨div_nonneg (weight_pos n).le (by positivity), ?_⟩
    push_cast
    unfold weight
    have h₁ : 0 < (n : ℝ) + 1 := by positivity
    have h₂ : 0 < (n : ℝ) + 2 := by positivity
    have h₃ : 0 < (n : ℝ) + 3 := by positivity
    have h : (n : ℝ) + 3 ≤ 3 * ((n : ℝ)+1)^2 := by nlinarith
    rw [div_div, mul_one_div]
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) h₂.le]

theorem bounded_X : Bounded (PowerSeries.X : Series) 6 := by
  intro n
  by_cases h : n = 1
  · subst n
    norm_num [PowerSeries.coeff_X, weight_one]
  · simp [PowerSeries.coeff_X, h, (weight_pos n).le]

/-- Collapsed argument of the universal geometric majorant. The three
scalars measure coordinate size, state size, and derivative size. -/
noncomputable def geometricArgument (c b d : ℝ) : Series :=
  PowerSeries.C ℝ c * PowerSeries.X + PowerSeries.C ℝ b * primitive +
    PowerSeries.C ℝ d * profileTail

theorem traveling_profile_majorizes (c b d : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsmall : 6*c + 3*b + d ≤ 1 / 8) :
    Bounded ((1 - geometricArgument c b d)⁻¹) 2 := by
  apply bounded_geometric_inverse (A := 6*c + 3*b + d)
  · simpa [geometricArgument, mul_comm c 6, mul_comm b 3] using
      bounded_add (bounded_add (bounded_scale bounded_X hc) (bounded_scale bounded_primitive hb))
        (bounded_scale bounded_tail hd)
  · positivity
  · exact hsmall
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [geometricArgument, primitive, profileTail]


/-- One spatial scale and one normal scale make the geometric argument
small, regardless of system size. The spatial scale is shared by the
physical and parameter variables. -/
theorem exists_scales {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (m q : ℕ) :
    ∃ R L : ℝ, 0 < R ∧ R ≤ L ∧ 0 < L ∧
      6 * (L/r) + 3 * ((m : ℝ)*D*R/r) + (q : ℝ)*m*D*R/L/r ≤ 1/8 := by
  let L := r / 96
  have hL : 0 < L := div_pos hr (by norm_num)
  let k := 3 * (m : ℝ) * D + (q : ℝ) * m * D / L
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let R := min L (r/(16*(k+1)))
  have hR : 0 < R := lt_min hL (div_pos hr (by positivity))
  refine ⟨R,L,hR,min_le_left _ _,hL,?_⟩
  have hm := (le_div_iff₀ (show 0 < 16*(k+1) by positivity)).1
    (show R ≤ r/(16*(k+1)) from min_le_right _ _)
  have hb : R * k ≤ r / 16 := by
    calc
      _ ≤ R * (k+1) := mul_le_mul_of_nonneg_left (by linarith) hR.le
      _ ≤ _ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2 (by
        convert hm using 1
        ring)
  have hlc : 6 * (L/r) = 1/16 := by
    dsimp [L]
    field_simp
    ring
  rw [hlc]
  have hrew : 3 * ((m : ℝ)*D*R/r) + (q : ℝ)*m*D*R/L/r = R*k/r := by
    dsimp [k]
    ring
  rw [add_assoc, hrew]
  have hc : R*k/r ≤ 1/16 := (div_le_iff₀ hr).2 (by nlinarith)
  linarith

/-- Lift a scalar profile to the coefficients of a function of the sum
of time and one collapsed spatial variable. -/
noncomputable def liftCoeff (P : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ((m+n).choose m : ℝ) * P (m+n)

/-- Lifting along the sum of time and a collapsed spatial variable
commutes with the coefficient Cauchy product. -/
theorem liftCoeff_convolution (a b : ℕ → ℝ) (m n : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, ∑ kl ∈ Finset.antidiagonal n,
      liftCoeff a ij.1 kl.1 * liftCoeff b ij.2 kl.2) =
      liftCoeff (fun d => ∑ rs ∈ Finset.antidiagonal d, a rs.1 * b rs.2) m n := by
  let S := Finset.antidiagonal m ×ˢ Finset.antidiagonal n
  let T := Finset.antidiagonal (m+n) ×ˢ Finset.antidiagonal m
  let good (x : (ℕ × ℕ) × (ℕ × ℕ)) := x.2.1 ≤ x.1.1 ∧ x.2.2 ≤ x.1.2
  let f (x : (ℕ × ℕ) × (ℕ × ℕ)) :=
    liftCoeff a x.1.1 x.2.1 * liftCoeff b x.1.2 x.2.2
  let g (x : (ℕ × ℕ) × (ℕ × ℕ)) :=
    (x.1.1.choose x.2.1 : ℝ) * a x.1.1 * ((x.1.2.choose x.2.2 : ℝ) * b x.1.2)
  let forward (x : (ℕ × ℕ) × (ℕ × ℕ)) :=
    ((x.1.1+x.2.1,x.1.2+x.2.2),x.1)
  let backward (x : (ℕ × ℕ) × (ℕ × ℕ)) :=
    (x.2,(x.1.1-x.2.1,x.1.2-x.2.2))
  have hbij : (∑ x ∈ S, f x) = ∑ x ∈ T.filter good, g x := by
    apply sum_bij' (fun x _ => forward x) (fun x _ => backward x)
    · intro x hx
      simp only [S, mem_product, mem_antidiagonal] at hx
      simp only [T, mem_filter, mem_product, mem_antidiagonal, forward, good]
      omega
    · intro x hx
      simp only [T, mem_filter, mem_product, mem_antidiagonal, good] at hx
      simp only [S, mem_product, mem_antidiagonal, backward]
      omega
    · intro x _
      simp [forward, backward]
    · intro x hx
      simp only [mem_filter, good] at hx
      simp [forward, backward, Nat.add_sub_of_le hx.2.1, Nat.add_sub_of_le hx.2.2]
    · intro x _
      rfl
  have hall : (∑ x ∈ T.filter good, g x) = ∑ x ∈ T, g x := by
    apply sum_subset (filter_subset _ _)
    intro x hx hbad
    have h : ¬good x := fun hg => hbad (mem_filter.mpr ⟨hx,hg⟩)
    by_cases hx1 : x.2.1 ≤ x.1.1
    · have hx2 : x.1.2 < x.2.2 := lt_of_not_ge fun hle => h ⟨hx1,hle⟩
      simp [g, Nat.choose_eq_zero_of_lt hx2]
    · simp [g, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx1)]
  calc
    _ = ∑ x ∈ S, f x := (sum_product _ _ _).symm
    _ = ∑ x ∈ T.filter good, g x := hbij
    _ = ∑ x ∈ T, g x := hall
    _ = _ := by
      rw [sum_product, liftCoeff, mul_sum]
      apply sum_congr rfl
      intro rs hrs
      have hz := mem_antidiagonal.mp hrs
      have hchoose : ((m+n).choose m : ℝ) =
          ∑ ij ∈ Finset.antidiagonal m,
            (rs.1.choose ij.1 : ℝ) * (rs.2.choose ij.2 : ℝ) := by
        rw [← hz]
        exact_mod_cast (Nat.add_choose_eq rs.1 rs.2 m)
      rw [hchoose, sum_mul]
      exact sum_congr rfl fun ij _ => by dsimp [g]; ring

private theorem choose_lift_time (m n : ℕ) :
    (m+1) * (m+1+n).choose (m+1) = (m+n+1) * (m+n).choose m := by
  have hsum : m+1+n = m+n+1 := by omega
  rw [hsum, mul_comm (m+1)]
  exact (Nat.succ_mul_choose_eq (m+n) m).symm

private theorem choose_lift_space (m n : ℕ) :
    (n+1) * (m+(n+1)).choose m = (m+n+1) * (m+n).choose m := by
  have h := Nat.choose_mul_succ_eq (m+n) m
  have he : m+n+1-m = n+1 := by omega
  rw [he] at h
  simpa only [Nat.add_assoc, Nat.mul_comm] using h.symm

/-- Differentiation in the time index sends the lift of a primitive to
the lift of the scalar profile. This cancels the normal recurrence's
division by the time index without a loss of radius. -/
theorem lift_primitive_time (m n : ℕ) :
    ((m : ℝ)+1) * liftCoeff (fun k => PowerSeries.coeff ℝ k primitive) (m+1) n =
      liftCoeff weight m n := by
  have h : ((m : ℝ)+1) * ((m+1+n).choose (m+1) : ℝ) =
      ((m+n+1 : ℕ) : ℝ) * ((m+n).choose m : ℝ) := by exact_mod_cast choose_lift_time m n
  have hx : m+1+n = m+n+1 := by omega
  unfold liftCoeff
  rw [← mul_assoc, h]
  simp only [primitive, PowerSeries.coeff_mk, hx, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  have hn : (((m+n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

theorem lift_primitive_space (m n : ℕ) :
    ((n : ℝ)+1) * liftCoeff (fun k => PowerSeries.coeff ℝ k primitive) m (n+1) =
      liftCoeff weight m n := by
  have h : ((n : ℝ)+1) * ((m+(n+1)).choose m : ℝ) =
      ((m+n+1 : ℕ) : ℝ) * ((m+n).choose m : ℝ) := by exact_mod_cast choose_lift_space m n
  unfold liftCoeff
  rw [← mul_assoc, h]
  simp only [primitive, PowerSeries.coeff_mk, ← Nat.add_assoc, Nat.succ_ne_zero,
    if_false, Nat.add_sub_cancel]
  have hn : (((m+n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

/-- Subtract the restriction to time zero from a traveling profile. -/
noncomputable def zeroInitialCoeff (P : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m = 0 then 0 else liftCoeff P m n

theorem zeroInitialCoeff_time (m n : ℕ) :
    ((m : ℝ)+1) * zeroInitialCoeff (fun k => PowerSeries.coeff ℝ k primitive) (m+1) n =
      liftCoeff weight m n := by
  simpa [zeroInitialCoeff] using lift_primitive_time m n

/-- The spatial derivative of the zero-initial correction is bounded
by the lift of the derivative profile with its constant term removed. -/
theorem zeroInitialCoeff_space_le (m n : ℕ) :
    ((n : ℝ)+1) * zeroInitialCoeff (fun k => PowerSeries.coeff ℝ k primitive) m (n+1) ≤
      liftCoeff (fun k => PowerSeries.coeff ℝ k profileTail) m n := by
  by_cases hm : m = 0
  · simpa [zeroInitialCoeff, liftCoeff, hm] using (bounded_tail (m+n)).1
  · have hp : m+n ≠ 0 := by omega
    simpa only [zeroInitialCoeff, hm, if_false, liftCoeff, profileTail, PowerSeries.coeff_mk, hp]
      using (lift_primitive_space m n).le

/-- The derivative of the zero-initial traveling profile dominates the
lifted geometric right-hand side, after choosing the two scales. -/
theorem traveling_coeff_supersolution {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (m q : ℕ) : ∃ R L : ℝ, 0 < R ∧ R ≤ L ∧ 0 < L ∧
    let D := 2*M
    let A := geometricArgument (L/r) ((m : ℝ)*D*R/r) ((q : ℝ)*m*D*R/L/r)
    ∀ i j, M * liftCoeff (fun k => PowerSeries.coeff ℝ k (1-A)⁻¹) i j ≤
      D * (((i : ℝ)+1)*zeroInitialCoeff (fun k => PowerSeries.coeff ℝ k primitive) (i+1) j) := by
  let D := 2*M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨R,L,hR,hRL,hL,hsmall⟩ := exists_scales hr hD m q
  refine ⟨R,L,hR,hRL,hL,?_⟩
  dsimp only
  intro i j
  rw [zeroInitialCoeff_time]
  have harg := traveling_profile_majorizes (L/r) ((m : ℝ)*D*R/r)
    ((q : ℝ)*m*D*R/L/r) (by positivity) (by positivity) (by positivity) hsmall
  unfold liftCoeff
  have h := mul_le_mul_of_nonneg_left ((harg (i+j)).2)
    (show 0 ≤ M * ((i+j).choose i : ℝ) by positivity)
  dsimp [D] at h
  calc
    _ = (M * ((i+j).choose i : ℝ)) * _ := by ring
    _ ≤ (M * ((i+j).choose i : ℝ)) * (2 * weight (i+j)) := h
    _ = _ := by ring

/-- A uniform bound on homogeneous multilinear coefficients yields
an analytic sum on an explicit ball of positive radius. This statement
is joint in the full domain, including all parameter directions. -/
theorem joint_analytic_of_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : FormalMultilinearSeries ℝ E F) {C : ℝ} {r : NNReal} (hr : 0 < r)
    (hP : ∀ n, ‖P n‖ * (r : ℝ)^n ≤ C) (c : E) :
    HasFPowerSeriesOnBall (fun x => P.sum (x-c)) P c (r : ENNReal) := by
  have hle : (r : ENNReal) ≤ P.radius := P.le_radius_of_bound C hP
  have hp : (0 : ENNReal) < (r : ENNReal) := by exact_mod_cast hr
  simpa only [zero_add] using
    ((P.hasFPowerSeriesOnBall (hp.trans_le hle)).mono hp hle).comp_sub c

theorem scalar_profile_has_series {a : Series} {C : ℝ} (ha : Bounded a C) :
    let P := FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff ℝ n a)
    HasFPowerSeriesOnBall P.sum P 0 1 := by
  dsimp only
  have hC : 0 ≤ C := by
    have h := le_trans (ha 0).1 (ha 0).2
    rw [weight_zero] at h
    linarith
  let P := FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff ℝ n a)
  have hP (n : ℕ) : ‖P n‖ * ((1 : NNReal) : ℝ)^n ≤ C := by
    have hw : weight n ≤ 1 := by
      unfold weight
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    simp only [P, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (ha n).1,
      NNReal.coe_one, one_pow, mul_one]
    exact (ha n).2.trans (by nlinarith [mul_le_mul_of_nonneg_left hw hC])
  simpa only [sub_zero, ENNReal.coe_one] using
    joint_analytic_of_bound P (by norm_num : (0 : NNReal) < 1) hP 0


open Filter Set

/-- Two power series that agree on all diagonals represent the same
function germ. No choice of symmetric multilinear representative is needed. -/
theorem eventually_eq_of_diagonal
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P Q : FormalMultilinearSeries ℝ E F} {f g : E → F} {c : E}
    (hf : HasFPowerSeriesAt f P c) (hg : HasFPowerSeriesAt g Q c)
    (he : ∀ n x, P n (fun _ => x) = Q n (fun _ => x)) : f =ᶠ[𝓝 c] g := by
  filter_upwards [hf.eventually_hasSum_sub, hg.eventually_hasSum_sub] with x hx hy
  have hx' : HasSum (fun n : ℕ => Q n (fun _ => x-c)) (f x) := by
    simpa only [he] using hx
  exact hx'.unique hy

noncomputable def scalarSum (a : Series) : ℝ → ℝ :=
  (FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff ℝ n a)).sum

/-- The real sum of the primitive has the prescribed derivative germ. -/
theorem deriv_scalar_primitive :
    deriv (scalarSum primitive) =ᶠ[𝓝 0] scalarSum profile := by
  let P := FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff ℝ n primitive)
  let Q := FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff ℝ n profile)
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hP : HasFPowerSeriesOnBall (scalarSum primitive) P 0 1 :=
    scalar_profile_has_series bounded_primitive
  have hQ : HasFPowerSeriesOnBall (scalarSum profile) Q 0 1 :=
    scalar_profile_has_series bounded_profile
  have hderiv : HasFPowerSeriesAt (deriv (scalarSum primitive))
      (ev.compFormalMultilinearSeries P.derivSeries) 0 := by
    have h := (ev.comp_hasFPowerSeriesOnBall hP.fderiv).hasFPowerSeriesAt
    simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply, fderiv_deriv] using h
  apply eventually_eq_of_diagonal hderiv hQ.hasFPowerSeriesAt
  intro n t
  have hc : (ev.compFormalMultilinearSeries P.derivSeries).coeff n = Q.coeff n := by
    change P.derivSeries.coeff n 1 = Q.coeff n
    rw [FormalMultilinearSeries.derivSeries_coeff_one]
    simp only [P, Q, FormalMultilinearSeries.coeff_ofScalars, profile, primitive,
      PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, nsmul_eq_mul]
    have h : (((n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff, hc]

/-- The tangential phase sums the physical and parameter coordinates
with one common tangential scale. -/
noncomputable def tangentialPhase (ι : Type*) [Fintype ι] (L : ℝ) :
    (ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
  L⁻¹ • ((∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.snd ℝ _ _))

noncomputable def phase (ι : Type*) [Fintype ι] (R L : ℝ) :
    (ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
  R⁻¹ • ContinuousLinearMap.fst ℝ _ _ + tangentialPhase ι L

/-- The two phases are evaluated inside a single analytic neighborhood.
The subtracted term makes the initial profile identically zero. -/
noncomputable def travelingMajorant {ι : Type*} [Fintype ι] (D R L : ℝ)
    (x : ℝ × (ι → ℝ)) : ℝ :=
  (D*R) * (scalarSum primitive (phase ι R L x) -
    scalarSum primitive (tangentialPhase ι L x))

theorem travelingMajorant_initial {ι : Type*} [Fintype ι] (D R L : ℝ) (y : ι → ℝ) :
    travelingMajorant D R L (0,y) = 0 := by
  simp [travelingMajorant, phase]

theorem travelingMajorant_joint_radius (ι : Type*) [Fintype ι] (D R L : ℝ) :
    ∃ ρ > 0, AnalyticOnNhd ℝ (travelingMajorant (ι := ι) D R L) (Metric.ball 0 ρ) := by
  let A := phase ι R L
  let B := tangentialPhase ι L
  let K := 1+‖A‖+‖B‖
  have hK : 0 < K := by dsimp [K]; positivity
  let ρ := 1/K
  refine ⟨ρ,div_pos one_pos hK,?_⟩
  have hs : AnalyticOnNhd ℝ (scalarSum primitive) (EMetric.ball 0 1) :=
    (scalar_profile_has_series bounded_primitive).analyticOnNhd
  intro x hx
  have hn : ‖x‖ < 1/K := by simpa [ρ, Metric.mem_ball, dist_zero_right] using hx
  have hAK : ‖A‖ ≤ K := by dsimp [K]; linarith [norm_nonneg B]
  have hBK : ‖B‖ ≤ K := by dsimp [K]; linarith [norm_nonneg A]
  have hlt : K * ‖x‖ < 1 := by have h := (lt_div_iff₀ hK).mp hn; linarith
  have hA : ‖A x‖ < 1 :=
    ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))).trans_lt hlt
  have hB : ‖B x‖ < 1 :=
    ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_right hBK (norm_nonneg _))).trans_lt hlt
  have ha : A x ∈ EMetric.ball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.emetric_ball]
    simpa only [Metric.mem_ball, dist_zero_right] using hA
  have hb : B x ∈ EMetric.ball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.emetric_ball]
    simpa only [Metric.mem_ball, dist_zero_right] using hB
  exact analyticAt_const.mul (((hs _ ha).comp (A.analyticAt _)).sub
    ((hs _ hb).comp (B.analyticAt _)))

section CoordinateCoefficients

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coordinate monomial, with its factors assigned to ordered slots. -/
noncomputable def wordMap {n : ℕ} (w : Fin n → ι) (a : F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) F :=
  ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (w j))).smulRight a

theorem wordMap_norm_le {n : ℕ} (w : Fin n → ι) (a : F) :
    ‖wordMap w a‖ ≤ ‖a‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg a)
  intro x
  simp only [wordMap, ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply,
    norm_smul, List.prod_ofFn, norm_prod]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => norm_le_pi_norm (x j) (w j))) (norm_nonneg _)

/-- Homogeneous series formed by summing coordinate monomials. -/
noncomputable def wordSeries (a : ∀ n, (Fin n → ι) → F) :
    FormalMultilinearSeries ℝ (ι → ℝ) F :=
  fun n => ∑ w, wordMap w (a n w)

theorem wordSeries_norm_le (a : ∀ n, (Fin n → ι) → F) (n : ℕ) :
    ‖wordSeries a n‖ ≤ ∑ w, ‖a n w‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => wordMap_norm_le w (a n w))

theorem wordSeries_diagonal (a : ∀ n, (Fin n → ι) → F) (n : ℕ) (x : ι → ℝ) :
    wordSeries a n (fun _ => x) = ∑ w, (∏ j, x (w j)) • a n w := by
  classical
  simp [wordSeries, wordMap, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.prod_ofFn]

theorem wordSeries_joint_analytic [CompleteSpace F]
    (a : ∀ n, (Fin n → ι) → F) {C : ℝ} {r : NNReal} (hr : 0 < r)
    (ha : ∀ n, (∑ w, ‖a n w‖) * (r : ℝ)^n ≤ C) (c : ι → ℝ) :
    HasFPowerSeriesOnBall (fun x => (wordSeries a).sum (x-c)) (wordSeries a) c
      (r : ENNReal) :=
  joint_analytic_of_bound (wordSeries a) hr
    (fun n => (mul_le_mul_of_nonneg_right (wordSeries_norm_le a n) (by positivity)).trans (ha n)) c

end CoordinateCoefficients

end KKM.CauchyKowalevskiMajorant
