import InterpolationMeshClasses

open scoped BigOperators

namespace InterpolationOverlapObstruction

def stepBy (d x : ℤ) (right : Bool) : ℤ :=
  if right then x + d else x - d

def walk (d : ℤ) : List Bool → ℤ → ℤ
  | [], x => x
  | b :: bs, x => walk d bs (stepBy d x b)

theorem unit_launch (n i : ℕ) (hi : i ≤ n) (x : ℤ) :
    ∃ w : List Bool, w.length = n ∧ walk 1 w x = x - (n : ℤ) + 2 * (i : ℤ) := by
  induction n generalizing i x with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact ⟨[], rfl, by simp [walk]⟩
  | succ n ih =>
    by_cases h : i ≤ n
    · obtain ⟨w, hw, hwalk⟩ := ih i h (x - 1)
      refine ⟨false :: w, by simp [hw], ?_⟩
      simp only [walk, stepBy, Bool.false_eq_true, if_false, hwalk]
      omega
    · have he : i = n + 1 := by omega
      obtain ⟨w, hw, hwalk⟩ := ih n le_rfl (x + 1)
      refine ⟨true :: w, by simp [hw], ?_⟩
      simp only [walk, stepBy, if_true, hwalk]
      omega

theorem quiet_walk_parity (w : List Bool) (x : ℤ) :
    walk 2 w x % 2 = x % 2 := by
  induction w generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [walk, ih]
    cases b <;> simp only [stepBy, Bool.false_eq_true, if_false, if_true] <;> omega

theorem no_quiet_meeting {x y : ℤ} (h : x % 2 ≠ y % 2) (w v : List Bool) :
    walk 2 w x ≠ walk 2 v y := by
  intro he
  apply h
  rw [← quiet_walk_parity w x, ← quiet_walk_parity v y, he]

def testColumn (H a : ℕ) (x : ℤ) : ℤ :=
  x - (a : ℤ) * (1 + 2 * (H : ℤ))

def probe (P : ℤ) (H a : ℕ) (k : ℤ) : ℤ :=
  k + if (k + (a : ℤ) * (1 + 2 * (H : ℤ))) % P = (a : ℤ) then 2 else 1

theorem continuation_column (H a : ℕ) (x : ℤ) :
    walk 2 (List.replicate H false) (testColumn H a x - 1) = testColumn H (a + 1) x := by
  have h (n : ℕ) (k : ℤ) : walk 2 (List.replicate n false) k = k - 2 * (n : ℤ) := by
    induction n generalizing k with
    | zero => simp [walk]
    | succ n ih =>
      simp only [List.replicate_succ, walk, stepBy, Bool.false_eq_true, if_false, ih]
      omega
  rw [h]
  dsimp [testColumn]
  push_cast
  ring

theorem matching_after_continuations {S : Type*} (P H : ℕ) (L : ℕ → ℤ → S)
    (F : ℕ → S → S) {u v : ℤ}
    (hu : ∀ a < P, L (a + 1) (testColumn H (a + 1) u) =
      F a (L a (testColumn H a u)))
    (hv : ∀ a < P, L (a + 1) (testColumn H (a + 1) v) =
      F a (L a (testColumn H a v)))
    (he : L 0 u = L 0 v) (a : ℕ) (ha : a ≤ P) :
    L a (testColumn H a u) = L a (testColumn H a v) := by
  induction a with
  | zero => simpa [testColumn] using he
  | succ a ih =>
    rw [hu a (by omega), hv a (by omega), ih (by omega)]

theorem different_test_residues {P u v : ℤ} (huv : u ≠ v) (hl : -P < v - u)
    (hr : v - u < P) : u % P ≠ v % P := by
  intro he
  have hd : P ∣ v - u := (Int.modEq_iff_dvd).mp he
  have habs : (v - u).natAbs < P.natAbs := by omega
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd habs
  omega

/-- A clean gadget forces a close, equal-label pair whose quiet cones are
disjoint. Continuation and probe maps may depend on the cut. -/
theorem clean_gadget_obstruction {S : Type*} [Fintype S] (r H : ℕ) (x : ℤ)
    (hr : Fintype.card S < r) (L Q : ℕ → ℤ → S)
    (F G : ℕ → S → S)
    (hc : ∀ a < 2 * r, ∀ i : Fin (Fintype.card S + 1),
      let u := x + 2 * (i.val : ℤ)
      L (a + 1) (testColumn H (a + 1) u) = F a (L a (testColumn H a u)))
    (hp : ∀ a < 2 * r, ∀ i : Fin (Fintype.card S + 1),
      let u := x + 2 * (i.val : ℤ)
      Q a (probe (2 * (r : ℤ)) H a (testColumn H a u)) =
        G a (L a (testColumn H a u))) :
    ∃ a < 2 * r, ∃ y z : ℤ, Q a y = Q a z ∧
      |y - z| ≤ 2 * (Fintype.card S : ℤ) + 1 ∧
      ∀ w v, walk 2 w y ≠ walk 2 v z := by
  obtain ⟨i,j,hij,he⟩ := KKM.InterpolationSparseSlope.pair_of_matching_sheets
    (Nat.lt_succ_self (Fintype.card S))
    (fun i : Fin (Fintype.card S + 1) => L 0 (x + 2 * (i.val : ℤ)))
  let u := x + 2 * (i.val : ℤ)
  let v := x + 2 * (j.val : ℤ)
  let P := 2 * (r : ℤ)
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have huv : u ≠ v := by dsimp [u,v]; omega
  have hspan : -(2 * (Fintype.card S : ℤ)) ≤ u - v ∧
      u - v ≤ 2 * (Fintype.card S : ℤ) := by dsimp [u,v]; omega
  have hmod := different_test_residues huv (show -P < v - u by dsimp [P]; omega)
    (show v - u < P by dsimp [P]; omega)
  have hP : 0 < P := by dsimp [P]; omega
  have hpos := Int.emod_nonneg u (ne_of_gt hP)
  have hlt := Int.emod_lt_of_pos u hP
  let a := (u % P).toNat
  have ha' : (a : ℤ) = u % P := Int.toNat_of_nonneg hpos
  have ha : a < 2 * r := by
    have hh : (a : ℤ) < 2 * (r : ℤ) := by rw [ha']; exact hlt
    omega
  let y := probe P H a (testColumn H a u)
  let z := probe P H a (testColumn H a v)
  have hy : y = testColumn H a u + 2 := by simp [y, probe, testColumn, ha']
  have hz : z = testColumn H a v + 1 := by
    simp [z, probe, testColumn, ha', Ne.symm hmod]
  have hd : y - z = u - v + 1 := by rw [hy,hz]; simp [testColumn]; ring
  have hparity : y % 2 ≠ z % 2 := by dsimp [u,v] at hd; omega
  refine ⟨a,ha,y,z,?_,?_,fun w t => no_quiet_meeting hparity w t⟩
  · change Q a (probe (2 * (r : ℤ)) H a (testColumn H a u)) =
      Q a (probe (2 * (r : ℤ)) H a (testColumn H a v))
    have hpᵢ := hp a ha i
    have hpⱼ := hp a ha j
    change Q a (probe (2 * (r : ℤ)) H a (testColumn H a u)) =
      G a (L a (testColumn H a u)) at hpᵢ
    change Q a (probe (2 * (r : ℤ)) H a (testColumn H a v)) =
      G a (L a (testColumn H a v)) at hpⱼ
    rw [hpᵢ, hpⱼ, matching_after_continuations (2*r) H L F
      (fun b hb => hc b hb i) (fun b hb => hc b hb j) he a ha.le]
  · rw [abs_le, hd]
    omega

theorem two_point_square (x l r p : ℝ) (h : p * (l + r) = l) :
    (1 - p) * (x - l)^2 + p * (x + r)^2 = x^2 + l * r := by
  linear_combination (2*x + r - l) * h

noncomputable def wordWeight {V : Type*} (next : ℕ → V → Bool → V)
    (prob : ℕ → V → Bool → ℝ) : List Bool → ℕ → V → ℝ
  | [], _, _ => 1
  | b :: bs, j, v => prob j v b * wordWeight next prob bs (j + 1) (next j v b)

theorem word_weight_floor {V : Type*} (next : ℕ → V → Bool → V)
    (prob : ℕ → V → Bool → ℝ) (w : List Bool) (j : ℕ) (v : V) (β : ℝ)
    (hβ : 0 ≤ β) (hp : ∀ j v b, β ≤ prob j v b) :
    β ^ w.length ≤ wordWeight next prob w j v := by
  induction w generalizing j v with
  | nil => simp [wordWeight]
  | cons b bs ih =>
    simp only [wordWeight, List.length_cons, pow_succ']
    exact mul_le_mul (hp j v b) (ih _ _) (pow_nonneg hβ _) (hβ.trans (hp j v b))

theorem outside_mass_square {I : Type*} (s : Finset I) (w x : I → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i ∈ s, 0 ≤ w i) :
    a^2 * (∑ i ∈ s.filter (fun i => a ≤ |x i|), w i) ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : a ≤ |x i|
  · rw [if_pos h, mul_comm (a^2)]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ ha h 2) (hw i hi)
  · rw [if_neg h]
    exact mul_nonneg (hw i hi) (sq_nonneg _)

/-- Charge disjoint blocks by the incoming mass forced to see a mark. -/
theorem disjoint_block_budget {I : Type*} (s : Finset I) (mass exception : I → ℝ)
    (α L : ℝ) (h : ∀ i ∈ s, α * mass i ≤ exception i)
    (hm : ∀ i ∈ s, L ≤ mass i) (hα : 0 ≤ α) :
    (s.card : ℝ) * (α * L) ≤ ∑ i ∈ s, exception i := by
  calc
    _ = ∑ _i ∈ s, α * L := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (hm i hi) hα).trans (h i hi)

end InterpolationOverlapObstruction
