import InterpolationAperiodicCoupling

open scoped BigOperators

namespace InterpolationMeshClasses

/-- Always take the successor that moves toward the comparison interval. -/
def steer (l r : ℕ → ℤ → ℤ) (j : ℕ) : ℕ → ℤ → ℤ
  | 0, x => x
  | n + 1, x =>
    let y := if x < 0 then x + r j x else x - l j x
    steer l r (j + 1) n y

theorem steer_compresses (l r : ℕ → ℤ → ℤ) {D : ℤ}
    (hl : ∀ j x, 1 ≤ l j x ∧ l j x ≤ D)
    (hr : ∀ j x, 1 ≤ r j x ∧ r j x ≤ D) :
    ∀ (n j : ℕ) (x : ℤ), -D - (n : ℤ) ≤ x → x ≤ D - 1 + (n : ℤ) →
      -D ≤ steer l r j n x ∧ steer l r j n x ≤ D - 1 := by
  intro n
  induction n with
  | zero => intro j x h₁ h₂; simpa [steer] using And.intro h₁ h₂
  | succ n ih =>
    intro j x h₁ h₂
    have hL := hl j x
    have hR := hr j x
    by_cases hx : x < 0
    · simpa [steer, hx] using ih (j + 1) (x + r j x) (by omega) (by omega)
    · simpa [steer, hx] using ih (j + 1) (x - l j x) (by omega) (by omega)

theorem disjoint_cone_packing {I : Type*} [Fintype I] (l r : ℕ → ℤ → ℤ)
    (D n j : ℕ) (x : I → ℤ)
    (hl : ∀ j k, 1 ≤ l j k ∧ l j k ≤ (D : ℤ))
    (hr : ∀ j k, 1 ≤ r j k ∧ r j k ≤ (D : ℤ))
    (hx : ∀ i, -(D : ℤ) - (n : ℤ) ≤ x i ∧ x i ≤ (D : ℤ) - 1 + (n : ℤ))
    (hdisjoint : Function.Injective (fun i => steer l r j n (x i))) :
    Fintype.card I ≤ 2 * D := by
  have hband i := steer_compresses l r hl hr n j (x i) (hx i).1 (hx i).2
  let f : I → Fin (2 * D) := fun i =>
    ⟨(steer l r j n (x i) + (D : ℤ)).toNat, by
      have h := hband i
      omega⟩
  have hf : Function.Injective f := by
    intro i i' he
    have h := congrArg Fin.val he
    change (steer l r j n (x i) + (D : ℤ)).toNat =
      (steer l r j n (x i') + (D : ℤ)).toNat at h
    have H₁ := (hband i).1
    have H₂ := (hband i').1
    apply hdisjoint
    change steer l r j n (x i) = steer l r j n (x i')
    omega
  simpa using Fintype.card_le_of_injective f hf

/-- The sharp example preserves k - jD modulo 2D on both branches. -/
theorem constant_radius_classes (D j k : ℤ) :
    (k - D - (j + 1) * D) % (2 * D) = (k - j * D) % (2 * D) ∧
    (k + D - (j + 1) * D) % (2 * D) = (k - j * D) % (2 * D) := by
  constructor
  · rw [show k - D - (j + 1) * D = (k - j * D) - 2 * D by ring]
    exact Int.sub_emod_right _ _
  · rw [show k + D - (j + 1) * D = k - j * D by ring]

/-- Block times use the coordinate k - j = 2u + c. The special
column with c = false and u = 0 enters the other class. -/
def blockEdge (a b : Bool × ℤ) : Prop :=
  if a.1 = false ∧ a.2 = 0 then
    b.1 = true ∧ -3 ≤ b.2 ∧ b.2 ≤ 0
  else b.1 = a.1 ∧ a.2 - 2 ≤ b.2 ∧ b.2 ≤ a.2 + 1

def movingIndex (a : Bool × ℤ) : ℤ := 2 * a.2 + if a.1 then 1 else 0

def firstJump (a : Bool × ℤ) (right : Bool) : ℤ :=
  if a.1 = false ∧ a.2 = 0 then (if right then 2 else -2)
  else (if right then 3 else -1)

theorem blockEdge_iff_branches (a b : Bool × ℤ) :
    blockEdge a b ↔ ∃ x y : Bool, movingIndex b =
      movingIndex a + firstJump a x + (if y then 1 else -1) - 2 := by
  rcases a with ⟨c,u⟩
  rcases b with ⟨d,v⟩
  cases c <;> cases d <;> by_cases hu : u = 0 <;>
    simp [blockEdge, movingIndex, firstJump, Bool.exists_bool, hu] <;> omega

def toward (u : ℤ) : ℤ := if u < 0 then u + 1 else if 0 < u then u - 1 else u

def guide (a : Bool × ℤ) : Bool × ℤ :=
  if a.1 = false ∧ a.2 = 0 then (true, 0) else (a.1, toward a.2)

theorem guide_block_edge (a : Bool × ℤ) : blockEdge a (guide a) := by
  by_cases h : a.1 = false ∧ a.2 = 0
  · simp [blockEdge, guide, h]
  · simp only [blockEdge, guide, h, if_false, true_and, toward]
    by_cases hn : a.2 < 0
    · simp only [if_pos hn]
      exact ⟨by omega, le_rfl⟩
    · by_cases hp : 0 < a.2
      · simp only [if_neg hn, if_pos hp]
        exact ⟨by omega, by omega⟩
      · simp only [if_neg hn, if_neg hp]
        exact ⟨by omega, by omega⟩

def rank (a : Bool × ℤ) : ℕ := a.2.natAbs + if a.1 then 0 else 1

theorem guide_rank (a : Bool × ℤ) : rank (guide a) = rank a - 1 := by
  rcases a with ⟨c,u⟩
  cases c <;> by_cases hu : u = 0
  all_goals
    try simp [guide, rank, toward, hu]
  all_goals
    by_cases hn : u < 0
    · simp only [guide, rank, toward, Bool.false_eq_true, Bool.true_eq_false,
        hu, hn, and_false, if_false, if_true]
      omega
    · have hp : 0 < u := by omega
      simp only [guide, rank, toward, Bool.false_eq_true, Bool.true_eq_false,
        hu, hn, hp, and_false, if_false, if_true]
      omega

theorem rank_zero_iff (a : Bool × ℤ) : rank a = 0 ↔ a = (true, 0) := by
  rcases a with ⟨c, u⟩
  cases c <;> simp [rank]

/-- Both cones contain the same vertex at any sufficiently late block. -/
theorem guide_reaches_common (n : ℕ) (a : Bool × ℤ) (h : rank a ≤ n) :
    (guide^[n]) a = (true, 0) := by
  induction n generalizing a with
  | zero =>
    simpa using (rank_zero_iff a).mp (by omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [guide_rank]
    omega

theorem forward_invariant_label_constant (label : ℕ → Bool × ℤ → ℕ)
    (h : ∀ j a b, blockEdge a b → label j a = label (j + 1) b)
    (j : ℕ) (a b : Bool × ℤ) : label j a = label j b := by
  have hiter (n j : ℕ) (x : Bool × ℤ) :
      label j x = label (j + n) ((guide^[n]) x) := by
    induction n generalizing x j with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, show j + (n + 1) = j + 1 + n by omega]
      exact (h j x (guide x) (guide_block_edge x)).trans (ih (j + 1) (guide x))
  let n := max (rank a) (rank b)
  have ha := hiter n j a
  have hb := hiter n j b
  rw [guide_reaches_common n a (le_max_left _ _)] at ha
  rw [guide_reaches_common n b (le_max_right _ _)] at hb
  exact ha.trans hb.symm

def ordinaryBlock (f : ℤ → ℚ) (u : ℤ) : ℚ :=
  3 / 8 * f (u - 2) + 3 / 8 * f (u - 1) + 1 / 8 * f u + 1 / 8 * f (u + 1)

/-- A physical hop of one class spacing corresponds to a moving-coordinate
increment of zero, minus one, or minus two in the ordinary block. -/
theorem ordinary_class_overlap (u d : ℤ) (hl : -1 ≤ d) (hr : d ≤ 1) :
    (1 / 8 : ℚ) ≤ ordinaryBlock (fun w => if w = u + d - 1 then 1 else 0) u := by
  interval_cases d <;> norm_num [ordinaryBlock] <;>
    split_ifs <;> first | omega | decide +kernel

/-- Sum the mass spent on irreversible changes of class. -/
theorem one_way_class_budget (n : ℕ) (mass : ℕ → ℝ)
    (h : ∀ j, 0 ≤ mass j ∧ mass j ≤ 1) :
    (∑ j ∈ Finset.range n, (mass (j + 1) - mass j)) ≤ 1 := by
  rw [Finset.sum_range_sub (fun j => mass j)]
  linarith only [(h n).2, (h 0).1]

theorem bridge_exponential_step (v : ℝ) (hv : 0 ≤ v) :
    (3 / 8 : ℝ) * (v / 4) + 3 / 8 * (v / 2) + 1 / 8 * v + 1 / 8 * (2 * v) =
      21 / 32 * v ∧ (21 / 32 : ℝ) * v ≤ v := by
  constructor <;> nlinarith

end InterpolationMeshClasses
