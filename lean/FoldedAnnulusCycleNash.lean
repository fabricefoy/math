import FoldedAnnulusNash
import Mathlib.Algebra.Group.Fin.Basic

/-! # The folded-annulus Nash game with any number of players at least two -/

namespace KKM.FoldedAnnulus

noncomputable section

/-- The parameter counts the players beyond the first two. -/
abbrev CyclePlayer (m : ℕ) := Fin (m + 2)
abbrev CycleFactor (m : ℕ) := Space (2 ^ (m + 2)) 2
abbrev CycleProfile (m : ℕ) := CyclePlayer m → CycleFactor m

def cyclePredecessor {m : ℕ} (j : CyclePlayer m) : CyclePlayer m := j - 1

private theorem cyclePredecessor_ne_self {m : ℕ} (j : CyclePlayer m) :
    cyclePredecessor j ≠ j := by
  intro h
  have hzero : (1 : CyclePlayer m) = 0 := sub_eq_self.mp h
  have hval := congrArg Fin.val hzero
  simp [Fin.val_one] at hval

private def cyclePhase {m : ℕ} (j : CyclePlayer m) : ℂ :=
  if j = 1 then Complex.I else 1

private theorem norm_cyclePhase {m : ℕ} (j : CyclePlayer m) : ‖cyclePhase j‖ = 1 := by
  unfold cyclePhase
  split_ifs <;> simp [Complex.norm_I]

/-- Player zero uses the half-power target. Only player one rotates the interior target. -/
def cycleTarget {m : ℕ} (j : CyclePlayer m) : CycleFactor m → Disk :=
  if j = 0 then halfPowerTarget (2 ^ (m + 2))
  else interiorNashTarget (cyclePhase j) (norm_cyclePhase j)

private theorem cycleEven {m : ℕ} : 2 ∣ (2 : ℕ) ^ (m + 2) := by
  rw [pow_succ']
  exact dvd_mul_right _ _

theorem continuous_cycleTarget {m : ℕ} (j : CyclePlayer m) : Continuous (cycleTarget j) := by
  unfold cycleTarget
  split_ifs
  · exact continuous_halfPowerTarget cycleEven
  · exact continuous_interiorNashTarget _ _

theorem cycleTarget_two_zero : cycleTarget (0 : CyclePlayer 0) = firstNashTarget := rfl

theorem cycleTarget_two_one : cycleTarget (1 : CyclePlayer 0) = secondNashTarget := rfl

def cyclePayoff {m : ℕ} (x : CycleProfile m) (j : CyclePlayer m) : ℝ :=
  matchingPayoff (cycleTarget j (x (cyclePredecessor j))) (x j)

theorem cyclePayoff_two (x : CycleProfile 0) :
    cyclePayoff x 0 = matchingPayoff (firstNashTarget (x 1)) (x 0) ∧
      cyclePayoff x 1 = matchingPayoff (secondNashTarget (x 0)) (x 1) :=
  ⟨rfl, rfl⟩

theorem continuous_cyclePayoff {m : ℕ} (j : CyclePlayer m) :
    Continuous (fun x : CycleProfile m => cyclePayoff x j) := by
  have haction : Continuous (fun x : CycleProfile m => x j) := continuous_apply j
  have hopp : Continuous (fun x : CycleProfile m => x (cyclePredecessor j)) :=
    continuous_apply _
  unfold cyclePayoff matchingPayoff
  exact (((continuous_toDisk _ 2).comp haction).dist
    ((continuous_cycleTarget j).comp hopp)).pow 2 |>.neg

private theorem cyclePayoff_update {m : ℕ} (x : CycleProfile m) (j : CyclePlayer m)
    (y : CycleFactor m) :
    cyclePayoff (Function.update x j y) j =
      matchingPayoff (cycleTarget j (x (cyclePredecessor j))) y := by
  simp [cyclePayoff, Function.update_of_ne (cyclePredecessor_ne_self j)]

/-- With opponents fixed, an own-action upper contour contains its Euclidean inverse hull. -/
theorem cyclePayoff_quasiconcave {m : ℕ} (x : CycleProfile m) (j : CyclePlayer m)
    (r : ℝ) {A : Set (CycleFactor m)} (hA : A.Nonempty)
    (h : ∀ y ∈ A, r ≤ cyclePayoff (Function.update x j y) j) :
    ∀ y ∈ matchingHull A, r ≤ cyclePayoff (Function.update x j y) j := by
  simp only [cyclePayoff_update] at h ⊢
  exact matchingPayoff_quasiconcave _ _ hA h

/-- Nash optimality for the active players, with outsiders held at their profile actions. -/
def IsCycleNashOn {m : ℕ} (active : Set (CyclePlayer m)) (x : CycleProfile m) : Prop :=
  ∀ j ∈ active, ∀ y : CycleFactor m,
    cyclePayoff (Function.update x j y) j ≤ cyclePayoff x j

theorem cycleNashOn_iff {m : ℕ} (active : Set (CyclePlayer m)) (x : CycleProfile m) :
    IsCycleNashOn active x ↔
      ∀ j ∈ active, toDisk (x j) = cycleTarget j (x (cyclePredecessor j)) := by
  unfold IsCycleNashOn
  simp only [cyclePayoff_update]
  constructor
  · intro h j hj
    exact (matchingPayoff_bestResponse_iff _ _).mp (h j hj)
  · intro h j hj
    exact (matchingPayoff_bestResponse_iff _ _).mpr (h j hj)

/-- Starting at a fixed outsider and proceeding around the cycle gives an equilibrium
for every proper set of active players and every prescribed outside profile. -/
theorem cycle_proper_restriction_has_nash {m : ℕ} (active : Set (CyclePlayer m))
    (hproper : active ≠ Set.univ) (outside : CycleProfile m) :
    ∃ x : CycleProfile m, (∀ j ∉ active, x j = outside j) ∧ IsCycleNashOn active x := by
  classical
  have hex : ∃ j, j ∉ active := by
    by_contra! hall
    exact hproper (Set.eq_univ_of_forall hall)
  obtain ⟨anchor, hanchor⟩ := hex
  have hsurj := toDisk_surjective (2 ^ (m + 2)) 2 (by decide)
  let lift (q : Disk) : CycleFactor m := (hsurj q).choose
  have hlift (q : Disk) : toDisk (lift q) = q := (hsurj q).choose_spec
  let walk : ℕ → CycleFactor m := Nat.rec (outside anchor) fun k previous =>
    let j := anchor + ((k + 1 : ℕ) : CyclePlayer m)
    if j ∈ active then lift (cycleTarget j previous) else outside j
  let x : CycleProfile m := fun j => walk (j - anchor).val
  have visit (k : ℕ) (hk : k < m + 2) : x (anchor + (k : CyclePlayer m)) = walk k := by
    have hrot : anchor + (k : CyclePlayer m) - anchor = (k : CyclePlayer m) := by abel
    change walk (anchor + (k : CyclePlayer m) - anchor).val = walk k
    rw [hrot, Fin.val_cast_of_lt hk]
  have locate (j : CyclePlayer m) : anchor + ((j - anchor).val : CyclePlayer m) = j := by
    rw [Fin.cast_val_eq_self]
    abel
  refine ⟨x, ?_, (cycleNashOn_iff _ _).mpr ?_⟩
  · intro j hj
    change walk (j - anchor).val = outside j
    cases hk : (j - anchor).val with
    | zero =>
      have h := locate j
      rw [hk] at h
      simpa [walk] using congrArg outside (show anchor = j by simpa using h)
    | succ k =>
      have hj' : anchor + ((k + 1 : ℕ) : CyclePlayer m) = j := by
        simpa only [hk] using locate j
      change (if anchor + ((k + 1 : ℕ) : CyclePlayer m) ∈ active then _
        else outside (anchor + ((k + 1 : ℕ) : CyclePlayer m))) = outside j
      rw [hj', if_neg hj]
  · intro j hj
    have hk : (j - anchor).val < m + 2 := (j - anchor).isLt
    cases he : (j - anchor).val with
    | zero =>
      have h := locate j
      rw [he] at h
      have hj' : anchor = j := by simpa using h
      exact (hanchor (hj' ▸ hj)).elim
    | succ k =>
      have hj' : anchor + ((k + 1 : ℕ) : CyclePlayer m) = j := by
        simpa only [he] using locate j
      have hprev : cyclePredecessor j = anchor + (k : CyclePlayer m) := by
        rw [← hj', cyclePredecessor, Nat.cast_succ]
        abel
      have hprevious : x (cyclePredecessor j) = walk k := by
        rw [hprev]
        apply visit
        omega
      have hcurrent : x j = lift (cycleTarget j (walk k)) := by
        change walk (j - anchor).val = _
        rw [he]
        change (if anchor + ((k + 1 : ℕ) : CyclePlayer m) ∈ active then _
          else outside (anchor + ((k + 1 : ℕ) : CyclePlayer m))) = _
        rw [hj', if_pos hj]
      rw [hcurrent, hprevious, hlift]

/-- Following the positive radial values around the cycle gives contradictory phases. -/
theorem cycle_no_simultaneous_targets {m : ℕ} (x : CycleProfile m) :
    ¬ ∀ j, toDisk (x j) = cycleTarget j (x (cyclePredecessor j)) := by
  intro h
  let representative (j : CyclePlayer m) : Annulus :=
    (project_surjective (2 ^ (m + 2)) 2 (x j)).choose
  have hrep (j : CyclePlayer m) :
      project (2 ^ (m + 2)) 2 (representative j) = x j :=
    (project_surjective (2 ^ (m + 2)) 2 (x j)).choose_spec
  let z (k : ℕ) : Circle := (representative (k : CyclePlayer m)).1
  let t (k : ℕ) : ℝ := (representative (k : CyclePlayer m)).2
  have ht (k : ℕ) : 0 ≤ t k ∧ t k ≤ 1 := (representative (k : CyclePlayer m)).2.property
  have hlast : cyclePredecessor (0 : CyclePlayer m) = ((m + 1 : ℕ) : CyclePlayer m) := by
    apply Fin.ext
    rw [cyclePredecessor, Fin.coe_sub_one, if_pos rfl, Fin.val_cast_of_lt (by omega)]
  have hfirst : t 0 • (z 0 : ℂ) ^ 2 =
      (1 / 2 : ℝ) • (z (m + 1) : ℂ) ^ (2 ^ (m + 2)) := by
    have e := h 0
    rw [hlast, ← hrep 0, ← hrep ((m + 1 : ℕ) : CyclePlayer m)] at e
    have e' := congrArg Subtype.val e
    rw [cycleTarget, if_pos (show (0 : CyclePlayer m) = 0 from rfl),
      halfPowerTarget_project (cycleEven (m := m))] at e'
    exact e'
  have hhalf : t 0 = 1 / 2 := by
    have e := congrArg norm hfirst
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht 0).1, norm_pow, Circle.norm_coe,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using e
  have hstep (k : ℕ) (hk : k + 1 < m + 2) :
      t (k + 1) • (z (k + 1) : ℂ) ^ 2 =
        cyclePhase ((k + 1 : ℕ) : CyclePlayer m) * ((t k * (1 - t k)) • (z k : ℂ)) := by
    let j : CyclePlayer m := (k + 1 : ℕ)
    have hj : j ≠ 0 := by
      intro hzero
      have e := congrArg Fin.val hzero
      change (((k + 1 : ℕ) : CyclePlayer m)).val = 0 at e
      rw [Fin.val_cast_of_lt hk] at e
      omega
    have hprev : cyclePredecessor j = (k : CyclePlayer m) := by
      simp [j, cyclePredecessor, Nat.cast_succ]
    have e := h j
    rw [hprev, ← hrep j, ← hrep (k : CyclePlayer m)] at e
    have e' := congrArg Subtype.val e
    simp only [cycleTarget, if_neg hj] at e'
    exact e'
  have hradius (k : ℕ) (hk : k + 1 < m + 2) :
      t (k + 1) = t k * (1 - t k) := by
    have hnonneg := mul_nonneg (ht k).1 (sub_nonneg.mpr (ht k).2)
    have e := congrArg norm (hstep k hk)
    simpa only [norm_smul, norm_mul, norm_pow, Circle.norm_coe, Real.norm_eq_abs,
      abs_of_nonneg (ht (k + 1)).1, abs_of_nonneg (ht k).1,
      abs_of_nonneg (sub_nonneg.mpr (ht k).2), abs_of_nonneg hnonneg,
      norm_cyclePhase, one_pow, one_mul, mul_one] using e
  have hinterior (k : ℕ) (hk : k < m + 2) : 0 < t k ∧ t k < 1 := by
    induction k with
    | zero => rw [hhalf]; norm_num
    | succ k ih =>
      obtain ⟨hp, hu⟩ := ih (by omega)
      rw [hradius k hk]
      exact ⟨mul_pos hp (sub_pos.mpr hu), by nlinarith [sq_nonneg (t k - 1 / 2)]⟩
  have hphase (k : ℕ) (hk : k + 1 < m + 2) :
      (z (k + 1) : ℂ) ^ 2 = cyclePhase ((k + 1 : ℕ) : CyclePlayer m) * (z k : ℂ) := by
    have e := hstep k hk
    rw [hradius k hk, mul_smul_comm] at e
    apply (smul_right_injective ℂ ?_) e
    obtain ⟨hp, hu⟩ := hinterior k (by omega)
    exact (mul_pos hp (sub_pos.mpr hu)).ne'
  have hphaseOne : (z 1 : ℂ) ^ 2 = Complex.I * (z 0 : ℂ) := by
    simpa [cyclePhase] using hphase 0 (by omega)
  have hphaseRest (k : ℕ) (hk : k + 1 < m + 2) (hkpos : 0 < k) :
      (z (k + 1) : ℂ) ^ 2 = (z k : ℂ) := by
    have hne : (((k + 1 : ℕ) : CyclePlayer m)) ≠ 1 := by
      intro e
      have e' := congrArg Fin.val e
      rw [Fin.val_cast_of_lt hk, Fin.val_one] at e'
      omega
    have e := hphase k hk
    rw [cyclePhase, if_neg hne, one_mul] at e
    exact e
  have hpower (k : ℕ) (hk : k + 1 < m + 2) :
      (z (k + 1) : ℂ) ^ (2 ^ (k + 2)) = -((z 0 : ℂ) ^ 2) := by
    induction k with
    | zero =>
      change (z 1 : ℂ) ^ 4 = -((z 0 : ℂ) ^ 2)
      calc
        _ = ((z 1 : ℂ) ^ 2) ^ 2 := by ring
        _ = _ := by rw [hphaseOne, mul_pow, Complex.I_sq, neg_one_mul]
    | succ k ih =>
      have hexponent : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      rw [hexponent, pow_mul, hphaseRest (k + 1) hk (by omega), ih (by omega)]
  rw [hhalf] at hfirst
  have hclosing := (smul_right_injective ℂ (show (1 / 2 : ℝ) ≠ 0 by norm_num)) hfirst
  have hneg : (z 0 : ℂ) ^ 2 = -((z 0 : ℂ) ^ 2) := hclosing.trans (hpower m (by omega))
  have hzero : (2 : ℂ) * (z 0 : ℂ) ^ 2 = 0 := by
    rw [two_mul]
    exact (congrArg (· + (z 0 : ℂ) ^ 2) hneg).trans (neg_add_cancel _)
  exact (pow_ne_zero 2 (z 0).coe_ne_zero)
    ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

theorem cycle_no_pure_nash (m : ℕ) : ¬ ∃ x : CycleProfile m, IsCycleNashOn Set.univ x := by
  rintro ⟨x, hx⟩
  exact cycle_no_simultaneous_targets x (fun j => (cycleNashOn_iff _ _).mp hx j (Set.mem_univ j))

#print axioms continuous_cyclePayoff
#print axioms cyclePayoff_quasiconcave
#print axioms cycle_no_pure_nash

#print axioms cycle_proper_restriction_has_nash

end

end KKM.FoldedAnnulus
