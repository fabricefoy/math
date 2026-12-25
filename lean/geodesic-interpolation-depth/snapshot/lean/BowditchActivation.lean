import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Counting exceptional levels in the Bowditch argument

The activation index of a representative is its first active level. The count uses
separation at the earlier level, and assumes the half-unit closeness obtained by
radial comparison. The metric comparison and hull volume estimates are separate
from the finite counting argument.
-/

namespace KKM.BowditchActivation

variable {ι X : Type*} [Fintype ι]

/-- An injection records a representative and an offset in a window of fixed width. -/
private theorem card_le_of_offsets (E : Finset (ι × ℕ)) (width : ℕ)
    (encode : ι × ℕ → ι × ℕ) (hoffset : ∀ p ∈ E, (encode p).2 < width)
    (hinj : Set.InjOn encode (E : Set (ι × ℕ))) :
    E.card ≤ width * Fintype.card ι := by
  calc
    E.card ≤ (Finset.univ ×ˢ Finset.range width : Finset (ι × ℕ)).card :=
      Finset.card_le_card_of_injOn encode
        (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
          (hoffset p hp)⟩) hinj
    _ = width * Fintype.card ι := by
      rw [Finset.card_product, Finset.card_univ, Finset.card_range, Nat.mul_comm]

/-- New representatives are charged to themselves. For an old exceptional
representative, the nearby later representative is new, and two old representatives
cannot use the same charge at one level. -/
theorem interior_exceptions_card_le [PseudoMetricSpace X] (m : ℕ)
    (activation : ι → ℕ) (point : ℕ → ι → X) (E : Finset (ι × ℕ))
    (hlevel : ∀ p ∈ E, m ≤ p.2 ∧ activation p.1 ≤ p.2)
    (hsep : ∀ p ∈ E, ∀ j, activation p.1 ≤ p.2 - m →
      activation j ≤ p.2 - m → p.1 ≠ j →
      1 ≤ dist (point (p.2 - m) p.1) (point (p.2 - m) j))
    (hnear : ∀ p ∈ E, activation p.1 ≤ p.2 - m →
      ∃ j, j ≠ p.1 ∧ activation j ≤ p.2 + m ∧
        dist (point (p.2 - m) p.1) (point (p.2 - m) j) < 1 / 2) :
    E.card ≤ 3 * m * Fintype.card ι := by
  classical
  let old := E.filter fun p => activation p.1 ≤ p.2 - m
  let new := E.filter fun p => ¬ activation p.1 ≤ p.2 - m
  have hold {p : ι × ℕ} (hp : p ∈ old) := Finset.mem_filter.mp hp
  have hnew {p : ι × ℕ} (hp : p ∈ new) := Finset.mem_filter.mp hp
  have hnewCard : new.card ≤ m * Fintype.card ι := by
    apply card_le_of_offsets new m (fun p => (p.1, p.2 - activation p.1))
    · intro p hp
      have ha := hnew hp
      have hk := hlevel p ha.1
      change p.2 - activation p.1 < m
      omega
    · rintro ⟨i, k⟩ hp ⟨j, l⟩ hq heq
      simp only [Prod.mk.injEq] at heq ⊢
      obtain ⟨rfl, hoffset⟩ := heq
      have hk := (hlevel (i, k) (hnew hp).1).2
      have hl := (hlevel (i, l) (hnew hq).1).2
      change activation i ≤ k at hk
      change activation i ≤ l at hl
      exact ⟨rfl, by omega⟩
  let charge (p : ι × ℕ) : ι :=
    if hp : p ∈ old then Classical.choose (hnear p (hold hp).1 (hold hp).2) else p.1
  have hcharge {p : ι × ℕ} (hp : p ∈ old) :
      p.2 - m < activation (charge p) ∧ activation (charge p) ≤ p.2 + m ∧
        dist (point (p.2 - m) p.1) (point (p.2 - m) (charge p)) < 1 / 2 := by
    have hj : charge p ≠ p.1 ∧ activation (charge p) ≤ p.2 + m ∧
        dist (point (p.2 - m) p.1) (point (p.2 - m) (charge p)) < 1 / 2 := by
      simpa only [charge, dif_pos hp] using
        Classical.choose_spec (hnear p (hold hp).1 (hold hp).2)
    refine ⟨lt_of_not_ge (fun hjOld => ?_), hj.2⟩
    have h := hsep p (hold hp).1 (charge p) (hold hp).2 hjOld (Ne.symm hj.1)
    linarith [hj.2.2]
  have holdCard : old.card ≤ 2 * m * Fintype.card ι := by
    apply card_le_of_offsets old (2 * m)
      (fun p => (charge p, p.2 + m - activation (charge p)))
    · intro p hp
      have hk := (hlevel p (hold hp).1).1
      have hj := hcharge hp
      change p.2 + m - activation (charge p) < 2 * m
      omega
    · rintro ⟨i, k⟩ hp ⟨j, l⟩ hq heq
      simp only [Prod.mk.injEq] at heq
      have hpCharge := hcharge hp
      have hqCharge := hcharge hq
      have hkl : k = l := by
        have hpUpper := hpCharge.2.1
        have hqUpper := hqCharge.2.1
        rw [← heq.1] at hqUpper
        have hOffsets := heq.2
        rw [← heq.1] at hOffsets
        change activation (charge (i, k)) ≤ k + m at hpUpper
        change activation (charge (i, k)) ≤ l + m at hqUpper
        omega
      subst l
      suffices hij : i = j from Prod.ext hij rfl
      by_contra hij
      have hdist := hsep (i, k) (hold hp).1 j (hold hp).2 (hold hq).2 hij
      have htri := dist_triangle (point (k - m) i)
        (point (k - m) (charge (i, k))) (point (k - m) j)
      rw [dist_comm (point (k - m) (charge (i, k))) (point (k - m) j), heq.1] at htri
      have hpNear := hpCharge.2.2
      have hqNear := hqCharge.2.2
      change dist (point (k - m) i) (point (k - m) (charge (i, k))) < 1 / 2 at hpNear
      change dist (point (k - m) j) (point (k - m) (charge (j, k))) < 1 / 2 at hqNear
      rw [heq.1] at hpNear
      linarith
  have hsplit : old.card + new.card = E.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := E) _
  calc
    E.card = old.card + new.card := hsplit.symm
    _ ≤ 2 * m * Fintype.card ι + m * Fintype.card ι := Nat.add_le_add holdCard hnewCard
    _ = 3 * m * Fintype.card ι := by rw [← Nat.add_mul, show 2 * m + m = 3 * m by omega]

/-- The same count for nested representative sets on the actual finite range of levels. -/
theorem interior_exceptions_card_le_of_nested [PseudoMetricSpace X] (m T : ℕ)
    (active : ℕ → Finset ι) (hmono : Monotone active)
    (point : ℕ → ι → X) (E : Finset (ι × ℕ))
    (hlevel : ∀ p ∈ E, m ≤ p.2 ∧ p.2 + m ≤ T ∧ p.1 ∈ active p.2)
    (hsep : ∀ k i j, i ∈ active k → j ∈ active k → i ≠ j →
      1 ≤ dist (point k i) (point k j))
    (hnear : ∀ p ∈ E, p.1 ∈ active (p.2 - m) →
      ∃ j, j ≠ p.1 ∧ j ∈ active (p.2 + m) ∧
        dist (point (p.2 - m) p.1) (point (p.2 - m) j) < 1 / 2) :
    E.card ≤ 3 * m * Fintype.card ι := by
  classical
  let activation (i : ι) : ℕ :=
    if h : ∃ k, k ≤ T ∧ i ∈ active k then Nat.find h else T + 1
  have hactive (i : ι) {k : ℕ} (hk : k ≤ T) :
      activation i ≤ k ↔ i ∈ active k := by
    by_cases h : ∃ l, l ≤ T ∧ i ∈ active l
    · rw [show activation i = Nat.find h from dif_pos h]
      exact ⟨fun hle => hmono hle (Nat.find_spec h).2, fun hi => Nat.find_min' h ⟨hk, hi⟩⟩
    · refine iff_of_false ?_ (fun hi => h ⟨k, hk, hi⟩)
      rw [show activation i = T + 1 from dif_neg h]
      omega
  apply interior_exceptions_card_le m activation point E
  · intro p hp
    obtain ⟨hm, hT, hi⟩ := hlevel p hp
    exact ⟨hm, (hactive _ (by omega)).mpr hi⟩
  · intro p hp j hi hj hij
    have hT := (hlevel p hp).2.1
    have hk : p.2 - m ≤ T := by omega
    exact hsep _ _ _ ((hactive _ hk).mp hi) ((hactive _ hk).mp hj) hij
  · intro p hp hOld
    obtain ⟨hm, hT, _⟩ := hlevel p hp
    obtain ⟨j, hj, hLater, hClose⟩ := hnear p hp ((hactive _ (by omega)).mp hOld)
    exact ⟨j, hj, (hactive _ hT).mpr hLater, hClose⟩

/-- The first and last \(m\) levels contribute at most \(2mN\) pairs, even if
they overlap or if every representative is counted at an endpoint level. -/
theorem endpoint_pairs_card_le (m T : ℕ) (E : Finset (ι × ℕ))
    (hlevel : ∀ p ∈ E, p.2 ≤ T ∧ (p.2 < m ∨ T < p.2 + m)) :
    E.card ≤ 2 * m * Fintype.card ι := by
  let first := E.filter fun p => p.2 < m
  let last := E.filter fun p => ¬ p.2 < m
  have hfirst : first.card ≤ m * Fintype.card ι := by
    apply card_le_of_offsets first m id (fun p hp => (Finset.mem_filter.mp hp).2)
    exact fun _ _ _ _ h => h
  have hlast : last.card ≤ m * Fintype.card ι := by
    apply card_le_of_offsets last m (fun p => (p.1, T - p.2))
    · intro p hp
      obtain ⟨hE, hnot⟩ := Finset.mem_filter.mp hp
      obtain ⟨hT, hend⟩ := hlevel p hE
      change T - p.2 < m
      omega
    · rintro ⟨i, k⟩ hp ⟨j, l⟩ hq heq
      simp only [Prod.mk.injEq] at heq ⊢
      have hk := (hlevel (i, k) (Finset.mem_filter.mp hp).1).1
      have hl := (hlevel (j, l) (Finset.mem_filter.mp hq).1).1
      exact ⟨heq.1, by omega⟩
  have hsplit : first.card + last.card = E.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := E) _
  calc
    E.card = first.card + last.card := hsplit.symm
    _ ≤ m * Fintype.card ι + m * Fintype.card ι := Nat.add_le_add hfirst hlast
    _ = 2 * m * Fintype.card ι := by rw [← Nat.add_mul, two_mul]

end KKM.BowditchActivation
