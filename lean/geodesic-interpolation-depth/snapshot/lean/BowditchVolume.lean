import BowditchActivation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The finite run decomposition and the volume estimate from buffered projection bounds. -/

open Set Metric MeasureTheory

namespace KKM.BowditchVolume

variable {ι X : Type*} [Fintype ι]

def clipped (activation : ι → ℕ) (m K : ℕ) (p : ι × ℕ) : Prop :=
  activation p.1 ≤ p.2 ∧ m ≤ p.2 ∧ p.2 + m ≤ K

def good (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ)) (p : ι × ℕ) : Prop :=
  clipped activation m K p ∧ p ∉ E

noncomputable def runStarts (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ)) :
    Finset (ι × ℕ) := by
  classical
  exact (Finset.univ ×ˢ Finset.range (K + 1)).filter fun p =>
    good activation m K E p ∧ (p.2 = 0 ∨ ¬ good activation m K E (p.1, p.2 - 1))

theorem mem_runStarts {activation : ι → ℕ} {m K : ℕ} {E : Finset (ι × ℕ)} {p : ι × ℕ} :
    p ∈ runStarts activation m K E ↔
      good activation m K E p ∧ (p.2 = 0 ∨ ¬ good activation m K E (p.1, p.2 - 1)) := by
  classical
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    refine Finset.mem_filter.mpr ⟨?_, hp⟩
    have hk := hp.1.1.2.2
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩

/-- A run begins at the clipped first active level or immediately after an exception. -/
theorem runStarts_card_le (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ)) :
    (runStarts activation m K E).card ≤ Fintype.card ι + E.card := by
  classical
  let starts := runStarts activation m K E
  let first := starts.filter fun p => p.2 = max (activation p.1) m
  let after := starts.filter fun p => ¬ p.2 = max (activation p.1) m
  have hfirst : first.card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
    rintro ⟨i, k⟩ hp ⟨j, l⟩ hq hij
    change i = j at hij
    subst j
    exact Prod.ext rfl ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hafter : after.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2 - 1))
    · rintro ⟨i, k⟩ hp
      have hstart := mem_runStarts.mp (Finset.mem_filter.mp hp).1
      have hnot := (Finset.mem_filter.mp hp).2
      obtain ⟨hi, hm, hK⟩ := hstart.1.1
      have hmax : max (activation i) m ≤ k := max_le hi hm
      change k ≠ max (activation i) m at hnot
      have hprev : clipped activation m K (i, k - 1) := by
        have hlt := lt_of_le_of_ne hmax (Ne.symm hnot)
        have hi' := le_max_left (activation i) m
        have hm' := le_max_right (activation i) m
        change activation i ≤ k - 1 ∧ m ≤ k - 1 ∧ k - 1 + m ≤ K
        exact ⟨by omega, by omega, by omega⟩
      by_cases he : (i, k - 1) ∈ E
      · exact he
      · have hgood : good activation m K E (i, k - 1) := ⟨hprev, he⟩
        exact False.elim (hstart.2.elim (by omega) (fun h => h hgood))
    · rintro ⟨i, k⟩ hp ⟨j, l⟩ hq heq
      have hk := (mem_runStarts.mp (Finset.mem_filter.mp hp).1).1.1
      have hl := (mem_runStarts.mp (Finset.mem_filter.mp hq).1).1.1
      have hnk := (Finset.mem_filter.mp hp).2
      have hnl := (Finset.mem_filter.mp hq).2
      have hik : max (activation i) m ≤ k := max_le hk.1 hk.2.1
      have hjl : max (activation j) m ≤ l := max_le hl.1 hl.2.1
      change k ≠ max (activation i) m at hnk
      change l ≠ max (activation j) m at hnl
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (by omega)
  have hsplit : first.card + after.card = starts.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := starts) _
  exact hsplit.symm.le.trans (Nat.add_le_add hfirst hafter)

/-- The right end of a good run is the last consecutive good level from its start. -/
noncomputable def runEnd (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ)) (p : ι × ℕ) :
    ℕ := by
  classical
  exact Nat.findGreatest (fun b => p.2 ≤ b ∧
    ∀ k, p.2 ≤ k → k ≤ b → good activation m K E (p.1, k)) K

theorem runEnd_spec {activation : ι → ℕ} {m K : ℕ} {E : Finset (ι × ℕ)} {p : ι × ℕ}
    (hp : p ∈ runStarts activation m K E) :
    p.2 ≤ runEnd activation m K E p ∧
      ∀ k, p.2 ≤ k → k ≤ runEnd activation m K E p → good activation m K E (p.1, k) := by
  classical
  have hg := (mem_runStarts.mp hp).1
  have hk := hg.1.2.2
  unfold runEnd
  refine Nat.findGreatest_spec
    (P := fun b => p.2 ≤ b ∧
      ∀ k, p.2 ≤ k → k ≤ b → good activation m K E (p.1, k))
    (m := p.2) (by omega) ?_
  refine ⟨le_rfl, fun k ha hb => ?_⟩
  obtain rfl := le_antisymm hb ha
  exact hg

/-- The run cannot be extended to the next level. -/
theorem runEnd_succ_not_good {activation : ι → ℕ} {m K : ℕ} {E : Finset (ι × ℕ)}
    {p : ι × ℕ} (hp : p ∈ runStarts activation m K E) :
    ¬ good activation m K E (p.1, runEnd activation m K E p + 1) := by
  classical
  intro hgood
  have hr := runEnd_spec hp
  have hK := hgood.1.2.2
  have hle : runEnd activation m K E p + 1 ≤ runEnd activation m K E p := by
    conv_rhs => unfold runEnd
    refine Nat.le_findGreatest (n := K)
      (P := fun b => p.2 ≤ b ∧
        ∀ k, p.2 ≤ k → k ≤ b → good activation m K E (p.1, k))
      (by omega) ⟨by omega, ?_⟩
    intro k ha hb
    by_cases he : k = runEnd activation m K E p + 1
    · simpa [he] using hgood
    · exact hr.2 k ha (by omega)
  omega

theorem runEnd_eq_start_of_not_good_succ {activation : ι → ℕ} {m K : ℕ} {E : Finset (ι × ℕ)}
    {p : ι × ℕ} (hp : p ∈ runStarts activation m K E)
    (hnext : ¬ good activation m K E (p.1, p.2 + 1)) :
    runEnd activation m K E p = p.2 := by
  have hr := runEnd_spec hp
  exact le_antisymm (le_of_not_gt fun h => hnext (hr.2 _ (by omega) (by omega))) hr.1

theorem exists_run_of_good {activation : ι → ℕ} {m K : ℕ} {E : Finset (ι × ℕ)}
    {i : ι} {k : ℕ} (hg : good activation m K E (i, k)) :
    ∃ a, (i, a) ∈ runStarts activation m K E ∧ a ≤ k ∧
      k ≤ runEnd activation m K E (i, a) := by
  classical
  suffices ∃ a, (i, a) ∈ runStarts activation m K E ∧ a ≤ k ∧
      ∀ l, a ≤ l → l ≤ k → good activation m K E (i, l) by
    obtain ⟨a, ha, hak, hgood⟩ := this
    refine ⟨a, ha, hak, ?_⟩
    unfold runEnd
    have hk := hg.1.2.2
    exact Nat.le_findGreatest (by omega) ⟨hak, hgood⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hstart : (i, k) ∈ runStarts activation m K E
    · exact ⟨k, hstart, le_rfl, fun l ha hb => by obtain rfl := le_antisymm hb ha; exact hg⟩
    · have hk0 : k ≠ 0 := fun he => hstart (mem_runStarts.mpr ⟨hg, Or.inl he⟩)
      have hp : good activation m K E (i, k - 1) := by
        by_contra hn
        exact hstart (mem_runStarts.mpr ⟨hg, Or.inr hn⟩)
      obtain ⟨a, ha, hka, hgood⟩ := ih (k - 1) (by omega) hp
      refine ⟨a, ha, by omega, fun l hl hlk => ?_⟩
      by_cases he : l = k
      · simpa [he] using hg
      · exact hgood l hl (by omega)

theorem good_runs_card_le (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ))
    (hE : E.card ≤ 3 * m * Fintype.card ι) :
    (runStarts activation m K E).card ≤ (1 + 3 * m) * Fintype.card ι := by
  simpa only [Nat.add_mul, Nat.one_mul] using
    (runStarts_card_le activation m K E).trans (Nat.add_le_add_left hE _)


/-- The integer exclusion intervals cover the full buffered interval, including a singleton run. -/
theorem exists_level_of_mem_buffer {a b : ℕ} {L s : ℝ} (hL : 1 ≤ L)
    (hs : s ∈ Icc ((a : ℝ) - L) ((b : ℝ) + L)) (hab : a ≤ b) :
    ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ s ∈ Icc ((k : ℝ) - L) ((k : ℝ) + L) := by
  have hlo := hs.1
  have hhi := hs.2
  by_cases ha : s ≤ a
  · exact ⟨a, le_rfl, hab, hlo, by linarith⟩
  by_cases hb : (b : ℝ) ≤ s
  · exact ⟨b, hab, le_rfl, by linarith, hhi⟩
  have hnonneg : 0 ≤ s := (Nat.cast_nonneg a).trans (le_of_not_ge ha)
  have hfloor := Nat.floor_le hnonneg
  have hnext := Nat.lt_floor_add_one s
  exact ⟨⌊s⌋₊, Nat.le_floor (le_of_not_ge ha), Nat.floor_le_of_le (le_of_not_ge hb),
    by linarith, by linarith⟩

noncomputable def endpointPairs (m K : ℕ) : Finset (ι × ℕ) := by
  classical
  exact (Finset.univ ×ˢ Finset.range (K + 1)).filter fun p => p.2 < m ∨ K < p.2 + m

theorem mem_endpointPairs {m K : ℕ} {p : ι × ℕ} :
    p ∈ endpointPairs m K ↔ p.2 ≤ K ∧ (p.2 < m ∨ K < p.2 + m) := by
  classical
  simp [endpointPairs, Finset.mem_product, Nat.lt_succ_iff]

def projectionSlab (proj : ι → X → ℝ) (B : ℝ) (p : ι × ℕ) (b : ℕ) : Set X :=
  proj p.1 ⁻¹' Icc ((p.2 : ℝ) - B) ((b : ℝ) + B)

omit [Fintype ι] in
/-- A ray cover at continuous radii gives the discrete cover by rounding down once. -/
theorem discrete_ball_cover [PseudoMetricSpace X] (activation : ι → ℕ)
    (γ : ι → ℝ → X) (T A : ℝ) (Q : Set X)
    (hrays : ∀ x ∈ Q, ∃ i t, 0 ≤ t ∧ t ≤ T ∧ dist x (γ i t) ≤ A)
    (hspeed : ∀ i t u, dist (γ i t) (γ i u) ≤ |t - u|)
    (hrep : ∀ i (k : ℕ), k ≤ ⌊T⌋₊ →
      ∃ j, activation j ≤ k ∧ dist (γ i k) (γ j k) ≤ 1) :
    ∀ x ∈ Q, ∃ (j : ι) (k : ℕ), activation j ≤ k ∧ k ≤ ⌊T⌋₊ ∧
      x ∈ closedBall (γ j k) (A + 2) := by
  intro x hx
  obtain ⟨i, t, ht, htT, hxt⟩ := hrays x hx
  let k := ⌊t⌋₊
  have hk := Nat.floor_mono htT
  obtain ⟨j, hj, hdist⟩ := hrep i k hk
  have hlo : (k : ℝ) ≤ t := Nat.floor_le ht
  have hhi : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmove := hspeed i t k
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at hmove
  refine ⟨j, k, hj, hk, ?_⟩
  rw [mem_closedBall]
  linarith [dist_triangle x (γ i t) (γ j k), dist_triangle (γ i t) (γ i k) (γ j k)]

/-- Balls at good levels sit in the slab of their run. Both ends are inclusive. -/
theorem subset_balls_union_slabs [DecidableEq ι] [PseudoMetricSpace X] (activation : ι → ℕ) (m K : ℕ)
    (E : Finset (ι × ℕ)) (center : ℕ → ι → X) (proj : ι → X → ℝ) (B : ℝ) (Q : Set X)
    (hcover : ∀ x ∈ Q, ∃ (i : ι) (k : ℕ), activation i ≤ k ∧ k ≤ K ∧
      x ∈ closedBall (center k i) B)
    (hlip : ∀ i, LipschitzWith 1 (proj i))
    (hcoord : ∀ i k, proj i (center k i) = (k : ℝ)) :
    Q ⊆ (⋃ p ∈ E ∪ endpointPairs m K, closedBall (center p.2 p.1) B) ∪
      (⋃ p ∈ runStarts activation m K E,
        Q ∩ projectionSlab proj B p (runEnd activation m K E p)) := by
  classical
  intro x hx
  obtain ⟨i, k, hi, hk, hxball⟩ := hcover x hx
  by_cases hbad : (i, k) ∈ E ∪ endpointPairs m K
  · exact Or.inl (mem_iUnion₂.mpr ⟨(i, k), hbad, hxball⟩)
  have hEnds : ¬ (k < m ∨ K < k + m) :=
    fun h => hbad (Finset.mem_union_right _ (mem_endpointPairs.mpr ⟨hk, h⟩))
  have hgood : good activation m K E (i, k) :=
    ⟨⟨hi, by omega, by omega⟩, fun h => hbad (Finset.mem_union_left _ h)⟩
  obtain ⟨a, ha, hak, hkb⟩ := exists_run_of_good hgood
  have hdist := (hlip i).dist_le_mul x (center k i)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hcoord] at hdist
  have habs := abs_le.mp (hdist.trans (mem_closedBall.mp hxball))
  have ha' : (a : ℝ) ≤ k := by exact_mod_cast hak
  have hb' : (k : ℝ) ≤ runEnd activation m K E (i, a) := by exact_mod_cast hkb
  exact Or.inr (mem_iUnion₂.mpr ⟨(i, a), ha, hx, by
    change (a : ℝ) - B ≤ proj i x ∧
      proj i x ≤ (runEnd activation m K E (i, a) : ℝ) + B
    constructor <;> linarith [habs.1, habs.2]⟩)

/-- Absence of local exceptions puts every generator on one side of the buffered interval. -/
theorem generators_subset_outer_regions
    (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ)) (proj : ι → X → ℝ)
    (L : ℝ) (hL : 1 ≤ L) (G : Set X)
    (hexcept : ∀ (i : ι) (k : ℕ) x, clipped activation m K (i, k) → x ∈ G →
      proj i x ∈ Icc ((k : ℝ) - L) ((k : ℝ) + L) → (i, k) ∈ E)
    {p : ι × ℕ} (hp : p ∈ runStarts activation m K E) :
    G ⊆ {x | proj p.1 x ≤ (p.2 : ℝ) - L} ∪
      {x | (runEnd activation m K E p : ℝ) + L ≤ proj p.1 x} := by
  intro x hx
  by_contra hn
  have hnot : ¬ (proj p.1 x ≤ (p.2 : ℝ) - L ∨
      (runEnd activation m K E p : ℝ) + L ≤ proj p.1 x) := hn
  have hr := runEnd_spec hp
  obtain ⟨k, ha, hb, hxk⟩ := exists_level_of_mem_buffer hL
    (s := proj p.1 x) (a := p.2) (b := runEnd activation m K E p) (by
      exact ⟨le_of_lt (lt_of_not_ge (fun h => hnot (Or.inl h))),
        le_of_lt (lt_of_not_ge (fun h => hnot (Or.inr h)))⟩) hr.1
  have hg := hr.2 k ha hb
  exact hg.2 (hexcept p.1 k x hg.1 hx hxk)


open scoped ENNReal

noncomputable def volumeConstant (m : ℕ) (ballBound slabBound : ℝ≥0∞) : ℝ≥0∞ :=
  ((5 * m : ℕ) : ℝ≥0∞) * ballBound + ((1 + 3 * m : ℕ) : ℝ≥0∞) * slabBound

theorem volumeConstant_ne_top (m : ℕ) {ballBound slabBound : ℝ≥0∞}
    (hball : ballBound ≠ ⊤) (hslab : slabBound ≠ ⊤) :
    volumeConstant m ballBound slabBound ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hball,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hslab⟩

private theorem measure_biUnion_le_card_mul [MeasurableSpace X] (μ : Measure X)
    {α : Type*} (s : Finset α) (A : α → Set X) (V : ℝ≥0∞) (hA : ∀ j ∈ s, μ (A j) ≤ V) :
    μ (⋃ j ∈ s, A j) ≤ (s.card : ℝ≥0∞) * V := by
  classical
  calc
    _ ≤ ∑ j ∈ s, μ (A j) := measure_biUnion_finset_le s A
    _ ≤ ∑ _j ∈ s, V := Finset.sum_le_sum hA
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The common-sphere volume bound, with Proposition 3.5 as an explicit hypothesis.
The slab bound may depend on the fixed buffer width L - B. -/
theorem hull_volume_le [DecidableEq ι] [PseudoMetricSpace X] [MeasurableSpace X]
    (activation : ι → ℕ) (m K : ℕ) (E : Finset (ι × ℕ))
    (center : ℕ → ι → X) (proj : ι → X → ℝ) (G : Set X) (hull : Set X → Set X)
    (μ : Measure X) (B L : ℝ) (ballBound slabBound : ℝ≥0∞)
    (hB : 0 < B) (hBL : B < L) (hL : 1 ≤ L) (hull_mono : Monotone hull)
    (hcover : ∀ x ∈ hull G, ∃ (i : ι) (k : ℕ), activation i ≤ k ∧ k ≤ K ∧
      x ∈ closedBall (center k i) B)
    (hlip : ∀ i, LipschitzWith 1 (proj i))
    (hcoord : ∀ i k, proj i (center k i) = (k : ℝ))
    (hE : ∀ p ∈ E, clipped activation m K p)
    (hsep : ∀ p ∈ E, ∀ j, activation p.1 ≤ p.2 - m →
      activation j ≤ p.2 - m → p.1 ≠ j →
      1 ≤ dist (center (p.2 - m) p.1) (center (p.2 - m) j))
    (hnear : ∀ p ∈ E, activation p.1 ≤ p.2 - m →
      ∃ j, j ≠ p.1 ∧ activation j ≤ p.2 + m ∧
        dist (center (p.2 - m) p.1) (center (p.2 - m) j) < 1 / 2)
    (hexcept : ∀ (i : ι) (k : ℕ) x, clipped activation m K (i, k) → x ∈ G →
      proj i x ∈ Icc ((k : ℝ) - L) ((k : ℝ) + L) → (i, k) ∈ E)
    (hball : ∀ x, μ (closedBall x B) ≤ ballBound)
    (bowditch35 : ∀ (i : ι) (left a b right : ℝ),
      0 < L - B → a < b → L - B ≤ a - left → L - B ≤ right - b →
      μ (hull ({x | proj i x ≤ left} ∪ {x | right ≤ proj i x}) ∩
        (proj i ⁻¹' Icc a b)) ≤ slabBound) :
    μ (hull G) ≤ volumeConstant m ballBound slabBound * (Fintype.card ι : ℝ≥0∞) := by
  classical
  have hECard := BowditchActivation.interior_exceptions_card_le m activation center E
    (fun p hp => ⟨(hE p hp).2.1, (hE p hp).1⟩) hsep hnear
  let bad := E ∪ endpointPairs m K
  let starts := runStarts activation m K E
  have hBadCard : bad.card ≤ 5 * m * Fintype.card ι := by
    have hEnd : (endpointPairs (ι := ι) m K).card ≤ 2 * m * Fintype.card ι :=
      BowditchActivation.endpoint_pairs_card_le m K _ (fun _ hp => mem_endpointPairs.mp hp)
    calc
      bad.card ≤ E.card + (endpointPairs (ι := ι) m K).card := Finset.card_union_le _ _
      _ ≤ 3 * m * Fintype.card ι + 2 * m * Fintype.card ι := Nat.add_le_add hECard hEnd
      _ = 5 * m * Fintype.card ι := by rw [← Nat.add_mul, show 3 * m + 2 * m = 5 * m by omega]
  have hStartCard := good_runs_card_le activation m K E hECard
  let balls (p : ι × ℕ) := closedBall (center p.2 p.1) B
  let slabs (p : ι × ℕ) := hull G ∩ projectionSlab proj B p (runEnd activation m K E p)
  have hslab (p : ι × ℕ) (hp : p ∈ starts) : μ (slabs p) ≤ slabBound := by
    have hab : (p.2 : ℝ) ≤ (runEnd activation m K E p : ℝ) := by
      exact_mod_cast (runEnd_spec hp).1
    have hsub := generators_subset_outer_regions activation m K E proj L hL G hexcept hp
    exact (measure_mono (inter_subset_inter_left _ (hull_mono hsub))).trans
      (bowditch35 p.1 ((p.2 : ℝ) - L) ((p.2 : ℝ) - B)
        ((runEnd activation m K E p : ℝ) + B) ((runEnd activation m K E p : ℝ) + L)
        (sub_pos.mpr hBL) (by linarith) (by linarith) (by linarith))
  calc
    μ (hull G) ≤ μ ((⋃ p ∈ bad, balls p) ∪ (⋃ p ∈ starts, slabs p)) :=
      measure_mono (subset_balls_union_slabs activation m K E center proj B (hull G)
        hcover hlip hcoord)
    _ ≤ μ (⋃ p ∈ bad, balls p) + μ (⋃ p ∈ starts, slabs p) := measure_union_le _ _
    _ ≤ (bad.card : ℝ≥0∞) * ballBound + (starts.card : ℝ≥0∞) * slabBound :=
      add_le_add (measure_biUnion_le_card_mul μ bad balls ballBound (fun p _ => hball _))
        (measure_biUnion_le_card_mul μ starts slabs slabBound hslab)
    _ ≤ ((5 * m * Fintype.card ι : ℕ) : ℝ≥0∞) * ballBound +
        (((1 + 3 * m) * Fintype.card ι : ℕ) : ℝ≥0∞) * slabBound := by
      gcongr
    _ = _ := by push_cast [volumeConstant]; ring

end KKM.BowditchVolume
