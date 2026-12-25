import InterpolationJointRegrouping
import ReusableInterpolation

/-! Simultaneously select the weighted representatives of several cuts. -/

open Set Metric
open scoped BigOperators

namespace KKM.InterpolationTreeClipping.CrossCut

noncomputable section

variable {ι J E : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Use separate vector and mass coordinates for each cut and one common price. -/
def moment (cut : ι → J) (v : ι → E) (price : ι → ℝ) (i : ι) :
    (J → E × ℝ) × ℝ :=
  (fun j => (if cut i = j then v i else 0, if cut i = j then 1 else 0), price i)

private theorem sparse_probability {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) :
    ∃ s : Finset V, ∃ pick : s → ι, ∃ a : s → ℝ,
      s.card ≤ Module.finrank ℝ V + 1 ∧ (∀ j, 0 ≤ a j) ∧ ∑ j, a j = 1 ∧
      ∑ j : s, a j • v (pick j) = ∑ i, w i • v i := by
  classical
  have h : (∑ i, w i • v i) ∈ convexHull ℝ (range v) :=
    (convex_convexHull ℝ (range v)).sum_mem (fun i _ => hw i) ht
      (fun i _ => subset_convexHull ℝ (range v) ⟨i, rfl⟩)
  let s := Caratheodory.minCardFinsetOfMemConvexHull h
  have hsub := Caratheodory.minCardFinsetOfMemConvexHull_subseteq h
  have hmem := Caratheodory.mem_minCardFinsetOfMemConvexHull h
  rw [Finset.convexHull_eq] at hmem
  obtain ⟨a, ha, hsum, heq⟩ := hmem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at heq
  have hp (j : s) : ∃ i, v i = j.val := hsub j.property
  choose pick hpick using hp
  refine ⟨s, pick, fun j => a j.val, ?_, fun j => ha _ j.property, ?_, ?_⟩
  · have hcard := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull h).card_le_finrank_succ
    rw [Fintype.card_coe] at hcard
    exact hcard.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · rw [← hsum, Finset.univ_eq_attach, Finset.sum_attach]
  · simp_rw [hpick]
    rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun x => a x • x)]
    exact heq

/-- A single selection preserves each cut's mass and vector mean, and the
total price across all cuts. The bound counts every selected occurrence. -/
theorem exists_sparse_cuts (cut : ι → J) (v : ι → E) (price w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ s : Finset ((J → E × ℝ) × ℝ), ∃ pick : s → ι, ∃ a : s → ℝ,
      s.card ≤ Fintype.card J * (Module.finrank ℝ E + 1) + 2 ∧
      (∀ j, 0 ≤ a j) ∧
      (∀ j, ∑ i ∈ Finset.univ.filter (fun i => cut (pick i) = j), a i =
        ∑ i ∈ Finset.univ.filter (fun i => cut i = j), w i) ∧
      (∀ j, ∑ i ∈ Finset.univ.filter (fun i => cut (pick i) = j), a i • v (pick i) =
        ∑ i ∈ Finset.univ.filter (fun i => cut i = j), w i • v i) ∧
      ∑ i : s, a i * price (pick i) = ∑ i, w i * price i := by
  obtain ⟨s, pick, a, hc, ha, _, hm⟩ := sparse_probability (moment cut v price) w hw ht
  refine ⟨s, pick, a, ?_, ha, ?_, ?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_pi_fintype] at hc
    simpa only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, add_assoc] using hc
  · intro j
    have h := congrArg (fun x : (J → E × ℝ) × ℝ => (x.1 j).2) hm
    simpa only [Prod.fst_sum, Finset.sum_apply, Prod.snd_sum, moment, Prod.smul_fst, Pi.smul_apply,
      Prod.smul_snd, smul_ite, smul_zero, smul_eq_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_filter] using h
  · intro j
    have h := congrArg (fun x : (J → E × ℝ) × ℝ => (x.1 j).1) hm
    simpa only [Prod.fst_sum, Finset.sum_apply, moment, Prod.smul_fst, Pi.smul_apply,
      smul_ite, smul_zero, Finset.sum_filter] using h
  · have h := congrArg Prod.snd hm
    simpa only [Prod.snd_sum, Prod.smul_snd, moment, smul_eq_mul] using h

end
end KKM.InterpolationTreeClipping.CrossCut


namespace KKM.InterpolationTreeClipping.Oracle.JoinProgram

open scoped unitInterval

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

private def rowInstruction (i : A × Bool) : JoinInstruction (A × Bool) :=
  ⟨(i.1, false), (i.1, true),
    if i.2 then ⟨2/3, by norm_num, by norm_num⟩ else ⟨1/3, by norm_num, by norm_num⟩⟩

/-- Build two values per row from two generators, then interpolate within each row. -/
def rowProgram (initial : A × Bool → I) : ℕ → JoinProgram Bool (A × Bool)
  | 0 => .layer (.inputs id) (fun i => ⟨false, true, initial i⟩)
  | d + 1 => .layer (rowProgram initial d) rowInstruction

omit [Fintype A] in
open private parents from ReusableInterpolation in
private theorem row_parents (wanted : Finset (A × Bool)) :
    parents rowInstruction wanted = (wanted.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) := by
  classical
  ext x
  rcases x with ⟨a, b⟩
  simp only [parents, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true, rowInstruction]
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
    · exact ⟨i, hi, congrArg Prod.fst he⟩
    · exact ⟨i, hi, congrArg Prod.fst he⟩
  · rintro ⟨i, hi, he⟩
    cases b
    · exact Or.inl ⟨i, hi, by simp [he]⟩
    · exact Or.inr ⟨i, hi, by simp [he]⟩

open private parents from ReusableInterpolation in
/-- A row can share its predecessors, while different rows have disjoint ancestors. -/
theorem gateCount_prune_rows (initial : A × Bool → I) (d : ℕ) (wanted : Finset (A × Bool)) :
    ((rowProgram initial d).prune wanted).gateCount =
      2 * d * (wanted.image Prod.fst).card + wanted.card := by
  classical
  induction d generalizing wanted with
  | zero => simp only [rowProgram, prune, gateCount, Fintype.card_coe, mul_zero, zero_mul, zero_add]
  | succ d ih =>
    have himage (s : Finset A) : (s ×ˢ (Finset.univ : Finset Bool)).image Prod.fst = s := by
      ext a
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun ha => ⟨(a, false), ha, rfl⟩⟩
    simp only [rowProgram, prune, gateCount, Fintype.card_coe, ih, row_parents, himage,
      Finset.card_product, Finset.card_univ, Fintype.card_bool]
    ring

/-- One requested value per row can force quadratic inherited cost in the fixed
catalogue, even though there are linearly many requested values. -/
theorem gateCount_prune_one_per_row (initial : A × Bool → I) (d : ℕ) (f : A → Bool) :
    let wanted := Finset.univ.image (fun a => (a, f a))
    wanted.card = Fintype.card A ∧
      ((rowProgram initial d).prune wanted).gateCount = (2 * d + 1) * Fintype.card A := by
  classical
  dsimp only
  have hc : (Finset.univ.image (fun a => (a, f a))).card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ]
  rw [gateCount_prune_rows, Finset.image_image]
  change _ ∧ 2 * d * (Finset.univ.image id).card + _ = _
  rw [Finset.image_id, Finset.card_univ, hc]
  exact ⟨rfl, by ring⟩

/-- Positive mass at every cut forces every row to be represented in the
fixed catalogue, regardless of which representative is chosen in each row. -/
theorem gateCount_prune_of_positive_row_mass (initial : A × Bool → I) (d : ℕ)
    (wanted : Finset (A × Bool)) (a : A × Bool → ℝ)
    (hmass : ∀ j, 0 < ∑ i ∈ wanted.filter (fun i => i.1 = j), a i) :
    (2 * d + 1) * Fintype.card A ≤ ((rowProgram initial d).prune wanted).gateCount := by
  classical
  have hrows : wanted.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have hn : (wanted.filter (fun i => i.1 = j)).Nonempty := by
      by_contra h
      have hz := Finset.not_nonempty_iff_eq_empty.1 h
      simpa [hz] using hmass j
    obtain ⟨i, hi⟩ := hn
    exact Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
  have hcard : Fintype.card A ≤ wanted.card := by
    simpa only [hrows, Finset.card_univ] using Finset.card_image_le (f := Prod.fst) (s := wanted)
  rw [gateCount_prune_rows, hrows, Finset.card_univ, Nat.add_mul, one_mul]
  exact Nat.add_le_add_left hcard _

open Tree

variable {J : Type*} [Fintype J] {X : Type*} {α : Type}

/-- All the supplied replay gates used by a family of selected frontiers.
When a key occurs in several cuts, the union retains it once. -/
def cutReplayIndices [DecidableEq α] (U : J → Tree X) (index : J → X → α) : Finset α :=
  Finset.univ.biUnion fun j =>
    Finset.univ.image fun i : (U j).LeafIndex => index j ((U j).leafLabel i)

omit [Fintype A] [DecidableEq A] in
theorem card_cutReplayIndices_le [DecidableEq α] (U : J → Tree X) (index : J → X → α) :
    (cutReplayIndices U index).card ≤ (∑ j, (U j).joinCount) + Fintype.card J := by
  unfold cutReplayIndices
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ j, Fintype.card (U j).LeafIndex := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Finset.card_univ] using
        Finset.card_image_le (f := fun i : (U j).LeafIndex => index j ((U j).leafLabel i))
          (s := Finset.univ)
    _ = _ := by
      simp [← joinCount_succ, Finset.sum_add_distrib]

omit [Fintype A] [DecidableEq A] in
theorem eval_prune_cutReplay [DecidableEq α] {X' : Type*} [MetricSpace X']
    {ι : Type} (P : JoinProgram ι α) (g : Interpolation X') (input : ι → X')
    (U : J → Tree X) (index : J → X → α) (j : J) (i : (U j).LeafIndex) :
    let key : ↥(cutReplayIndices U index) :=
      ⟨index j ((U j).leafLabel i),
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
          Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩⟩
    (P.prune (cutReplayIndices U index)).eval g input key =
      P.eval g input (index j ((U j).leafLabel i)) :=
  P.eval_prune g input _ _

end
end KKM.InterpolationTreeClipping.Oracle.JoinProgram


namespace KKM.InterpolationTreeClipping.CrossCut

noncomputable section

open Tree FiniteSampling
open scoped InnerProductSpace

variable {X E J : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J]

omit [MetricSpace X] in
/-- A filtered sum of the weighted leaf occurrences recovers the given cut's mean. -/
private theorem sum_original_cut {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (T : J → Tree X) (weight : J → ℝ) (f : (j : J) → (T j).LeafIndex → W) (j : J) :
    ∑ i ∈ Finset.univ.filter (fun i : Σ k, (T k).LeafIndex => i.1 = j),
        (weight i.1 * (T i.1).leafWeight i.2) • f i.1 i.2 =
      weight j • ∑ i : (T j).LeafIndex, (T j).leafWeight i • f j i := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  simp only [mul_smul]
  rw [Finset.sum_eq_single j]
  · simp [Finset.smul_sum]
  · intro k _ hk
    simp [hk]
  · simp

omit [MetricSpace X] in
open private balanced_weights from InterpolationCurvatureDepth in
private theorem realize_weighted_cut {A : Type*} (s : Finset A) (z : A → X)
    (mass : ℝ) (hmass : 0 < mass) (a : A → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hs : ∑ i ∈ s, a i = mass) :
    ∃ U : Tree X, U.LeavesIn (z '' (s : Set A)) ∧ U.leafCount ≤ s.card ∧
      ∀ f : X → ℝ, mass * U.average f = ∑ i ∈ s, a i * f (z i) := by
  have hn : s.card ≤ 2 ^ s.card := Nat.le_of_lt (s.card.lt_two_pow_self)
  obtain ⟨U, hU, _, hcount, he⟩ := balanced_weights z s.card s (fun i => a i / mass) hn
    (fun i hi => div_nonneg (ha i hi) hmass.le) (by rw [← Finset.sum_div, hs, div_self hmass.ne'])
  refine ⟨U, hU, hcount, ?_⟩
  intro f
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_comm mass, div_mul_cancel₀ _ hmass.ne']

/-- Bound the total new joins and the weighted error for all cuts together.
The replay points are supplied as inputs to those joins. -/
theorem exists_joint_cut_replay {g : Interpolation X} {K : ℝ} {H B : Set X}
    (logs : RadialLogarithms g H E) (hc : SquareComparisonOn g K B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (T : J → Tree X) (f : J → X → X) (r weight : J → ℝ)
    (hr : ∀ j, 0 < r j) (hweight : ∀ j, 0 < weight j) (ht : ∑ j, weight j = 1)
    (hp : ∀ j, (T j).value g ∈ H) (hB : ∀ j, closedBall ((T j).value g) (r j) ⊆ B)
    (hT : ∀ j, (T j).LeavesIn (closedBall ((T j).value g) (r j))) :
    ∃ U : J → Tree X, (∀ j, (U j).LeavesIn (range (T j).leafLabel)) ∧
      (∑ j, ((U j).replace (f j)).joinCount) ≤ Fintype.card J * Module.finrank ℝ E + 2 ∧
      ∑ j, weight j * dist (((U j).replace (f j)).value g) ((T j).value g) ≤
        ∑ j, weight j * ((T j).average (fun x => dist x (f j x)) +
          (5*K*r j/3) * (T j).average (fun x => dist x ((T j).value g)^2)) := by
  let p j := (T j).value g
  let C j := 5*K*r j/6
  let price (j : J) (x : X) := dist x (f j x) + C j * dist x (p j)^2
  let A := Σ j : J, (T j).LeafIndex
  let label (i : A) := (T i.1).leafLabel i.2
  let w (i : A) := weight i.1 * (T i.1).leafWeight i.2
  have hw : ∑ i : A, w i = 1 := by
    rw [Fintype.sum_sigma]
    simpa only [w, ← Finset.mul_sum, leafWeight_total, mul_one] using ht
  obtain ⟨s, pick, a, hcard, ha, hmass, hvec, hprice⟩ :=
    exists_sparse_cuts (fun i : A => i.1) (fun i => logs.log (p i.1) (label i))
      (fun i => price i.1 (label i)) w
      (fun i => mul_nonneg (hweight i.1).le ((T i.1).leafWeight_nonneg i.2)) hw
  let cut (i : s) := (pick i).1
  let support j := Finset.univ.filter (fun i => cut i = j)
  have hmass' (j : J) : ∑ i ∈ support j, a i = weight j := by
    refine (hmass j).trans ?_
    simpa only [smul_eq_mul, mul_one, leafWeight_total, w] using
      (sum_original_cut T weight (W := ℝ) (fun _ _ => 1) j)
  have hex (j : J) : ∃ U : Tree X,
      U.LeavesIn ((label ∘ pick) '' (support j : Set s)) ∧ U.leafCount ≤ (support j).card ∧
      ∀ q : X → ℝ, weight j * U.average q =
        ∑ i ∈ support j, a i * q (label (pick i)) :=
    realize_weighted_cut (support j) (label ∘ pick) (weight j) (hweight j) a
      (fun i _ => ha i) (hmass' j)
  choose U hU hN hav using hex
  have hUr (j : J) : (U j).LeavesIn (range (T j).leafLabel) := by
    apply leaves_mono (hU j)
    rintro _ ⟨i, hi, rfl⟩
    have hij : (pick i).1 = j := (Finset.mem_filter.1 hi).2
    change label (pick i) ∈ range (T j).leafLabel
    generalize pick i = u at hij ⊢
    rcases u with ⟨k, ix⟩
    change k = j at hij
    subst k
    exact ⟨ix, rfl⟩
  have hmoment (j : J) : (U j).vectorAverage (logs.log (p j)) = (T j).vectorAverage (logs.log (p j)) := by
    have hchoice : ∑ i ∈ support j, a i • logs.log (p j) (label (pick i)) =
        weight j • (T j).vectorAverage (logs.log (p j)) := by
      rw [← leaf_expect_vector]
      calc
        _ = ∑ i ∈ support j, a i • logs.log (p (pick i).1) (label (pick i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(show (pick i).1 = j from (Finset.mem_filter.1 hi).2)]
        _ = _ := (hvec j).trans (sum_original_cut T weight
          (fun k i => logs.log (p k) ((T k).leafLabel i)) j)
    apply ext_inner_left ℝ
    intro u
    apply (mul_left_cancel₀ (hweight j).ne')
    rw [inner_vectorAverage, hav, ← real_inner_smul_right, ← hchoice, inner_sum]
    simp only [real_inner_smul_right]
  have hweighted : ∑ j, weight j * (U j).average (price j) =
      ∑ j, weight j * (T j).average (price j) := by
    simp_rw [hav]
    calc
      _ = ∑ i : s, a i * price (pick i).1 (label (pick i)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := cut)
          (t := Finset.univ) (fun i _ => Finset.mem_univ (cut i))]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i hi
        rw [(show (pick i).1 = j from (Finset.mem_filter.1 hi).2)]
      _ = ∑ i : A, w i * price i.1 (label i) := hprice
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [w, label, mul_assoc, ← Finset.mul_sum, ← leaf_expect_scalar, expect,
          Function.comp_apply, smul_eq_mul]
  refine ⟨U, hUr, ?_, ?_⟩
  · simp only [joinCount_replace]
    have hsum : ∑ j, (support j).card = s.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp [support]
    have hall : (∑ j, (U j).joinCount) + Fintype.card J ≤ s.card := calc
      _ = ∑ j, ((U j).joinCount + 1) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ j, (support j).card := Finset.sum_le_sum fun j _ => (joinCount_succ _).le.trans (hN j)
      _ = s.card := hsum
    rw [Nat.mul_add, Nat.mul_one] at hcard
    omega
  · calc
      _ ≤ ∑ j, weight j * ((U j).average (price j) +
          C j * (T j).average (fun x => dist x (p j)^2)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (replay_distance_of_matching_log_mean logs hc hs hK (hr j) (T j) (U j) (f j) (hp j) (hB j) (hT j)
            (leaves_mono (hUr j) (by rintro _ ⟨i, rfl⟩; exact leafLabel_mem (hT j) i))
            (hmoment j)) (hweight j).le
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, hweighted]
        rw [← Finset.sum_add_distrib]
        symm
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [price, average_add, average_mul, C, p]
        ring

end
end KKM.InterpolationTreeClipping.CrossCut

#print axioms KKM.InterpolationTreeClipping.CrossCut.exists_sparse_cuts
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.gateCount_prune_one_per_row
#print axioms KKM.InterpolationTreeClipping.CrossCut.exists_joint_cut_replay
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.gateCount_prune_of_positive_row_mass
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.card_cutReplayIndices_le
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.eval_prune_cutReplay
