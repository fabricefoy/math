import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

namespace InterpolationReverseFlow

open scoped BigOperators

/-- Conservation normalizes either incidence kernel at a positive-load vertex.
Use the full incoming or outgoing edge set before killing any paths. -/
theorem incidence_kernel_sum {E : Type*} (edges : Finset E) (flow : E → ℝ)
    {load : ℝ} (hload : load ≠ 0) (hconserved : ∑ e ∈ edges, flow e = load) :
    (∑ e ∈ edges, flow e / load) = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hconserved, mul_inv_cancel₀ hload]

variable {V E : Type*}

/-- A forward list of labelled edges with the displayed endpoints. -/
def EdgePath (tail head : E → V) : V → List E → V → Prop
  | u, [], v => u = v
  | u, a :: rest, v => tail a = u ∧ EdgePath tail head (head a) rest v

noncomputable def pathWeight (p : E → ℝ) (path : List E) : ℝ :=
  (path.map p).prod

/-- Reverse weights use the same edge labels in the opposite order. The
endpoint factors telescope, including for the empty path. -/
theorem forward_div_load_eq_reverse_div_load (tail head : E → V)
    (load : V → ℝ) (flow : E → ℝ) (hload : ∀ v, 0 < load v)
    {u v : V} {path : List E} (hpath : EdgePath tail head u path v) :
    pathWeight (fun a => flow a / load (tail a)) path / load v =
      pathWeight (fun a => flow a / load (head a)) path.reverse / load u := by
  induction path generalizing u with
  | nil =>
      change u = v at hpath
      subst v
      rfl
  | cons a rest ih =>
      rcases hpath with ⟨rfl, hrest⟩
      have hstep := ih hrest
      simp only [pathWeight, List.reverse_cons, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at *
      rw [mul_div_assoc, hstep]
      field_simp [(hload (tail a)).ne', (hload (head a)).ne']
      ring

/-- The crossing itself is divided out. The reverse path starts at its tail. -/
theorem crossing_div_flow_eq_reverse_div_child (tail head : E → V)
    (load : V → ℝ) (flow : E → ℝ) (hload : ∀ v, 0 < load v)
    {child : V} {pre : List E} {e : E}
    (hpath : EdgePath tail head child pre (tail e)) (he : flow e ≠ 0) :
    (pathWeight (fun a => flow a / load (tail a)) pre *
        (flow e / load (tail e))) / flow e =
      pathWeight (fun a => flow a / load (head a)) pre.reverse / load child := by
  rw [← forward_div_load_eq_reverse_div_load tail head load flow hload hpath]
  field_simp [he, (hload (tail e)).ne']
  ring

/-- An accepted launch weight. A stop at any visit through the crossing tail
kills the launch. For an immediate crossing the last visit index is zero. -/
noncomputable def acceptedWeight (eligible : Prop) (stops : ℕ → Prop)
    (lastVisit : ℕ) (deposit success : ℝ) : ℝ := by
  classical
  exact if eligible ∧ (∀ j ≤ lastVisit, ¬ stops j) then deposit * success else 0

/-- The first launch edge and all continued prefix edges stay before the cut.
The prefix may be empty, in which case the launch child is the crossing tail. -/
def ContinuedPrefix (tail head : E → V) (past : V → Prop)
    (first : E) (pre : List E) (crossing : E) : Prop :=
  past (tail first) ∧ past (head first) ∧
  EdgePath tail head (head first) pre (tail crossing) ∧
  (∀ a ∈ pre, past (tail a) ∧ past (head a))

/-- Finite child-start identity. Each index includes its launch opportunity
and, for continuation, its labelled prefix. Eligibility, pre-crossing stops
and conditional acceptance after the crossing can all depend on the complete
reference history and the launch index. -/
theorem child_start_reverse_flow {R I : Type*} (refs : Finset R)
    (direct continued : R → Finset I) (referenceWeight : R → ℝ)
    (tail head : E → V) (past : V → Prop) (load : V → ℝ) (flow : E → ℝ)
    (first : I → E) (pre : I → List E)
    (eligible : R → I → Prop) (stops : R → I → ℕ → Prop)
    (deposit success : R → I → ℝ) (e : E)
    (hload : ∀ v, 0 < load v) (he : 0 < flow e)
    (_hcrossing : past (tail e) ∧ ¬ past (head e))
    (_hdirect : ∀ r ∈ refs, ∀ i ∈ direct r, first i = e)
    (hcontinued : ∀ r ∈ refs, ∀ i ∈ continued r,
      ContinuedPrefix tail head past (first i) (pre i) e) :
    let immediate (r : R) := ∑ i ∈ direct r,
      acceptedWeight (eligible r i) (stops r i) 0 (deposit r i) (success r i)
    let kept (r : R) (i : I) :=
      acceptedWeight (eligible r i) (stops r i) (pre i).length
        (deposit r i) (success r i)
    (∑ r ∈ refs, referenceWeight r * (immediate r + ∑ i ∈ continued r,
      kept r i * (pathWeight (fun a => flow a / load (tail a)) (pre i) *
        (flow e / load (tail e))))) / flow e =
    ∑ r ∈ refs, referenceWeight r * (immediate r / flow e + ∑ i ∈ continued r,
      kept r i * (pathWeight (fun a => flow a / load (head a)) (pre i).reverse /
        load (head (first i)))) := by
  dsimp only
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc, add_mul]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := crossing_div_flow_eq_reverse_div_child tail head load flow
    hload (hcontinued r hr i hi).2.2.1 he.ne'
  simp only [div_eq_mul_inv, mul_assoc] at h
  rw [h]

/-- For the nominal first choice, the first-edge factor can be moved into
the reverse path while the reference path is moved forward. This is a
pathwise equality and can be multiplied by a joint acceptance weight. -/
theorem rooted_nominal_factor (tail head : E → V)
    (load : V → ℝ) (flow : E → ℝ) (hload : ∀ v, 0 < load v)
    (first : E) {root : V} {reference : List E}
    (hreference : EdgePath tail head (tail first) reference root) :
    pathWeight (fun a => flow a / load (head a)) reference.reverse *
      (flow first / load (tail first)) / load (head first) =
    (pathWeight (fun a => flow a / load (tail a)) reference / load root) *
      (flow first / load (head first)) := by
  rw [forward_div_load_eq_reverse_div_load tail head load flow hload hreference]
  ring



private inductive ForkVertex
  | source | left | right | merge | after | exit

private inductive ForkEdge
  | launchLeft | launchRight | leftMerge | rightMerge | crossing | leftExit | rightExit

private def forkTail : ForkEdge → ForkVertex
  | .launchLeft | .launchRight => .source
  | .leftMerge | .leftExit => .left
  | .rightMerge | .rightExit => .right
  | .crossing => .merge

private def forkHead : ForkEdge → ForkVertex
  | .launchLeft => .left
  | .launchRight => .right
  | .leftMerge | .rightMerge => .merge
  | .crossing => .after
  | .leftExit | .rightExit => .exit

private def forkPast : ForkVertex → Prop
  | .source | .left | .right | .merge => True
  | .after | .exit => False

private noncomputable def forkLoad : ForkVertex → ℝ
  | .source => 1
  | .left => 1 / 4
  | .right => 3 / 4
  | .merge | .after => 3 / 8
  | .exit => 5 / 8

private noncomputable def forkFlow : ForkEdge → ℝ
  | .launchLeft => 1 / 4
  | .launchRight => 3 / 4
  | .leftMerge | .leftExit => 1 / 8
  | .rightMerge => 1 / 4
  | .rightExit => 1 / 2
  | .crossing => 3 / 8

private def forkFirst : Fin 3 → ForkEdge :=
  ![.launchLeft, .launchRight, .crossing]

private def forkPrefix : Fin 3 → List ForkEdge :=
  ![[.leftMerge], [.rightMerge], []]

private noncomputable def forkDeposit (i : Fin 3) : ℝ :=
  if i = 2 then 2 / 5 else 1

private def forkStops (r : Bool) (i : Fin 3) (j : ℕ) : Prop :=
  r = false ∧ i = 1 ∧ j = 0

private noncomputable def forkAccepted (r : Bool) (i : Fin 3) (lastVisit : ℕ) : ℝ :=
  acceptedWeight True (forkStops r i) lastVisit (forkDeposit i) (3 / 5)

private noncomputable def forkContinue (r : Bool) (i : Fin 3) : ℝ :=
  forkAccepted r i (forkPrefix i).length *
    (pathWeight (fun a => forkFlow a / forkLoad (forkTail a)) (forkPrefix i) *
      (forkFlow .crossing / forkLoad (forkTail .crossing)))

/-- The three actual contributions averaged over the two reference histories. -/
theorem asymmetric_fork_assignment_masses :
    ((forkContinue false 0 + forkContinue true 0) / 2 = 3 / 10) ∧
    ((forkContinue false 1 + forkContinue true 1) / 2 = 1 / 10) ∧
    ((forkAccepted false 2 0 + forkAccepted true 2 0) / 2 = 6 / 25) := by
  have stopped : ¬ ∀ j ≤ (1 : ℕ), ¬ j = 0 :=
    fun h => h 0 (by decide) rfl
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [forkContinue, forkAccepted, acceptedWeight, pathWeight, forkPrefix,
    forkFlow, forkTail, forkLoad, forkDeposit, forkStops, stopped, h21, h02, h12]

/-- The right side of the child-start identity, evaluated on the asymmetric
fork. The nominal reverse shares at the rejoin are one third and two thirds. -/
theorem asymmetric_fork_reverse_density :
    (∑ r : Bool, (1 / 2 : ℝ) *
      (forkAccepted r 2 0 / forkFlow .crossing + ∑ i ∈ ({0, 1} : Finset (Fin 3)),
        forkAccepted r i (forkPrefix i).length *
          (pathWeight (fun a => forkFlow a / forkLoad (forkHead a))
            (forkPrefix i).reverse / forkLoad (forkHead (forkFirst i))))) = 128 / 75 := by
  have h := child_start_reverse_flow (Finset.univ : Finset Bool)
    (fun _ => ({2} : Finset (Fin 3))) (fun _ => {0, 1}) (fun _ => 1 / 2)
    forkTail forkHead forkPast forkLoad forkFlow forkFirst forkPrefix
    (fun _ _ => True) forkStops (fun _ i => forkDeposit i) (fun _ _ => 3 / 5)
    ForkEdge.crossing (by intro v; cases v <;> norm_num [forkLoad])
    (by norm_num [forkFlow]) (by simp [forkTail, forkHead, forkPast])
    (by intro r _ i hi; simp only [Finset.mem_singleton] at hi; subst i; rfl)
    (by
      intro r _ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;>
        simp [ContinuedPrefix, forkFirst, forkPrefix, forkPast, forkTail, forkHead, EdgePath])
  change (∑ r : Bool, (1 / 2 : ℝ) *
      ((∑ i ∈ ({2} : Finset (Fin 3)), forkAccepted r i 0) +
        ∑ i ∈ ({0, 1} : Finset (Fin 3)), forkContinue r i)) / forkFlow .crossing = _ at h
  simp only [Finset.sum_singleton] at h
  refine Eq.trans h.symm ?_
  rcases asymmetric_fork_assignment_masses with ⟨hleft, hright, himmediate⟩
  simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (0 : Fin 3) ∉
    ({1} : Finset (Fin 3))), Fintype.sum_bool, forkFlow]
  linarith


/-- Every edge in a graded graph advances the grade by one. -/
theorem grade_eq_add_length (tail head : E → V) (grade : V → ℤ)
    (hgrade : ∀ a, grade (head a) = grade (tail a) + 1)
    {u v : V} {path : List E} (hpath : EdgePath tail head u path v) :
    grade v = grade u + (path.length : ℤ) := by
  induction path generalizing u with
  | nil =>
    change u = v at hpath
    subst v
    simp
  | cons a rest ih =>
    rcases hpath with ⟨rfl, hrest⟩
    simp only [List.length_cons, Nat.cast_succ]
    rw [ih hrest, hgrade]
    ring

/-- Grading forces the reverse lag once the reference length and crossing
tail are fixed. The bound per reference length is paid just once. -/
theorem graded_occupation_le (lengths : Finset ℕ) (lags : ℕ → Finset ℕ)
    (shift : ℤ) (term : ℕ → ℕ → ℝ) (bound : ℕ → ℝ)
    (hlag : ∀ k ∈ lengths, ∀ j ∈ lags k, (j : ℤ) = (k : ℤ) + shift)
    (hbound : ∀ k ∈ lengths, ∀ j ∈ lags k, term k j ≤ bound k)
    (hnonneg : ∀ k ∈ lengths, 0 ≤ bound k) :
    (∑ k ∈ lengths, ∑ j ∈ lags k, term k j) ≤ ∑ k ∈ lengths, bound k := by
  apply Finset.sum_le_sum
  intro k hk
  rcases (lags k).eq_empty_or_nonempty with hempty | ⟨j, hj⟩
  · simpa [hempty] using hnonneg k hk
  · have hone : lags k = {j} := by
      ext i
      rw [Finset.mem_singleton]
      constructor
      · intro hi
        exact_mod_cast (hlag k hk i hi).trans (hlag k hk j hj).symm
      · rintro rfl
        exact hj
    simpa [hone] using hbound k hk j hj

/-- Each congestion band pays for its capacity from a disjoint set of
original edges. The statement applies to dyadic or other positive prices. -/
theorem disjoint_congestion_bands_le {J : Type*} [DecidableEq E]
    (bands : Finset J) (cut : Finset E) (band : J → Finset E)
    (assignment capacity : E → ℝ) (price : J → ℝ)
    (hdisjoint : (bands : Set J).PairwiseDisjoint band)
    (hsub : ∀ j ∈ bands, band j ⊆ cut)
    (hprice : ∀ j ∈ bands, 0 < price j)
    (hcap : ∀ e ∈ cut, 0 ≤ capacity e)
    (hassignment : ∀ j ∈ bands, ∀ e ∈ band j, assignment e ≤ price j * capacity e) :
    (∑ j ∈ bands, (∑ e ∈ band j, assignment e) / price j) ≤
      ∑ e ∈ cut, capacity e := by
  classical
  calc
    _ ≤ ∑ j ∈ bands, ∑ e ∈ band j, capacity e := by
      apply Finset.sum_le_sum
      intro j hj
      apply (div_le_iff₀ (hprice j hj)).2
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun e he => by
        simpa [mul_comm] using hassignment j hj e he
    _ = ∑ e ∈ bands.biUnion band, capacity e := (Finset.sum_biUnion hdisjoint).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he => by
        obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp he
        exact hsub j hj he)
      (fun e he _ => hcap e he)


/-- Keep the fork load in the path identity for a nominal first choice. The
reverse prefix now includes the reversed first edge. -/
theorem nominal_crossing_div_flow_eq_reverse_div_fork (tail head : E → V)
    (load : V → ℝ) (flow : E → ℝ) (hload : ∀ v, 0 < load v)
    {first e : E} {pre : List E} (hpath : EdgePath tail head (head first) pre (tail e))
    (he : flow e ≠ 0) :
    ((flow first / load (tail first)) *
        (pathWeight (fun a => flow a / load (tail a)) pre *
          (flow e / load (tail e)))) / flow e =
      pathWeight (fun a => flow a / load (head a)) (first :: pre).reverse /
        load (tail first) := by
  have hpre : EdgePath tail head (tail first) (first :: pre) (tail e) :=
    ⟨rfl, hpath⟩
  simpa [pathWeight, mul_assoc] using
    crossing_div_flow_eq_reverse_div_child tail head load flow hload hpre he

/-- An immediate nominal crossing has an empty reverse prefix at the fork. -/
theorem immediate_crossing_div_flow_eq_inv_fork (load flow : ℝ) (hflow : flow ≠ 0) :
    (flow / load) / flow = 1 / load := by
  rw [div_right_comm, div_self hflow]

/-- The first L common vertices in a backwards prefix, counted at most once
each. Strict order makes this also the order on the other prefix. -/
def recentCommon {V : Type*} [DecidableEq V] (L : ℕ) (p q : List V) : Finset V :=
  ((p.filter (fun v => decide (v ∈ q))).take L).toFinset

/-- For a fixed pair of reverse paths, thinning and truncating the fork load
bounds the normalized assignment by L/a, with any acceptance in [0,1]. -/
theorem recent_common_occupation_le {V : Type*} [DecidableEq V]
    (p q : List V) (L : ℕ) (load acceptance : V → ℝ) {a : ℝ} (ha : 0 < a)
    (haccept : ∀ v, acceptance v ≤ 1) :
    (∑ v ∈ recentCommon L p q, (if a ≤ load v then acceptance v / load v else 0)) ≤
      (L : ℝ) / a := by
  have hcard : (recentCommon L p q).card ≤ L := by
    exact (List.toFinset_card_le _).trans (by rw [List.length_take]; exact min_le_left ..)
  calc
    _ ≤ ∑ _v ∈ recentCommon L p q, 1 / a := by
      apply Finset.sum_le_sum
      intro v _
      split_ifs with hv
      · exact (div_le_div_of_nonneg_right (haccept v) (ha.trans_le hv).le).trans
          (div_le_div_of_nonneg_left zero_le_one ha hv)
      · positivity
    _ = ((recentCommon L p q).card : ℝ) / a := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) ha.le

/-- Averaging the pathwise cap preserves it under any finite subprobability
law for the two sampled reverse paths. -/
theorem weighted_occupation_le {P : Type*} (paths : Finset P) (mass value : P → ℝ)
    {cap : ℝ} (hcap : 0 ≤ cap) (hmass : ∀ p ∈ paths, 0 ≤ mass p)
    (htotal : ∑ p ∈ paths, mass p ≤ 1) (hvalue : ∀ p ∈ paths, value p ≤ cap) :
    (∑ p ∈ paths, mass p * value p) ≤ cap := by
  calc
    _ ≤ ∑ p ∈ paths, mass p * cap :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hvalue p hp) (hmass p hp)
    _ = (∑ p ∈ paths, mass p) * cap := (Finset.sum_mul ..).symm
    _ ≤ 1 * cap := mul_le_mul_of_nonneg_right htotal hcap
    _ = cap := one_mul _

/-- A last-return decomposition gives a lower survival bound if returns
near the auxiliary terminal time have total weight at most one half.
The return weights and the post-return survival law are explicit inputs. -/
theorem survival_of_last_return {n N : ℕ} (u r : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hanti : Antitone r)
    (hrenew : ∑ i ∈ Finset.range (N + 1), u i * r (N - i) = 1)
    (htail : ∑ i ∈ (Finset.range (N + 1)).filter (fun i => N - i < n), u i ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ (∑ i ∈ Finset.range (N + 1), u i) * r n := by
  have hlast : (∑ i ∈ (Finset.range (N + 1)).filter (fun i => N - i < n),
      u i * r (N - i)) ≤ 1 / 2 := by
    refine le_trans (Finset.sum_le_sum ?_) htail
    intro i _
    simpa using mul_le_mul_of_nonneg_left (hr (N - i)).2 (hu i)
  have hfirst : (∑ i ∈ (Finset.range (N + 1)).filter (fun i => ¬ N - i < n),
      u i * r (N - i)) ≤ (∑ i ∈ Finset.range (N + 1), u i) * r n := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ (Finset.range (N + 1)).filter (fun i => ¬ N - i < n), u i * r n := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hanti (Nat.le_of_not_gt (Finset.mem_filter.mp hi).2))
          (hu i)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hu i) (hr n).1)
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => N - i < n)] at hrenew
  linarith


/-- A reciprocal-load bound can be applied before conditioning on the
crossing or on the two-prefix acceptance event. -/
theorem low_load_indicator_le (a load : ℝ) (ha : 0 ≤ a) (hload : 0 < load) :
    (if load < a then (1 : ℝ) else 0) ≤ a / load := by
  split_ifs with h
  · exact (le_div_iff₀ hload).2 (by simpa using h.le)
  · exact div_nonneg ha hload.le

/-- A return bound C/(i+1) controls the late terms in the last-return identity.
Use N a sufficiently large multiple of n to make this smaller than 1/2. -/
theorem late_return_weight_le {n N : ℕ} (u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i, u i ≤ C / ((i : ℝ) + 1)) :
    (∑ i ∈ (Finset.range (N + 1)).filter (fun i => N - i < n), u i) ≤
      (n : ℝ) * (C / ((N - n : ℕ) + 1 : ℝ)) := by
  let late := (Finset.range (N + 1)).filter (fun i => N - i < n)
  have hcard : late.card ≤ n := by
    rw [← Finset.card_range n]
    apply Finset.card_le_card_of_injOn (fun i => N - i)
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
      change N - i = N - j at hij
      omega
  change (∑ i ∈ late, u i) ≤ _
  calc
    _ ≤ ∑ _i ∈ late, C / ((N - n : ℕ) + 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hilate := (Finset.mem_filter.mp hi).2
      have hni : N - n ≤ i := by omega
      have hden : ((N - n : ℕ) : ℝ) + 1 ≤ (i : ℝ) + 1 :=
        add_le_add_right (by exact_mod_cast hni) 1
      exact (hu i).trans (div_le_div_of_nonneg_left hC (by positivity) hden)
    _ = (late.card : ℝ) * (C / ((N - n : ℕ) + 1 : ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)


/-- The strip-exit subtraction leaves half the proposed survival lower bound
when k is below the chosen scale. -/
theorem strip_loss_le_half_survival {B K k c D β : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hkK : k ≤ K) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    (hscale : D * K ^ (1 + β) ≤ (c / 2) * B ^ 2) :
    c * k ^ (-β) - D * k / B ^ 2 ≥ (c / 2) * k ^ (-β) := by
  have hmono := Real.rpow_le_rpow hk.le hkK (by linarith : 0 ≤ 1 + β)
  have hcut : D * k ^ (1 + β) ≤ (c / 2) * B ^ 2 :=
    (mul_le_mul_of_nonneg_left hmono hD).trans hscale
  have hpow : k ^ (1 + β) = k * k ^ β := by rw [Real.rpow_add hk, Real.rpow_one]
  rw [hpow] at hcut
  have hx := (div_le_div_iff₀ (sq_pos_of_pos hB) (Real.rpow_pos_of_pos hk β)).2
    (show D * k * k ^ β ≤ (c / 2) * B ^ 2 by simpa [mul_assoc] using hcut)
  rw [div_eq_mul_inv (c / 2), ← Real.rpow_neg hk.le] at hx
  linarith

/-- The adaptive-cutoff ratio at K = B^(2/(1+β)) is a positive power
of B precisely below the stated threshold. -/
theorem survival_cutoff_power {B β : ℝ} (hB : 0 < B) (hβ : 0 ≤ β) :
    (B ^ (2 / (1 + β))) ^ (1 - 2 * β) / B = B ^ ((1 - 5 * β) / (1 + β)) := by
  have hk : 0 < 1 + β := by linarith
  calc
    _ = B ^ ((2 / (1 + β)) * (1 - 2 * β)) / B ^ (1 : ℝ) := by
      rw [Real.rpow_one, Real.rpow_mul hB.le]
    _ = _ := by
      rw [← Real.rpow_sub hB]
      congr 1
      field_simp
      ring

theorem survival_cutoff_power_pos {β : ℝ} (hβ : 0 ≤ β) (hsmall : β < 1 / 5) :
    0 < (1 - 5 * β) / (1 + β) := by
  exact div_pos (by linarith) (by linarith)

/-- The radial drift bracket in the principal axis of a diagonal covariance. -/
theorem diagonal_radial_drift {qAlong qAcross α : ℝ}
    (hAlong : 0 < qAlong) (hAcross : qAcross ≤ qAlong / 2) (hα : α < 2 / 5) :
    qAlong + qAcross - (2 - α) * qAlong < 0 := by
  have h := mul_lt_mul_of_pos_right hα hAlong
  linarith

/-- Positive definite diagonal covariance can give a strictly negative drift
bracket at any exponent used by the proposed survival argument. -/
theorem rank_two_radial_drift_obstruction {α : ℝ} (hα : α < 2 / 5) :
    ∃ qAlong qAcross : ℝ, 0 < qAlong ∧ 0 < qAcross ∧
      qAlong + qAcross - (2 - α) * qAlong < 0 :=
  ⟨4, 1, by norm_num, by norm_num, diagonal_radial_drift (by norm_num) (by norm_num) hα⟩

/-- A same-ray fair step strictly loses radial power. This is the local
calculation in a long constant-direction phase, before any boundary hit. -/
theorem collinear_radial_power_decreases {r step α : ℝ}
    (hstep : 0 < step) (hr : step ≤ r) (hα : 0 < α) (hα' : α < 1) :
    ((r - step) ^ α + (r + step) ^ α) / 2 < r ^ α := by
  have hc := Real.strictConcaveOn_rpow hα hα'
  have h := hc.2 (show r - step ∈ Set.Ici (0 : ℝ) by exact sub_nonneg.mpr hr)
    (show r + step ∈ Set.Ici (0 : ℝ) by exact add_nonneg (hstep.le.trans hr) hstep.le)
    (show r - step ≠ r + step by intro heq; linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  have hm : (1 / 2 : ℝ) * (r - step) + 1 / 2 * (r + step) = r := by ring
  rw [hm] at h
  linarith


/-- Merge the heads of two ordered, already capped histories. -/
def scanCommon {W : Type*} [LinearOrder W] (p q : List W) : Option W :=
  match p, q with
  | [], _ | _, [] => none
  | a :: as, b :: bs =>
    if a = b then some a
    else if a < b then scanCommon as (b :: bs) else scanCommon (a :: as) bs
  termination_by p.length + q.length

/-- Advancing the earlier head detects a common vertex at arbitrary visit
indices. Empty remainders cannot contain additional common vertices. -/
theorem scanCommon_isSome_iff {W : Type*} [LinearOrder W] (p q : List W)
    (hp : p.Pairwise (· < ·)) (hq : q.Pairwise (· < ·)) :
    (scanCommon p q).isSome = true ↔ ∃ v, v ∈ p ∧ v ∈ q := by
  cases p with
  | nil => simp [scanCommon]
  | cons a as =>
    cases q with
    | nil => simp [scanCommon]
    | cons b bs =>
      rw [scanCommon]
      split_ifs with hab hlt
      · subst b
        simp
      · rw [scanCommon_isSome_iff as (b :: bs) (List.pairwise_cons.mp hp).2 hq]
        have ha : a ∉ b :: bs := by
          intro ha
          rcases List.mem_cons.mp ha with heq | hm
          · exact hab heq
          · exact (lt_asymm hlt ((List.pairwise_cons.mp hq).1 a hm))
        constructor
        · rintro ⟨v, hv, hqv⟩
          exact ⟨v, List.mem_cons_of_mem _ hv, hqv⟩
        · rintro ⟨v, hv, hqv⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · exact (ha hqv).elim
          · exact ⟨v, hv, hqv⟩
      · rw [scanCommon_isSome_iff (a :: as) bs hp (List.pairwise_cons.mp hq).2]
        have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
        have hb : b ∉ a :: as := by
          intro hb
          rcases List.mem_cons.mp hb with heq | hm
          · exact hab heq.symm
          · exact lt_asymm hba ((List.pairwise_cons.mp hp).1 b hm)
        constructor
        · rintro ⟨v, hv, hqv⟩
          exact ⟨v, hv, List.mem_cons_of_mem _ hqv⟩
        · rintro ⟨v, hv, hqv⟩
          rcases List.mem_cons.mp hqv with rfl | hqv
          · exact (hb hv).elim
          · exact ⟨v, hv, hqv⟩
  termination_by p.length + q.length


/-- Conditional scale success bounds multiply without any independence
assumption. The terms are unconditional masses of nested success events. -/
theorem annular_scale_product (mass : ℕ → ℝ)
    (hstep : ∀ j, mass j / 3 ≤ mass (j + 1)) (n : ℕ) :
    mass 0 * (1 / 3 : ℝ) ^ n ≤ mass n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
        (by simpa [div_eq_mul_inv, one_mul] using hstep n)

/-- The exponent from a one-third scale success at ratio sixteen gives
a survival exponent strictly below one fifth after a square-root cutoff. -/
theorem annular_exponent_lt_two_fifths :
    Real.log 3 / Real.log 16 < (2 / 5 : ℝ) := by
  have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have h := Real.log_lt_log (show (0 : ℝ) < 3 ^ (5 : ℕ) by norm_num)
    (show (3 : ℝ) ^ (5 : ℕ) < 16 ^ (2 : ℕ) by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  apply (div_lt_iff₀ hlog).2
  norm_num at h
  linarith

/-- Convert the product over annuli to a power of the radius multiplier. -/
theorem annular_product_as_power (n : ℕ) :
    (1 / 3 : ℝ) ^ n =
      ((16 : ℝ) ^ n) ^ (-(Real.log 3 / Real.log 16)) := by
  have hp : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hbase : (16 : ℝ) ^ (-(Real.log 3 / Real.log 16)) = 1 / 3 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hmul : Real.log 16 * -(Real.log 3 / Real.log 16) = -Real.log 3 := by
      field_simp
      ring
    rw [hmul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
  rw [← hbase]
  simp only [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), mul_comm]

/-- Rearrangement of the load cutoff and the one-common-vertex cap. -/
theorem adaptive_cutoff_mass_sq_le_strip {S K moment flow : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hmoment : 0 < moment)
    (hcharge : S / 2 ≤ flow / (S / (2 * K * moment))) :
    S ^ 2 ≤ 4 * K * moment * flow := by
  have hcut : 0 < S / (2 * K * moment) := by positivity
  have h := (le_div_iff₀ hcut).1 hcharge
  have hm : 0 < (2 * K * moment) := by positivity
  have hx : (S / 2 * S) / (2 * K * moment) ≤ flow := by
    simpa only [mul_div_assoc] using h
  have hy := (div_le_iff₀ hm).1 hx
  linarith

/-- An unconditional excursion lower estimate forces a strip-flow lower
bound. Loss includes the two concentration errors before charging. -/
theorem annular_excess_sq_le_strip {K p loss S moment flow : ℝ}
    (hK : 0 < K) (hloss : loss ≤ p) (hretained : K * (p - loss) / 4 ≤ S)
    (hcap : S ^ 2 ≤ 4 * K * moment * flow) :
    K * (p - loss) ^ 2 ≤ 64 * moment * flow := by
  have hh : 0 ≤ K * (p - loss) / 4 :=
    div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hloss)) (by norm_num)
  have hs := sq_le_sq' (show -S ≤ K * (p - loss) / 4 by linarith) hretained
  have hmul : K * (K * (p - loss) ^ 2) ≤ K * (64 * moment * flow) := by
    nlinarith only [hs, hcap]
  exact le_of_mul_le_mul_left hmul hK

/-- Optional stopping on a collinear annulus gives a success probability
of 1/17 at ratio sixteen when the endpoints have no overshoot. -/
theorem collinear_annulus_hit_probability {r p : ℝ} (hr : 0 < r)
    (hmean : p * (16 * r) + (1 - p) * (r / 16) = r) :
    p = 1 / 17 := by
  have hzero : r * (p - 1 / 17) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hr.ne')


/-- The earlier head is used at just one live step of the ordered scan. -/
theorem earlier_head_increases {W : Type*} [LinearOrder W] {x y next : W}
    (hxy : x < y) (hstep : x < next) : x < min next y :=
  lt_min hstep hxy

/-- An entrance with one head on each side of the cut at the earlier head
has an actual crossing in the later head's history. -/
theorem entrance_path_crosses (tail head : E → V) [LinearOrder V]
    {start vertex root : V} {path : List E}
    (hpath : EdgePath tail head start path vertex)
    (hstart : start < root) (hend : root ≤ vertex) :
    ∃ e ∈ path, tail e < root ∧ root ≤ head e := by
  induction path generalizing start with
  | nil =>
      change start = vertex at hpath
      subst vertex
      exact (not_lt_of_ge hend hstart).elim
  | cons e rest ih =>
      rcases hpath with ⟨rfl, hrest⟩
      by_cases he : root ≤ head e
      · exact ⟨e, by simp, hstart, he⟩
      · obtain ⟨a, ha, ht, hh⟩ := ih hrest (lt_of_not_ge he)
        exact ⟨a, List.mem_cons_of_mem _ ha, ht, hh⟩

/-- Disjoint continuation marks share the same recent-common-fork budget
even if they record different scales. -/
theorem scale_marks_occupation_le {W J : Type*} [DecidableEq W]
    (p q : List W) (L : ℕ) (load : W → ℝ) (scales : Finset J)
    (mark : J → W → ℝ) {a : ℝ} (ha : 0 < a)
    (hmark : ∀ v, ∑ j ∈ scales, mark j v ≤ 1) :
    (∑ j ∈ scales, ∑ v ∈ recentCommon L p q,
      (if a ≤ load v then mark j v / load v else 0)) ≤ (L : ℝ) / a := by
  rw [Finset.sum_comm]
  have hsum (v : W) :
      (∑ j ∈ scales, (if a ≤ load v then mark j v / load v else 0)) =
        (if a ≤ load v then (∑ j ∈ scales, mark j v) / load v else 0) := by
    by_cases hv : a ≤ load v
    · simp only [hv, if_true, div_eq_mul_inv, Finset.sum_mul]
    · simp [hv]
  simp_rw [hsum]
  exact recent_common_occupation_le p q L load (fun v => ∑ j ∈ scales, mark j v) ha hmark

/-- Logarithms of conditional probabilities telescope to a ratio of
unconditional masses. -/
theorem scale_log_deficit (mass : ℕ → ℝ) (hmass : ∀ n, 0 < mass n) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.log ((1 / 3 : ℝ) / (mass (j + 1) / mass j))) =
      (n : ℝ) * Real.log (1 / 3) - Real.log (mass n / mass 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ,
        Real.log_div (by norm_num) (div_pos (hmass _) (hmass _)).ne',
        Real.log_div (hmass _).ne' (hmass _).ne',
        Real.log_div (hmass _).ne' (hmass _).ne',
        Real.log_div (hmass _).ne' (hmass _).ne']
      ring

/-- The fixed logarithmic margin is an exponential lower bound on total
mass, with exponent strictly better than the one-quarter scale. -/
theorem fixed_deficit_margin_mass {mass : ℕ → ℝ} (hmass : ∀ n, 0 < mass n)
    {n : ℕ} {ε : ℝ}
    (h : (∑ j ∈ Finset.range n, Real.log ((1 / 3 : ℝ) / (mass (j + 1) / mass j))) ≤
      (Real.log (4 / 3) - ε) * (n : ℝ)) :
    Real.exp ((n : ℝ) * (ε - Real.log 4)) ≤ mass n / mass 0 := by
  have hthird : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hfour : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [scale_log_deficit mass hmass, hthird, hfour] at h
  rw [← Real.exp_log (div_pos (hmass _) (hmass _))]
  apply Real.exp_le_exp.mpr
  nlinarith only [h]

/-- Strictly better than one quarter at each scale is consistent with
an overall mass bounded by twice the one-quarter geometric rate. -/
theorem finite_strictness_controls (n : ℕ) :
    let mass (j : ℕ) := (2 - (1 / 2 : ℝ) ^ j) * (1 / 4 : ℝ) ^ j
    0 < mass n ∧ mass n < 4 * mass (n + 1) ∧
      mass (n + 1) ≤ mass n ∧ mass n ≤ 2 * (1 / 4 : ℝ) ^ n := by
  have ht : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hu : (1 / 2 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hs : 0 < (1 / 4 : ℝ) ^ n := by positivity
  dsimp only
  rw [pow_succ (1 / 2 : ℝ), pow_succ (1 / 4 : ℝ)]
  refine ⟨mul_pos (by linarith) hs, ?_, ?_, ?_⟩
  · nlinarith only [mul_pos ht hs]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hs.le, hs]
  · exact mul_le_mul_of_nonneg_right (by linarith) hs.le


/-- The logarithmic loss is at least the failure mass normalized by the
entrance mass. Positivity of the surviving mass makes it finite. -/
theorem normalized_failure_le_log_loss {entrance survive : ℝ}
    (he : 0 < entrance) (hs : 0 < survive) :
    (entrance - survive) / entrance ≤ Real.log (entrance / survive) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs he)
  rw [Real.log_div hs.ne' he.ne'] at h
  rw [sub_div, div_self he.ne', Real.log_div he.ne' hs.ne']
  linarith

/-- The one-record failure charge uses one launch per fork and accounts
for the two possible orientations of the rerooted pair. -/
theorem inward_failure_mass_sq_le_strip {F moment flow : ℝ}
    (hF : 0 < F) (hm : 0 < moment)
    (hcharge : F / 2 ≤ (2 * flow) / (F / (2 * moment))) :
    F ^ 2 ≤ 8 * moment * flow := by
  have h := adaptive_cutoff_mass_sq_le_strip (K := 1) (flow := 2 * flow)
    hF (by norm_num) hm (by simpa only [mul_one] using hcharge)
  linarith only [h, show 4 * 1 * moment * (2 * flow) = 8 * moment * flow by ring]


/-- Optional-stopping endpoint bounds, summed under any entrance law.
The annulus ratio is sixteen and the outward overshoot is at most d. -/
theorem retry_inward_mass_le {r d S F : ℝ} (hr : 0 < r)
    (hstop : r * (S + F) ≤ (16 * r + d) * S + (r / 16) * F) :
    F ≤ (16 + 16 * d / (15 * r)) * S := by
  apply le_of_mul_le_mul_left _ hr
  have he : r * (16 + 16 * d / (15 * r)) = 16 * r + 16 * d / 15 := by
    field_simp [hr.ne']
    ring
  rw [← mul_assoc, he]
  nlinarith only [hstop]

/-- Sum the same per-attempt bound over a finite set of live attempts. -/
theorem sum_retry_inward_mass_le {I : Type*} (attempts : Finset I)
    (outward inward : I → ℝ) (κ : ℝ)
    (h : ∀ i ∈ attempts, inward i ≤ κ * outward i) :
    (∑ i ∈ attempts, inward i) ≤ κ * ∑ i ∈ attempts, outward i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Each reached attempt is partitioned into an outward success, a terminal
inward loss, or a retry. The last term is the still-live mass. -/
theorem retry_mass_balance (live outward lost : ℕ → ℝ)
    (h : ∀ i, live i = outward i + lost i + live (i + 1)) (n : ℕ) :
    live 0 = (∑ i ∈ Finset.range n, (outward i + lost i)) + live n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, h n]

/-- The exact retry ratio gives a lower escape probability when the
outward and terminal-loss masses are compared through inward attempts. -/
theorem retry_escape_ge {S F L κ c : ℝ} (hS : 0 < S) (hL : 0 ≤ L)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hin : F ≤ κ * S) (hloss : L ≤ c * F) :
    1 / (1 + κ * c) ≤ S / (S + L) := by
  have hden : 0 < 1 + κ * c := by positivity
  have hprod := mul_le_mul_of_nonneg_left hin hc
  exact (div_le_div_iff₀ hden (by linarith)).2 (by
    nlinarith only [hloss, hprod])

/-- Any fixed margin below 3/16 survives a sufficiently small overshoot. -/
theorem retry_escape_fixed_margin {S F L δ ε : ℝ} (hS : 0 < S) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : 0 < ε) (hmax : ε ≤ 3 / 16)
    (hin : F ≤ (16 + δ) * S) (hloss : L ≤ (3 / 16 - ε) * F) :
    1 / 4 < 1 / (4 - 15 * ε) ∧ 1 / (4 - 15 * ε) ≤ S / (S + L) := by
  have hden : 0 < 4 - 15 * ε := by linarith
  have hκ : 0 ≤ (16 + δ : ℝ) := by positivity
  have hc : 0 ≤ (3 / 16 - ε : ℝ) := by linarith
  have hsmall : 1 + (16 + δ) * (3 / 16 - ε) ≤ 4 - 15 * ε := by
    nlinarith only [hδε, hε, mul_nonneg hδ hε.le]
  refine ⟨(div_lt_div_iff₀ (by norm_num) hden).2 (by linarith), ?_⟩
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hsmall).trans
    (retry_escape_ge hS hL hκ hc hin hloss)

/-- Conversely, an upper bound on escape forces a lower terminal loss
per inward attempt, independently of the number of retries. -/
theorem retry_loss_lower {S F L κ q : ℝ}
    (hS : 0 < S) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hq : q ≤ 1)
    (hescape : S / (S + L) ≤ q) (hin : F ≤ κ * S) :
    (1 - q) * F ≤ q * κ * L := by
  have hx := (div_le_iff₀ (show 0 < S + L by linarith)).1 hescape
  have h₁ := mul_le_mul_of_nonneg_left hin (sub_nonneg.mpr hq)
  have h₂ : (1 - q) * S ≤ q * L := by nlinarith only [hx]
  have hh := mul_le_mul_of_nonneg_left h₂ hκ
  nlinarith only [h₁, hh]

/-- The measured norm drift during the inner return determines the loss
ratio up to the two endpoint overshoots. -/
theorem inward_return_drift_bounds {r d F L A : ℝ} (hd : 0 ≤ d)
    (hL : 0 ≤ L)
    (hupper : (r / 16 - d) * F + A ≤ (r + d) * (F - L))
    (hlower : r * (F - L) ≤ (r / 16) * F + A) :
    r * ((15 / 16) * F - L) ≤ A ∧
      A ≤ r * ((15 / 16) * F - L) + 2 * d * F := by
  constructor
  · linarith only [hlower]
  · nlinarith only [hupper, mul_nonneg hd hL]

/-- The fair collinear control attains the worst single-attempt ratio and
loses fifteen sixteenths of its inward exits. -/
theorem collinear_repeated_escape {S F L : ℝ} (hS : 0 < S)
    (hF : F = 16 * S) (hL : L = (15 / 16) * F) :
    S / (S + L) = 1 / 16 := by
  rw [hL, hF]
  apply (div_eq_div_iff (by positivity) (by norm_num)).2
  ring

/-- A sufficient aggregate norm-drift estimate, with the exact
overshoot allowance, for the desired terminal-loss margin. -/
theorem inward_return_drift_threshold {r d F L A ε : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d)
    (hupper : (r / 16 - d) * F + A ≤ (r + d) * (F - L))
    (hgain : ((3 / 4 + ε) * r + (29 / 16 + ε) * d) * F ≤ A) :
    L ≤ (3 / 16 - ε) * F := by
  apply le_of_mul_le_mul_left _ (show 0 < r + d by linarith)
  nlinarith only [hupper, hgain]

/-- The collinear inner return starts on the exact r/16 lattice site. -/
theorem collinear_inner_return {r p : ℝ} (hr : 0 < r) (hmean : p * r = r / 16) :
    p = 1 / 16 := by
  apply (mul_left_cancel₀ hr.ne' : r * p = r * (1 / 16 : ℝ) → _)
  rw [mul_comm r p, hmean, div_eq_mul_inv, one_div]


/-- In a live ordered scan, the edge into the later head continues to
straddle the earlier head, or is replaced by the edge just taken. -/
theorem later_incoming_crossing_step {W : Type*} [LinearOrder W] {z x y next : W}
    (hzx : z < x) (hxy : x < y) (hxnext : x < next) (hne : next ≠ y) :
    (z < next ∧ next < y) ∨ (x < y ∧ y < next) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨hzx.trans hxnext, h⟩
  · exact Or.inr ⟨hxy, h⟩

/-- A signed tick mark whose magnitude is at most w uses the joint
recent-common-fork budget at scale w. -/
theorem recent_common_tick_le {W : Type*} [DecidableEq W]
    (p q : List W) (L : ℕ) (load tick : W → ℝ) {a w : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (htick : ∀ v, |tick v| ≤ w) :
    (∑ v ∈ recentCommon L p q, (if a ≤ load v then |tick v| / load v else 0)) ≤
      w * ((L : ℝ) / a) := by
  rcases eq_or_lt_of_le hw with rfl | hw'
  · have hz : ∀ v, |tick v| = 0 := fun v =>
      le_antisymm (htick v) (abs_nonneg _)
    simp [hz]
  · have hb := recent_common_occupation_le p q L load
      (fun v => |tick v| / w) ha
      (fun v => (div_le_one₀ hw').2 (htick v))
    calc
      _ = w * ∑ v ∈ recentCommon L p q,
          (if a ≤ load v then (|tick v| / w) / load v else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        split_ifs
        · rw [← mul_div_assoc, mul_div_cancel₀ _ hw'.ne']
        · simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hw

/-- The zero-drift logarithmic benchmark is a seven-eighths return. -/
theorem log_radius_zero_drift {F L c : ℝ} (hc : 0 < c)
    (h : c * (F - 8 * L) = 0) :
    F - L = (7 / 8 : ℝ) * F := by
  have h' := (mul_eq_zero.mp h).resolve_left hc.ne'
  linarith

/-- A signed log-drift saving of gamma, with half consumed by endpoint
and Taylor errors, gives a fixed margin below the loss threshold. -/
theorem log_radius_loss_margin {F L c D err γ : ℝ} (hF : 0 ≤ F) (hc : 0 < c)
    (herr : err ≤ γ / 2)
    (hbalance : |D - c * (F - 8 * L)| ≤ err * F)
    (hdeficit : -(c / 2 - γ) * F ≤ D) :
    L ≤ (3 / 16 - γ / (16 * c)) * F := by
  have hx := (abs_le.mp hbalance).2
  have hy := mul_le_mul_of_nonneg_right herr hF
  apply le_of_mul_le_mul_left _ hc
  have hcancel : c * (3 / 16 - γ / (16 * c)) = 3 / 16 * c - γ / 16 := by
    field_simp [hc.ne']
    ring
  rw [← mul_assoc, hcancel]
  nlinarith only [hx, hy, hdeficit]

/-- Absolute drift control implies a loss bound with an additive 1/r
error, without dividing by the selected inward-exit mass. -/
theorem log_radius_loss_additive {F L c D err delta : ℝ} (hF : 0 ≤ F) (hc : 0 < c)
    (herr : err ≤ c / 7)
    (hbalance : |D - c * (F - 8 * L)| ≤ err * F)
    (hdeficit : -delta ≤ D) :
    L ≤ F / 7 + delta / (8 * c) := by
  have hx := (abs_le.mp hbalance).2
  have hy := mul_le_mul_of_nonneg_right herr hF
  apply le_of_mul_le_mul_left _ hc
  have hcancel : c * (F / 7 + delta / (8 * c)) = c * F / 7 + delta / 8 := by
    field_simp [hc.ne']
    ring
  rw [hcancel]
  nlinarith only [hx, hy, hdeficit]

/-- The absolute second-order log term is bounded by trace because
the radial quadratic form lies between zero and trace. -/
theorem log_radius_anisotropy_abs_le_trace {trace radial : ℝ}
    (h0 : 0 ≤ radial) (h1 : radial ≤ trace) :
    |trace - 2 * radial| ≤ trace :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- A linear bound on charged ticks, combined with stopped square
energy, gives inverse-radius escape. -/
theorem tick_energy_escape_le {r mass init d ticks C : ℝ} (hr : 0 < r)
    (hticks : ticks ≤ C * r) (henergy : r ^ 2 * mass ≤ init + d ^ 2 * ticks) :
    r * mass ≤ init / r + d ^ 2 * C := by
  have ht := mul_le_mul_of_nonneg_left hticks (sq_nonneg d)
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, mul_div_cancel₀ _ hr.ne']
  nlinarith only [ht, henergy]

/-- Summed conditional trace controls the aggregate Taylor error.
The local third-order factor is supplied by the derivative estimate. -/
theorem stopped_log_remainder_le {r η d F trace rem : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hd : 0 ≤ d)
    (htrace : trace ≤ 4 * r ^ 2 * F)
    (hlocal : |rem| ≤ (20 * d / (η ^ 3 * r ^ 3)) * trace) :
    |rem| ≤ (80 * d / (η ^ 3 * r)) * F := by
  refine hlocal.trans ?_
  have ht : 0 ≤ 20 * d / (η ^ 3 * r ^ 3) := by positivity
  refine (mul_le_mul_of_nonneg_left htrace ht).trans_eq ?_
  field_simp [hr.ne', hη.ne']
  ring


/-- The norm defect bounds the squared perpendicular increment, including
when the new radius is zero. The scalar axial component is relative to
any supporting unit vector at radius zero. -/
theorem weighted_transverse_increment_le {r d next axial perp : ℝ}
    (hrd : 0 < r + d) (hn : next ≤ r + d) (ha : axial ≤ d)
    (hdefect : r + axial ≤ next)
    (hpyth : next ^ 2 = (r + axial) ^ 2 + perp) :
    perp / (r + d) ≤ 2 * (next - r - axial) := by
  have hfactor : perp = (next - r - axial) * (next + r + axial) := by
    nlinarith only [hpyth]
  apply (div_le_iff₀ hrd).2
  rw [hfactor]
  have h : next + r + axial ≤ 2 * (r + d) := by linarith
  have hg : 0 ≤ next - r - axial := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h hg]

/-- A uniform bound on stopped norm drifts implies summability of the
nonnegative expected transverse budget. -/
theorem transverse_budget_summable (energy drift : ℕ → ℝ) (C : ℝ)
    (h0 : ∀ i, 0 ≤ energy i) (hstep : ∀ i, energy i ≤ 2 * drift i)
    (hstop : ∀ n, ∑ i ∈ Finset.range n, drift i ≤ C) :
    Summable energy := by
  apply summable_of_sum_range_le (c := 2 * C) h0
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range n, 2 * drift i := Finset.sum_le_sum fun i _ => hstep i
    _ = 2 * ∑ i ∈ Finset.range n, drift i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hstop n) (by norm_num)

/-- Convert the unnormalized annular bracket estimate to conditional
energy in units of r squared. -/
theorem annular_conditional_transverse_le {r d B h c mass tail : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hd : d ≤ r) (hB : 0 ≤ B)
    (hh : c / r ≤ h) (ht : 0 ≤ tail)
    (hmass : mass ≤ (B * r + d) * tail) :
    mass / h / r ^ 2 ≤ (B + 1) * tail / c := by
  have hp : 0 < h := (div_pos hc hr).trans_le hh
  have hhr : c ≤ h * r := (div_le_iff₀ hr).1 hh
  have h₂ : mass ≤ (B + 1) * r * tail := by
    refine hmass.trans (mul_le_mul_of_nonneg_right ?_ ht)
    linarith
  have hm : 0 ≤ (B + 1) * tail := mul_nonneg (by linarith) ht
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  apply (div_le_iff₀ hp).2
  have hprod := mul_le_mul_of_nonneg_left hhr hm
  have hcanc : c * (((B + 1) * tail / c) * r ^ 2 * h) =
      (B + 1) * tail * (h * r) * r := by
    field_simp [hc.ne']
    ring
  apply le_of_mul_le_mul_left _ hc
  rw [hcanc]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hc.le,
    mul_le_mul_of_nonneg_right hprod hr.le]

/-- Disjoint strip bands with at least c * r occupation per qualifying
entrance force summability of the entrance probabilities conditioned on
reaching scale r, when the reach mass is at least k/r. -/
theorem strip_entrance_prob_summable (prob mass radius occupation : ℕ → ℝ)
    {c k C : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hp : ∀ j, 0 ≤ prob j) (hreach : ∀ j, k ≤ radius j * mass j)
    (hstay : ∀ j, c * (radius j * mass j) * prob j ≤ occupation j)
    (hcap : ∀ n, ∑ j ∈ Finset.range n, occupation j ≤ C) :
    Summable prob := by
  apply summable_of_sum_range_le (c := C / (c * k)) hp
  intro n
  apply (le_div_iff₀ (mul_pos hc hk)).2
  rw [mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (hcap n)
  intro j _
  have hj := mul_le_mul_of_nonneg_left (hreach j) hc.le
  exact (mul_le_mul_of_nonneg_right hj (hp j)).trans (hstay j)

/-- A second-moment lower bound and a fourth-moment upper bound, with
the moment interpolation inequality supplied, give the squared first
absolute moment estimate used for strip residence. -/
theorem stopped_residence_moment_bound {n v C moment1 moment2 moment4 : ℝ}
    (hn : 0 < n) (hv : 0 ≤ v)
    (hlower : v * n ≤ moment2) (hupper : moment4 ≤ C * n ^ 2)
    (hinterp : moment2 ^ 3 ≤ moment1 ^ 2 * moment4) :
    v ^ 3 * n ≤ C * moment1 ^ 2 := by
  have hpower := pow_le_pow_left₀ (mul_nonneg hv hn.le) hlower (3 : ℕ)
  have hup := mul_le_mul_of_nonneg_left hupper (sq_nonneg moment1)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  nlinarith only [hpower, hupper, hinterp, hup]


/-- Separate the bounded part of a nonnegative column flux from its tail. -/
theorem column_truncation_charge {flux mark M : ℝ}
    (hf : 0 ≤ flux) (hb : 0 ≤ mark) (hb1 : mark ≤ 1) (hM : 0 ≤ M) :
    flux * mark ≤ M * mark + (if M < flux then flux else 0) := by
  by_cases h : M < flux
  · simpa only [if_pos h] using
      (mul_le_of_le_one_right hf hb1).trans (le_add_of_nonneg_left (mul_nonneg hM hb))
  · simpa only [if_neg h, add_zero] using mul_le_mul_of_nonneg_right (le_of_not_gt h) hb

/-- A large marked expectation that survives truncation must occur on
both a high-flux column and a root with a non-small mark. -/
theorem column_and_root_tail_charge {flux mark M δ : ℝ}
    (hf : 0 ≤ flux) (hb : 0 ≤ mark) (hb1 : mark ≤ 1)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    flux * mark ≤ M * mark + δ * flux +
      (if M < flux ∧ δ ≤ mark then flux else 0) := by
  by_cases h : M < flux ∧ δ ≤ mark
  · have hh := mul_le_of_le_one_right hf hb1
    simpa only [if_pos h] using hh.trans (le_add_of_nonneg_left (by positivity))
  · simp only [if_neg h, add_zero]
    by_cases hM' : M < flux
    · have hl : mark ≤ δ := le_of_lt (lt_of_not_ge (fun hd => h ⟨hM', hd⟩))
      exact (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hl hf :
        flux * mark ≤ δ * flux).trans (le_add_of_nonneg_left (mul_nonneg hM hb))
    · exact (mul_le_mul_of_nonneg_right (le_of_not_gt hM') hb).trans
        (le_add_of_nonneg_right (mul_nonneg hδ hf))

/-- Swap a finite vertex-mark charge on original crossing edges with the
incoming edge charge on its actual order interval. -/
theorem original_crossing_interval_exchange {W J : Type*}
    (roots : Finset W) (edges : Finset J) (load mark : W → ℝ)
    (flow : J → ℝ) (crosses : W → J → Prop) [∀ o e, Decidable (crosses o e)] :
    (∑ o ∈ roots, load o * mark o *
      ∑ e ∈ edges, if crosses o e then flow e else 0) =
    ∑ e ∈ edges, flow e *
      ∑ o ∈ roots, if crosses o e then load o * mark o else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro o _
  split_ifs <;> ring

/-- The finite detailed-balance step used before cancelling the
reversible path kernel on each graph-distance class. -/
theorem reversible_weighted_transport {W : Type*} (vertices : Finset W)
    (load : W → ℝ) (kernel send : W → W → ℝ)
    (hbal : ∀ x y, load x * kernel x y = load y * kernel y x) :
    (∑ x ∈ vertices, ∑ y ∈ vertices, load x * kernel x y * send x y) =
    ∑ y ∈ vertices, ∑ x ∈ vertices, load y * kernel y x * send x y := by
  rw [Finset.sum_comm]
  simp only [hbal]

/-- A rare root event of probability 1/r carrying r columns of flux r
has normalized marked flux one. Each column has expectation one. -/
theorem rare_root_strip_charge {r : ℝ} (hr : 0 < r) :
    (1 / r) * r = 1 ∧ ((1 / r) * (r * r)) / r = 1 := by
  constructor <;> field_simp [hr.ne']


/-- Actual crossings of the incoming edges that increase the first
coordinate of the lexicographically ordered fair line. -/
theorem lex_line_first_step_crosses (p q : ℤ) :
    ((p < 0 ∨ p = 0 ∧ q < 0) ∧ ¬(p + 1 < 0 ∨ p + 1 = 0 ∧ q < 0)) ↔
      (p = -1 ∧ 0 ≤ q) ∨ (p = 0 ∧ q < 0) := by
  omega

/-- Actual crossings of edges that increase the second coordinate. -/
theorem lex_line_second_step_crosses (p q : ℤ) :
    ((p < 0 ∨ p = 0 ∧ q < 0) ∧ ¬(p < 0 ∨ p = 0 ∧ q + 1 < 0)) ↔
      p = 0 ∧ q = -1 := by
  omega


/-- The stopped first-moment bound pays for discarding late entrances
at a quadratic cap with a sufficiently large coefficient. -/
theorem quadratic_cap_late_mass_le {r C c M hit late mean : ℝ}
    (hr : 0 < r) (hM : 0 < M)
    (hmarkov : (M * r ^ 2) * late ≤ mean) (hmean : mean ≤ C * r)
    (hcoef : 8 * C ≤ M * c) (hhit : c ≤ r * hit) :
    late ≤ hit / 8 := by
  have hpos : 0 < M * r ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  have ha := mul_le_mul_of_nonneg_right hcoef hr.le
  have hb := mul_le_mul_of_nonneg_left hhit (mul_nonneg hM.le hr.le)
  nlinarith only [hmarkov, hmean, ha, hb]

/-- A retained mass of order 1/r and a quadratic live block give the
linear marked-tick lower bound after capping the entrance time. -/
theorem capped_angular_tick_charge {r c θ hit late other selected ticks charge : ℝ}
    (hr : 0 < r) (hθ : 0 ≤ θ) (hhit : c ≤ r * hit)
    (hlate : late ≤ hit / 8) (hother : other ≤ 3 * hit / 8)
    (hselected : hit - late - other ≤ selected) (hsel : 0 ≤ selected)
    (hticks : θ * r ^ 2 ≤ ticks) (hcharge : ticks * selected ≤ charge) :
    (c * θ / 2) * r ≤ charge := by
  have hh : hit / 2 ≤ selected := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg hθ (sq_nonneg r))
  have h₂ := mul_le_mul_of_nonneg_right hticks hsel
  have h₃ := mul_le_mul_of_nonneg_left hhit (mul_nonneg hθ hr.le)
  nlinarith only [h₁, h₂, h₃, hcharge]

/-- The later head's last edge is the crossing edge, so the reverse
prefixes from the earlier head and the crossing tail fit the tick cap. -/
theorem crossing_prefixes_fit_cap {k j N : ℕ} (h : k + (j + 1) ≤ N) :
    k ≤ N ∧ j ≤ N := by omega

/-- A pair of live prefixes from a unique common fork retains that fork
when scanned backward with one recent common vertex. -/
theorem recentCommon_of_unique {W : Type*} [DecidableEq W] (p q : List W)
    {f : W} (hp : f ∈ p) (hq : f ∈ q)
    (hunique : ∀ v, v ∈ p → v ∈ q → v = f) :
    recentCommon 1 p q = {f} := by
  have hf : f ∈ p.filter (fun v => decide (v ∈ q)) := by simp [hp, hq]
  unfold recentCommon
  cases h : p.filter (fun v => decide (v ∈ q)) with
  | nil =>
      rw [h] at hf
      simp at hf
  | cons v rest =>
      have hv : v ∈ p.filter (fun v => decide (v ∈ q)) := by simp [h]
      have hv' : v ∈ p ∧ v ∈ q := by simpa using hv
      simp [hunique v hv'.1 hv'.2]

/-- The bad future block costs b only on reverse prefix pairs with a
qualifying fork. Taking expectations preserves their overlap factor. -/
theorem reverse_overlap_mark_charge {P : Type*} (pairs : Finset P)
    (mass load mark : P → ℝ) (eligible : P → Prop) [DecidablePred eligible]
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hmass : ∀ p ∈ pairs, 0 ≤ mass p)
    (hload : ∀ p ∈ pairs, eligible p → a ≤ load p)
    (hmark : ∀ p ∈ pairs, eligible p → mark p ≤ b) :
    (∑ p ∈ pairs, mass p * (if eligible p then mark p / load p else 0)) ≤
      (b / a) * ∑ p ∈ pairs, (if eligible p then mass p else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with he
  · rw [mul_comm (b / a)]
    apply mul_le_mul_of_nonneg_left _ (hmass p hp)
    exact (div_le_div_of_nonneg_right (hmark p hp he) (ha.trans_le (hload p hp he)).le).trans
      (div_le_div_of_nonneg_left hb ha (hload p hp he))
  · simp

/-- A fixed overlap threshold may be imposed at the cost of its
threshold times the total original flux. -/
theorem small_overlap_charge {flow bad overlap η : ℝ}
    (hf : 0 ≤ flow) (hb1 : bad ≤ 1)
    (hw : 0 ≤ overlap) (hw1 : overlap ≤ 1) (hη : 0 ≤ η) :
    flow * bad * overlap ≤ η * flow + (if η ≤ overlap then flow else 0) := by
  have hh : flow * bad * overlap ≤ flow * overlap :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hf hb1) hw
  split_ifs with he
  · exact hh.trans ((mul_le_of_le_one_right hf hw1).trans (le_add_of_nonneg_left (by positivity)))
  · simpa [mul_comm] using hh.trans (mul_le_mul_of_nonneg_left (le_of_not_ge he) hf)

/-- In the collinear return control, the upper endpoint mean gives
at least one half lower hits. Losing at most a quarter to the horizon
still leaves a fixed overlap probability. -/
theorem collinear_overlap_with_cap {s start p late : ℝ} (hs : 0 < s)
    (hstart : start ≤ s) (hmean : (1 - p) * (2 * s) = start)
    (hlate : late ≤ 1 / 4) : 1 / 4 ≤ p - late := by
  have hp : 1 / 2 ≤ p := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith only [hstart, hmean]
  linarith


/-- A finite list of possible common forks bounds the overlap charge by
their loads once original first crossings have been summed for each fork. -/
theorem finite_overlap_fork_budget {J W : Type*} (edges : Finset J) (forks : Finset W)
    (flow overlap : J → ℝ) (load : W → ℝ) (traffic : W → J → ℝ)
    (hdom : ∀ e ∈ edges, flow e * overlap e ≤ ∑ f ∈ forks, traffic f e)
    (hrow : ∀ f ∈ forks, ∑ e ∈ edges, traffic f e ≤ load f) :
    (∑ e ∈ edges, flow e * overlap e) ≤ ∑ f ∈ forks, load f := by
  calc
    _ ≤ ∑ e ∈ edges, ∑ f ∈ forks, traffic f e := Finset.sum_le_sum hdom
    _ = ∑ f ∈ forks, ∑ e ∈ edges, traffic f e := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hrow


/-- Early ticks of a balanced block leave a full block on each path. -/
theorem balanced_prefix_retains_both {left right i j m : ℕ}
    (hleft : 2 * m ≤ left) (hright : 2 * m ≤ right) (hearly : i + j ≤ m) :
    m ≤ left - i ∧ m ≤ right - j := by omega

/-- A subwindow with at least `2 * m` ticks and at most `m` minority
advances contains at least `m` consecutive steps of the majority path. -/
theorem asymmetric_window_retains_fast_block {fast slow m : ℕ}
    (hwindow : 2 * m ≤ fast + slow) (hminority : slow ≤ m) :
    m ≤ fast := by omega

/-- Each fast run contributes at most `limit` ticks before the waiting
edge has age `limit`, counting every tick in every run. -/
theorem initial_wait_ticks_le {I : Type*} (runs : Finset I)
    (length : I → ℕ) (limit : ℕ) :
    (∑ i ∈ runs, min limit (length i)) ≤ limit * runs.card := by
  calc
    _ ≤ ∑ _i ∈ runs, limit := Finset.sum_le_sum (fun i _ => min_le_left _ _)
    _ = _ := by simp [Nat.mul_comm]

/-- A fixed transverse direction bounds both subblocks by the same total
bracket. The two subblocks need not be adjacent in pair time. -/
theorem common_axis_subblock_bounds {I : Type*} (whole first second : Finset I)
    (q : I → ℝ) (hnonneg : ∀ i ∈ whole, 0 ≤ q i)
    (hfirst : first ⊆ whole) (hsecond : second ⊆ whole) :
    ((∑ i ∈ first, q i) ≤ ∑ i ∈ whole, q i) ∧
      ((∑ i ∈ second, q i) ≤ ∑ i ∈ whole, q i) := by
  exact ⟨Finset.sum_le_sum_of_subset_of_nonneg hfirst (fun i hi _ => hnonneg i hi),
    Finset.sum_le_sum_of_subset_of_nonneg hsecond (fun i hi _ => hnonneg i hi)⟩

/-- Given fixed prefixes, any acceptance mark bounded by both individual
flags is charged to the product of the nominal future probabilities. -/
theorem nominal_joint_mark_le_product {I J : Type*} (is : Finset I) (js : Finset J)
    (μ : I → ℝ) (ν : J → ℝ) (left : I → ℝ) (right : J → ℝ)
    (mark : I → J → ℝ)
    (hμ : ∀ i ∈ is, 0 ≤ μ i) (hν : ∀ j ∈ js, 0 ≤ ν j)
    (hmark : ∀ i ∈ is, ∀ j ∈ js, mark i j ≤ left i * right j) :
    (∑ i ∈ is, ∑ j ∈ js, μ i * ν j * mark i j) ≤
      (∑ i ∈ is, μ i * left i) * (∑ j ∈ js, ν j * right j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    μ i * ν j * mark i j ≤ μ i * ν j * (left i * right j) :=
      mul_le_mul_of_nonneg_left (hmark i hi j hj) (mul_nonneg (hμ i hi) (hν j hj))
    _ = (μ i * left i) * (ν j * right j) := by ring

/-- The product must remain inside the reverse prefix sum, since the
direction and the two conditional probabilities can depend on the prefix. -/
theorem reverse_overlap_joint_mark_charge {P : Type*} (pairs : Finset P)
    (mass load left right mark : P → ℝ) (eligible : P → Prop) [DecidablePred eligible]
    {a : ℝ} (ha : 0 < a)
    (hmass : ∀ p ∈ pairs, 0 ≤ mass p)
    (hload : ∀ p ∈ pairs, eligible p → a ≤ load p)
    (hprod : ∀ p ∈ pairs, eligible p → 0 ≤ left p * right p)
    (hmark : ∀ p ∈ pairs, eligible p → mark p ≤ left p * right p) :
    (∑ p ∈ pairs, mass p * (if eligible p then mark p / load p else 0)) ≤
      (1 / a) * ∑ p ∈ pairs, (if eligible p then mass p * (left p * right p) else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with he
  · calc
      _ ≤ mass p * ((left p * right p) / a) :=
        mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right (hmark p hp he) (ha.trans_le (hload p hp he)).le).trans
            (div_le_div_of_nonneg_left (hprod p hp he) ha (hload p hp he)))
          (hmass p hp)
      _ = _ := by ring
  · simp

/-- Unit grading is a sufficient extra condition for balanced advancement. -/
theorem unit_grade_ordered_step {left right : ℤ}
    (hgap : |left - right| ≤ 1) (horder : left ≤ right) :
    |(left + 1) - right| ≤ 1 := by
  rw [abs_le] at *
  omega


/-- With a bounded order-compatible clock increment, advancing the earlier
head preserves the same bound on the gap between the two heads. -/
theorem ordered_clock_step {left right step Λ : ℝ}
    (hgap : |left - right| ≤ Λ) (horder : left ≤ right)
    (hstep : 0 ≤ step) (hmax : step ≤ Λ) :
    |(left + step) - right| ≤ Λ := by
  rw [abs_le] at *
  constructor <;> linarith

/-- A positive lower clock increment rules out a vanishing share of advances.
For the other share, exchange the two heads. -/
theorem clock_block_advance_lower {left₀ right₀ left₁ right₁ l k lo Λ : ℝ}
    (hstart : |left₀ - right₀| ≤ Λ) (hend : |left₁ - right₁| ≤ Λ)
    (hleft : lo * l ≤ left₁ - left₀) (hright : right₁ - right₀ ≤ Λ * k) :
    lo * (l + k) - 2 * Λ ≤ (lo + Λ) * k := by
  rw [abs_le] at hstart hend
  rcases hstart with ⟨hstart, _⟩
  rcases hend with ⟨_, hend⟩
  nlinarith only [hstart, hend, hleft, hright]

private noncomputable def splitOrderAction (b : Bool) (x : ℝ) : ℝ :=
  if b then x / 4 + 3 / 4 else x / 4 + 1 / 4

private noncomputable def positiveAction : List Bool → ℝ
  | [] => 0
  | b :: rest => splitOrderAction b (positiveAction rest)

private theorem positiveAction_mem (w : List Bool) :
    0 ≤ positiveAction w ∧ positiveAction w ≤ 1 := by
  induction w with
  | nil => simp [positiveAction]
  | cons b w ih =>
    obtain ⟨hlo, hhi⟩ := ih
    cases b <;> simp only [positiveAction, splitOrderAction, Bool.false_eq_true,
      ↓reduceIte] <;> constructor <;> linarith

/-- One whole descendant branch stays earlier than the other branch's first
head in the affine order control. This checks just the score inequality. -/
theorem affine_order_one_branch_waits (w : List Bool) :
    positiveAction (false :: w) < positiveAction [true] := by
  have h := (positiveAction_mem w).2
  simp [positiveAction, splitOrderAction]
  linarith

/-- In the same control, inverse powers of the word (ab) produce
distinct original crossing edges in the fixed strip. These are their
tail and head score inequalities. -/
theorem affine_order_cut_scores {scale : ℝ} (hscale : 1 < scale) :
    scale * (0 - 7 / 15) + 7 / 15 < 0 ∧
      0 < scale * (3 / 4 - 7 / 15) + 7 / 15 := by
  constructor <;> linarith


/-- An injective reverse path with recurrent positive-load returns to a
column exits any interval having finite total load in that column. -/
theorem recurrent_path_exits_finite_column {W : Type*} (path : ℕ → W)
    (inside column : W → Prop) (load : W → ℝ) {a C : ℝ}
    (ha : 0 < a) (hinj : Function.Injective path)
    (hreturns : ∀ n, ∃ j ≥ n, column (path j) ∧ a ≤ load (path j))
    (hfinite : ∀ s : Finset W, (∀ v ∈ s, inside v ∧ column v) →
      (∑ v ∈ s, load v) ≤ C) :
    ∃ n, ¬ inside (path n) := by
  classical
  by_contra! hstay
  let good : Set ℕ := {n | column (path n) ∧ a ≤ load (path n)}
  have hinf : good.Infinite := by
    intro hfin
    obtain ⟨top, htop⟩ := hfin.bddAbove
    obtain ⟨j, hj, hc, hload⟩ := hreturns (top + 1)
    have hbound : j ≤ top := htop (show j ∈ good from ⟨hc, hload⟩)
    omega
  obtain ⟨N, hN⟩ := exists_nat_gt (C / a)
  obtain ⟨s, hgood, hcard⟩ := hinf.exists_subset_card_eq N
  let t := s.map ⟨path, hinj⟩
  have hcol : ∀ v ∈ t, inside v ∧ column v := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨hstay n, (hgood hn).1⟩
  have hmin : ∀ v ∈ t, a ≤ load v := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hv
    exact (hgood hn).2
  have hbudget : a * (N : ℝ) ≤ C := by
    calc
      _ = ∑ _v ∈ t, a := by simp [t, hcard, mul_comm]
      _ ≤ ∑ v ∈ t, load v := Finset.sum_le_sum hmin
      _ ≤ C := hfinite t hcol
  exact (not_lt_of_ge hbudget) (by simpa [mul_comm] using (div_lt_iff₀ ha).mp hN)

/-- A reverse residence mark depends on the original edge as well as the root.
Exchanging finite sums keeps the edge and the full mark. -/
theorem original_crossing_residence_exchange {W J : Type*}
    (roots : Finset W) (edges : Finset J) (load : W → ℝ)
    (flow : J → ℝ) (mark : W → J → ℝ)
    (crosses : W → J → Prop) [∀ v e, Decidable (crosses v e)] :
    (∑ v ∈ roots, ∑ e ∈ edges,
      if crosses v e then load v * (flow e * mark v e) else 0) =
    ∑ e ∈ edges, flow e *
      ∑ v ∈ roots, (if crosses v e then load v * mark v e else 0) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

/-- Disintegration into exact columns keeps every root-edge charge. -/
theorem residence_exact_column_sum {W J : Type*}
    (roots : Finset W) (edges : Finset J) (offsets : Finset ℤ)
    (offset : W → J → ℤ) (charge : W → J → ℝ) :
    (∑ v ∈ roots, ∑ e ∈ edges, if offset v e ∈ offsets then charge v e else 0) =
      ∑ k ∈ offsets, ∑ v ∈ roots, ∑ e ∈ edges,
        if offset v e = k then charge v e else 0 := by
  classical
  calc
    _ = ∑ v ∈ roots, ∑ e ∈ edges, ∑ k ∈ offsets,
        if offset v e = k then charge v e else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro e _
      simp [eq_comm]
    _ = ∑ v ∈ roots, ∑ k ∈ offsets, ∑ e ∈ edges,
        if offset v e = k then charge v e else 0 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- The bad offsets near finitely many renewal levels are charged at most once
per offset, even if their neighborhoods overlap. -/
theorem offsets_near_renewal_levels (levels : Finset ℕ) (limit radius : ℕ) :
    ((Finset.range (radius + 1)).filter
        (fun k => ∃ j ∈ levels, j ≤ k ∧ k ≤ j + limit)).card ≤
      levels.card * (limit + 1) := by
  let neighborhoods := fun j : ℕ => (Finset.range (limit + 1)).image (fun d => j + d)
  apply le_trans (Finset.card_le_card (t := levels.biUnion neighborhoods) ?_)
  · apply Finset.card_biUnion_le_card_mul
    intro j _
    exact Finset.card_image_le.trans (by simp)
  · intro k hk
    obtain ⟨j, hj, hjk, hkl⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr
      ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩⟩

/-- In the additive order control the first-coordinate edge at offset
`k` crosses zero if `k` lies deep in a renewal gap. Its tail score lies
below every score at least `-limit`. -/
theorem renewal_order_crossing {W Wnext k limit : ℤ}
    (hleft : W + limit + 2 ≤ k) (hright : k < Wnext) :
    W + 1 - k < -limit ∧ 0 < Wnext - k := by
  constructor <;> omega

/-- At most one first-coordinate edge with a specified head offset can
cross the cut when the renewal intervals are disjoint. -/
theorem renewal_order_crossing_unique {second nextFirst k : ℤ}
    (hdisjoint : nextFirst ≤ second)
    (hfirst : k ≤ nextFirst) (hsecond : second + 1 ≤ k) : False := by omega

/-- Synchronizing at the tail grade puts the lazy difference in `[0,d]`.
The two capped prefixes, plus the original crossing edge, fit the joint cap. -/
theorem renewal_order_overlap_cap {p d v steps B : ℕ}
    (hpd : p ≤ d) (hv : v ≤ d - p) (hsteps : steps ≤ 8 * d ^ 2) (hd : d ≤ B) :
    p + v ≤ d ∧ (d - p + steps) + (steps + 1) ≤ 18 * B ^ 2 + 1 := by
  have hsq : d ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hd 2
  constructor
  · omega
  · have hlin : d ≤ B ^ 2 := by
      calc
        d ≤ d ^ 2 := by cases d <;> simp [pow_two]
        _ ≤ _ := hsq
    omega


/-- Charging the two ends, all slow ticks and the young waiting ticks
still leaves a fixed fraction of a sufficiently asymmetric block. -/
theorem two_sided_asymmetric_count {n m slow limit discarded retained : ℕ}
    (hends : 8 * m ≤ n)
    (hslow : 16 * ((limit + 1) * slow) ≤ n)
    (hlimit : 16 * limit ≤ n)
    (hdiscard : discarded ≤ 2 * m + (limit + 1) * slow + limit)
    (hcount : n ≤ discarded + retained) :
    n ≤ 2 * retained := by omega

/-- A past test is part of prefix eligibility. The nominal forward mark
is then charged on the same prefix and divided by its own fork load. -/
theorem reverse_overlap_past_forward_charge {I : Type*} (prefixes : Finset I)
    (mass load forward accept : I → ℝ)
    (eligible past : I → Prop) [DecidablePred eligible] [DecidablePred past]
    {a : ℝ} (ha : 0 < a)
    (hmass : ∀ i ∈ prefixes, 0 ≤ mass i)
    (hload : ∀ i ∈ prefixes, eligible i → a ≤ load i)
    (hforward : ∀ i ∈ prefixes, 0 ≤ forward i)
    (haccept : ∀ i ∈ prefixes, eligible i → accept i ≤ (if past i then forward i else 0)) :
    (∑ i ∈ prefixes, mass i * (if eligible i then accept i / load i else 0)) ≤
      (1 / a) * ∑ i ∈ prefixes, (if eligible i ∧ past i then mass i * forward i else 0) := by
  have product_charge := reverse_overlap_joint_mark_charge prefixes mass load
    (fun i => if past i then 1 else 0) forward accept eligible ha hmass hload
    (fun i hi _ => by
      by_cases hp : past i <;> simp [hp, hforward i hi])
    (fun i hi he => by
      by_cases hp : past i <;> simpa [hp] using haccept i hi he)
  apply product_charge.trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : eligible i <;> by_cases hp : past i <;> simp [he, hp]

/-- The martingale probabilities split a binary chord into two branches
with the same ordinate per unit horizontal displacement. -/
theorem split_common_secant {a b p plusY minusY : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p * (a + b) = b)
    (hmean : p * plusY + (1 - p) * minusY = 0) :
    plusY / a = minusY / (-b) := by
  have hp' : (1 - p) * (a + b) = a := by nlinarith only [hp]
  have h := congrArg (fun x : ℝ => (a + b) * x) hmean
  simp only [mul_zero] at h
  rw [mul_add, show (a + b) * (p * plusY) = p * (a + b) * plusY by ring,
    show (a + b) * ((1 - p) * minusY) = (1 - p) * (a + b) * minusY by ring,
    hp, hp'] at h
  apply (div_eq_div_iff ha.ne' (neg_ne_zero.mpr hb.ne')).mpr
  nlinarith only [h]

/-- Compare the actual mixed two-step routes. Projecting away the
entrance secant removes the horizontal failure to close. The remaining
correction measures changes in the actual child stencils. -/
theorem weighted_mixed_diamond (a b bPlus aMinus s sPlus sMinus : ℝ) :
    ((a + b) * s - bPlus * sPlus - aMinus * sMinus) -
      s * (a + b - bPlus - aMinus) =
      b * (s - sPlus) + a * (s - sMinus) +
        (bPlus - b) * (s - sPlus) + (aMinus - a) * (s - sMinus) := by ring

/-- At unchanged cross lengths and fair unit steps the vertical
commutator equals twice the actual slope drift. -/
theorem fair_mixed_diamond (s sPlus sMinus : ℝ) :
    (s - sPlus) + (s - sMinus) = 2 * (s - (sPlus + sMinus) / 2) := by ring

/-- Stationary cancellation of the second moment gives the Dirichlet
identity for weighted binary transitions. This is its pointwise part. -/
theorem weighted_slope_energy (p s sPlus sMinus : ℝ) :
    p * (sPlus - s) ^ 2 + (1 - p) * (sMinus - s) ^ 2 =
      p * sPlus ^ 2 + (1 - p) * sMinus ^ 2 - s ^ 2 +
        2 * s * (s - (p * sPlus + (1 - p) * sMinus)) := by ring

/-- In an aligned forward block, measuring both child directions can
only create a positive conditional-count excess when few selected
children visibly leave the aligned set. -/
theorem aligned_child_count_excess {m eps ζ γ ρ badParents actualBad condMean : ℝ}
    (hζ : 0 < ζ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m)
    (hparents : γ * m ≤ badParents) (hcond : ρ * badParents ≤ condMean)
    (halign : actualBad * ζ ^ 2 ≤ eps * m)
    (heps : 2 * eps ≤ ρ * γ * ζ ^ 2) :
    ρ * γ * m / 2 ≤ condMean - actualBad := by
  have hobs : actualBad ≤ ρ * γ * m / 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hζ)
    have h := mul_le_mul_of_nonneg_right heps hm
    nlinarith only [h, halign]
  have hbad := mul_le_mul_of_nonneg_left hparents hρ
  linarith

/-- When the center and both children are close to the same direction,
the projected mixed-route defect is small even with changed lengths. -/
theorem aligned_projected_diamond_le {bPlus aMinus z zPlus zMinus δ : ℝ}
    (hb : 0 ≤ bPlus) (ha : 0 ≤ aMinus) (hb' : bPlus ≤ 2) (ha' : aMinus ≤ 2)
    (hz : |z| ≤ δ) (hp : |zPlus| ≤ δ) (hm : |zMinus| ≤ δ) :
    |bPlus * (z - zPlus) + aMinus * (z - zMinus)| ≤ 8 * δ := by
  have hpair (x : ℝ) (hx : |x| ≤ δ) : |z - x| ≤ 2 * δ :=
    (abs_sub_le z 0 x).trans (by simpa [abs_sub_comm, two_mul] using add_le_add hz hx)
  calc
    _ ≤ |bPlus * (z - zPlus)| + |aMinus * (z - zMinus)| := abs_add_le _ _
    _ ≤ 2 * (2 * δ) + 2 * (2 * δ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ha]
      exact add_le_add
        (mul_le_mul hb' (hpair zPlus hp) (abs_nonneg _) (by norm_num))
        (mul_le_mul ha' (hpair zMinus hm) (abs_nonneg _) (by norm_num))
    _ = _ := by ring


/-- Trim both ends of each fast run, the covariance windows, and the
slow ticks. The remaining count is linear when the minority is small. -/
theorem two_ended_cone_trim {n m slow K lost kept : ℕ}
    (hm : 8 * m ≤ n) (hK : 32 * K ≤ n)
    (hs : 16 * ((2 * K + 1) * slow) ≤ n)
    (hlost : lost ≤ 2 * m + (2 * K + 1) * slow + 2 * K)
    (hkept : n ≤ lost + kept) :
    n ≤ 2 * kept := by omega

/-- Every prescribed word of length at most K has the uniform lower
probability supplied by the nominal binary kernel. -/
theorem cone_word_probability (probabilities : List ℝ) {K : ℕ}
    (hlen : probabilities.length ≤ K)
    (hprob : ∀ p ∈ probabilities, (1 / 3 : ℝ) ≤ p) :
    (1 / 3 : ℝ) ^ K ≤ probabilities.prod := by
  have lower (s : List ℝ) (hs : ∀ p ∈ s, (1 / 3 : ℝ) ≤ p) :
      (1 / 3 : ℝ) ^ s.length ≤ s.prod := by
    induction s with
    | nil => simp
    | cons p s ih =>
      rw [List.prod_cons, List.length_cons, pow_succ, mul_comm]
      exact mul_le_mul (hs p (by simp)) (ih fun q hq => hs q (by simp [hq]))
        (by positivity) (by linarith [hs p (by simp)])
  exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 3 : ℝ))
    (by norm_num : (1 / 3 : ℝ) ≤ 1) hlen).trans (lower probabilities hprob)

/-- The hazard count minus the sampled hit count forces a large
martingale deficit if many cones fail and few failures are sampled. -/
theorem cone_hazard_excess {ρ n γ cones sampled compensate : ℝ}
    (hρ : 0 ≤ ρ) (hcones : γ * n ≤ cones) (hhazard : ρ * cones ≤ compensate)
    (hsample : sampled ≤ ρ * γ * n / 2) :
    ρ * γ * n / 2 ≤ compensate - sampled := by
  linarith [mul_le_mul_of_nonneg_left hcones hρ]

/-- A detour's forward weight with its source load is the corresponding
reverse weight with the capacity of its actual crossing edge. -/
theorem conserved_detour_crossing (tail head : E → V)
    (load : V → ℝ) (flow : E → ℝ) (hload : ∀ v, 0 < load v)
    {source : V} {pre : List E} {e : E}
    (hpath : EdgePath tail head source pre (tail e)) (he : flow e ≠ 0) :
    load source * (pathWeight (fun a => flow a / load (tail a)) pre *
        (flow e / load (tail e))) =
      flow e * pathWeight (fun a => flow a / load (head a)) pre.reverse := by
  have h := crossing_div_flow_eq_reverse_div_child tail head load flow hload hpath he
  calc
    _ = (flow e * load source) *
        ((pathWeight (fun a => flow a / load (tail a)) pre *
          (flow e / load (tail e))) / flow e) := by
      field_simp [he, (hload (tail e)).ne']
      ring
    _ = _ := by
      rw [h]
      field_simp [(hload source).ne']
      ring

/-- Disjoint stopped reverse outcomes pay for detours to one crossing.
The source is the first reference gate found in reverse; a mark may
discard part of each outcome but cannot spend it twice. -/
theorem detours_first_reference_budget {P W : Type*} [DecidableEq W]
    (paths : Finset P) (sources : Finset W) (first : P → W)
    (prob mark : P → ℝ) {capacity : ℝ} (hcap : 0 ≤ capacity)
    (hp : ∀ path ∈ paths, 0 ≤ prob path)
    (hmark : ∀ path ∈ paths, mark path ≤ 1)
    (hprob : ∑ path ∈ paths, prob path ≤ 1) :
    (∑ source ∈ sources, ∑ path ∈ paths, (if first path = source then
      capacity * prob path * mark path else 0)) ≤ capacity := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ path ∈ paths, capacity * prob path := by
      apply Finset.sum_le_sum
      intro path hp'
      by_cases h : first path ∈ sources
      · simpa [eq_comm, h] using mul_le_mul_of_nonneg_left (hmark path hp')
          (mul_nonneg hcap (hp path hp'))
      · simp [eq_comm, h, mul_nonneg hcap (hp path hp')]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left hprob hcap

/-- At a column return two opposite mixed routes have different ordinates
when the two layer slopes are opposite and nonzero. Swapping the next
pair brings both to the same horizontal and ordinate coordinates. -/
theorem opposite_detours_remerge {a : ℝ} (ha : a ≠ 0) :
    a - (-a) ≠ -a + (-a) ∧
      (a - (-a)) + (-a + (-a)) = (-a + (-a)) + (a - (-a)) := by
  constructor
  · intro h
    apply ha
    linarith
  · ring

/-- A positive transition in a load convolution carries the maximum
whenever its input and output are both bounded by that maximum. -/
theorem load_convolution_maximum {p value maximum remainder : ℝ}
    (hp : 0 < p) (hvalue : value ≤ maximum)
    (hmean : maximum = p * value + remainder)
    (hrest : remainder ≤ (1 - p) * maximum) : value = maximum := by
  apply le_antisymm hvalue
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hmean, hrest]


/-- The capped merge scan detects any gate common to the two prefixes
at exactly the sum of its two visit indices, even after previous rejoins. -/
theorem capped_scan_detects_common {W : Type*} [LinearOrder W]
    (left right : ℕ → W) (iCount jCount : ℕ → ℕ) (cap : ℕ)
    (hl : StrictMono left) (hr : StrictMono right)
    (hinit : iCount 0 = 0 ∧ jCount 0 = 0)
    (hsum : ∀ t ≤ 2 * cap, iCount t + jCount t = t)
    (hstep : ∀ t < 2 * cap,
      (iCount (t + 1) = iCount t + 1 ∧ jCount (t + 1) = jCount t ∧
        (jCount t = cap ∨ left (iCount t) ≤ right (jCount t))) ∨
      (iCount (t + 1) = iCount t ∧ jCount (t + 1) = jCount t + 1 ∧
        (iCount t = cap ∨ right (jCount t) ≤ left (iCount t))))
    {i j : ℕ} (hi : i ≤ cap) (hj : j ≤ cap) (hcommon : left i = right j) :
    iCount (i + j) = i ∧ jCount (i + j) = j := by
  have hbound : ∀ t ≤ i + j, iCount t ≤ i ∧ jCount t ≤ j := by
    intro t
    induction t with
    | zero => simp [hinit.1, hinit.2]
    | succ t ih =>
      intro ht
      have hcounts := hsum t (by omega)
      obtain ⟨hleft, hright⟩ := ih (by omega)
      rcases hstep t (by omega) with ⟨hnextL, hnextR, hguard⟩ | ⟨hnextL, hnextR, hguard⟩
      · have hb : iCount t < i := by
          by_contra! hge
          have he : iCount t = i := by omega
          have hj' : jCount t < j := by omega
          rcases hguard with hcap | hord
          · omega
          · rw [he, hcommon] at hord
            exact (not_le_of_gt (hr hj')) hord
        constructor <;> omega
      · have hb : jCount t < j := by
          by_contra! hge
          have he : jCount t = j := by omega
          have hi' : iCount t < i := by omega
          rcases hguard with hcap | hord
          · omega
          · rw [he, ← hcommon] at hord
            exact (not_le_of_gt (hl hi')) hord
        constructor <;> omega
  obtain ⟨hleft, hright⟩ := hbound (i + j) le_rfl
  have hcounts := hsum (i + j) (by omega)
  constructor <;> omega

/-- Unequal visit counts do not change the pair-time bracket error.
This applies to each entry of the predictable covariance matrix. -/
theorem capped_pair_bracket_error {left right σ e₁ e₂ : ℝ} {i j t : ℕ}
    (hcount : i + j = t) (hleft : |left - (i : ℝ) * σ| ≤ e₁)
    (hright : |right - (j : ℝ) * σ| ≤ e₂) :
    |left + right - (t : ℝ) * σ| ≤ e₁ + e₂ := by
  have hcast : (i : ℝ) + (j : ℝ) = t := by exact_mod_cast hcount
  calc
    _ = |(left - (i : ℝ) * σ) + (right - (j : ℝ) * σ)| := by
      congr 1
      rw [← hcast]
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hleft hright)

/-- A finite transient prefix does not obstruct uniform bracket control
over all indices up to the cap. -/
theorem bracket_prefix_max_bound (bracket : ℕ → ℝ) {m k j : ℕ} {σ ε C : ℝ}
    (hj : j ≤ k) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hshort : ∀ t < m, |bracket t - (t : ℝ) * σ| ≤ C)
    (hlong : ∀ t ≥ m, |bracket t - (t : ℝ) * σ| ≤ ε * (t : ℝ)) :
    |bracket j - (j : ℝ) * σ| ≤ C + ε * (k : ℝ) := by
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hk : 0 ≤ (k : ℝ) := by positivity
  by_cases hm : j < m
  · exact (hshort j hm).trans (le_add_of_nonneg_right (mul_nonneg hε hk))
  · exact (hlong j (le_of_not_gt hm)).trans
      ((mul_le_mul_of_nonneg_left hj' hε).trans (le_add_of_nonneg_left hC))

/-- The discrete absolute-value drift pays one unit at each horizontal
zero when the next horizontal displacement has magnitude at least one. -/
theorem scan_tanaka_step {x d : ℝ} (hd : 1 ≤ |d|) :
    (if x = 0 then (1 : ℝ) else 0) ≤
      |x + d| - |x| - (if 0 < x then d else if x < 0 then -d else 0) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [if_neg h.ne, if_neg (not_lt_of_ge h.le), if_pos h, abs_of_neg h]
    linarith [neg_le_abs (x + d)]
  · simpa using hd
  · rw [if_neg h.ne', if_pos h, abs_of_pos h]
    linarith [le_abs_self (x + d)]

/-- A launch remains eligible for the recent-fork cap if the entire
pair of prefixes has at most L common visits. -/
theorem recent_common_keeps_fork {W : Type*} [DecidableEq W] (p q : List W)
    (L : ℕ) {fork : W} (hp : fork ∈ p) (hq : fork ∈ q)
    (hlen : (p.filter (fun v => decide (v ∈ q))).length ≤ L) :
    fork ∈ recentCommon L p q := by
  simp [recentCommon, List.take_of_length_le hlen, hp, hq]

/-- A quadratic assignment lower bound and the recent-fork capacity
upper bound force a recent-fork budget at least linear in radius. -/
theorem stationary_recent_budget_linear {r a c C kept L capacity : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hL : 0 ≤ L)
    (hkept : c * r ^ 2 ≤ kept) (hown : kept ≤ L / a * capacity)
    (hcap : capacity ≤ C * r) :
    a * c * r ≤ C * L := by
  have h := hkept.trans (hown.trans (mul_le_mul_of_nonneg_left hcap (div_nonneg hL ha.le)))
  have haa := mul_le_mul_of_nonneg_right h ha.le
  have he : (L / a * (C * r)) * a = (C * L) * r := by
    field_simp [ha.ne']
    ring
  rw [he] at haa
  apply le_of_mul_le_mul_right _ hr
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using haa


/-- Jensen gain in an absolute-value projection is uniformly positive
on a neighborhood of the centered offset. -/
theorem absolute_projection_gain {p l r z width gain : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hz : |z| ≤ width) (hgain : gain + 2 * width ≤ (1 - p) * l + p * r) :
    gain ≤ (1 - p) * |z - l| + p * |z + r| - |z| := by
  have hleft : l - |z| ≤ |z - l| := by
    have h := abs_sub_le l z 0
    simpa [abs_sub_comm, abs_of_nonneg hl, add_comm] using
      (show |l - 0| - |z - 0| ≤ |l - z| by linarith only [h])
  have hright : r - |z| ≤ |z + r| := by
    have h := abs_sub_le r (-z) 0
    simp only [sub_zero, abs_of_nonneg hr, abs_neg, sub_neg_eq_add] at h
    rw [add_comm r z] at h
    linarith only [h]
  have ha := mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hp')
  have hb := mul_le_mul_of_nonneg_left hright hp
  nlinarith only [ha, hb, hz, hgain]

/-- Replacing the affine mean by the actual gate costs at most the
absolute centering error in each absolute-value interaction. -/
theorem projection_defect_cost (mean gate anchor : ℝ) :
    |mean - anchor| - |gate - anchor| ≥ -|mean - gate| := by
  have h := abs_sub_le gate mean anchor
  rw [abs_sub_comm gate mean] at h
  linarith

/-- The square increment about the start of a trace segment separates
its quadratic increment from the coordinate drift. -/
theorem trace_square_step (x dx y dy : ℝ) :
    (x + dx) ^ 2 + (y + dy) ^ 2 - (x ^ 2 + y ^ 2) =
      dx ^ 2 + dy ^ 2 + 2 * (x * dx + y * dy) := by ring

/-- A bounded coordinate spread controls the drift term in the stopped
trace square calculation without a bound on the number of original moves. -/
theorem trace_square_drift_bound {x y dx dy S : ℝ}
    (hx : |x| ≤ S) (hy : |y| ≤ S) :
    2 * (x * dx + y * dy) ≤ 2 * S * (|dx| + |dy|) := by
  have ha : x * dx ≤ S * |dx| := calc
    _ ≤ |x * dx| := le_abs_self _
    _ = |x| * |dx| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg dx)
  have hb : y * dy ≤ S * |dy| := calc
    _ ≤ |y * dy| := le_abs_self _
    _ = |y| * |dy| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hy (abs_nonneg dy)
  nlinarith only [ha, hb]

/-- First-branch conditional means bound the mean absolute trace displacement.
This is the finite scalar calculation before conditional Jensen. -/
theorem trace_branch_mean_abs {p l r u v : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1 - p) * |l| + p * |r| ≤
      (1 - p) * |u| + p * |v| + ((1 - p) * |l - u| + p * |r - v|) := by
  have hu := mul_le_mul_of_nonneg_left (abs_sub_le l u 0) (sub_nonneg.mpr hp')
  have hv := mul_le_mul_of_nonneg_left (abs_sub_le r v 0) hp
  simp only [sub_zero] at hu hv
  linarith

/-- Trimming low variance fractions gives the needed cubic charge bound
directly from the three factors in the gate Hölder estimate. -/
theorem trace_thin_fraction_charge {Q P E N β s A B C : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hN : 0 ≤ N) (hβ : 0 ≤ β)
    (hQ3 : Q ^ 3 ≤ P * E * (β * N))
    (hPs : P ≤ A * s) (hEs : E ≤ B * s ^ 2) (hNs : N ≤ C * s ^ 3) :
    Q ^ 3 ≤ β * A * B * C * s ^ 6 := by
  calc
    _ ≤ P * E * (β * N) := hQ3
    _ ≤ (A * s) * (B * s ^ 2) * (β * (C * s ^ 3)) :=
      mul_le_mul
        (mul_le_mul hPs hEs hE (hP.trans hPs))
        (mul_le_mul_of_nonneg_left hNs hβ)
        (mul_nonneg hβ hN)
        (mul_nonneg (hP.trans hPs) (hE.trans hEs))
    _ = _ := by ring

/-- Segment costs from the retained sources are charged to the original
visited gates, without counting the lengths of the intervening paths. -/
theorem trace_original_cost_budget {G I : Type*} (starts : Finset G) (original : Finset I)
    (visits : G → I → ℝ) (load cost : I → ℝ)
    (hcost : ∀ i ∈ original, 0 ≤ cost i)
    (hvisits : ∀ i ∈ original, ∑ g ∈ starts, visits g i ≤ load i) :
    (∑ g ∈ starts, ∑ i ∈ original, visits g i * cost i) ≤
      ∑ i ∈ original, load i * cost i := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hvisits i hi) (hcost i hi)

/-- A small horizontal projection makes the signed residual small near
the vertical line, even when a slope quotient would be unbounded. -/
theorem trace_near_vertical_charge {K residual θ τ len dx : ℝ}
    (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hlen : 0 ≤ len)
    (hK : |K| ≤ τ * |dx| / 2) (hx : |dx| ≤ 2 * θ * len)
    (hr : |residual| ≤ len) :
    |K * residual| ≤ θ * τ * len ^ 2 := by
  rw [abs_mul]
  have hK' : |K| ≤ τ * (2 * θ * len) / 2 :=
    hK.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hτ) (by norm_num))
  calc
    _ ≤ (τ * (2 * θ * len) / 2) * len :=
      mul_le_mul hK' hr (abs_nonneg _) (by positivity)
    _ = _ := by ring


/-- Scalar conditional Jensen in each branch, combined with the branch
weights. Apply to every scalar projection to get covariance domination. -/
theorem first_branch_covariance_domination {I J : Type*}
    (branches : Finset I) (outcomes : Finset J)
    (p : I → ℝ) (q x : I → J → ℝ) (ξ : I → ℝ)
    (hp : ∀ i ∈ branches, 0 ≤ p i)
    (hq : ∀ i ∈ branches, ∀ j ∈ outcomes, 0 ≤ q i j)
    (hprob : ∀ i ∈ branches, ∑ j ∈ outcomes, q i j = 1)
    (hmean : ∀ i ∈ branches, ∑ j ∈ outcomes, q i j * x i j = ξ i) :
    (∑ i ∈ branches, p i * (ξ i) ^ 2) ≤
      ∑ i ∈ branches, p i * ∑ j ∈ outcomes, q i j * (x i j) ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hp i hi)
  have hnonneg : 0 ≤ ∑ j ∈ outcomes, q i j * (x i j - ξ i) ^ 2 :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hq i hi j hj) (sq_nonneg _)
  have h := calc
    (∑ j ∈ outcomes, q i j * (x i j - ξ i) ^ 2) =
        ∑ j ∈ outcomes, (q i j * (x i j) ^ 2 -
          (2 * ξ i) * (q i j * x i j) + (ξ i) ^ 2 * q i j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j ∈ outcomes, q i j * (x i j) ^ 2) - (ξ i) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hprob i hi, hmean i hi]
      ring
  linarith

/-- A uniform second-moment bound controls the first-moment tail that
is needed to pass the first-branch means. -/
theorem first_branch_tail_pointwise {x cap : ℝ}
    (hcap : 0 < cap) (hlarge : cap ≤ |x|) :
    |x| ≤ x ^ 2 / cap := by
  apply (le_div_iff₀ hcap).mpr
  rw [← sq_abs x, pow_two]
  exact mul_le_mul_of_nonneg_left hlarge (abs_nonneg x)

/-- The rare symmetric vertical jump has zero mean, vanishing first
absolute moment, and unit second moment. -/
theorem rare_trace_jump {n : ℝ} (hn : 0 < n) :
    (n + (-n)) / (2 * n ^ 2) = 0 ∧
    (|n| + |-n|) / (2 * n ^ 2) = 1 / n ∧
    (n ^ 2 + (-n) ^ 2) / (2 * n ^ 2) = 1 := by
  rw [abs_neg, abs_of_pos hn]
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [hn.ne']
    ring
  · field_simp [hn.ne']
    ring

/-- Rerooting a reference path and reversing an alternate prefix through
its first original crossing leave one inverse fork load. No condition
that the crossing tail or head belongs to a trace is needed. -/
theorem trace_original_edge_ownership_paths (tail head : E → V)
    (load : V → ℝ) (flow : E → ℝ) (hload : ∀ v, 0 < load v)
    {fork root : V} {reference alternate : List E} {e : E}
    (hreference : EdgePath tail head fork reference root)
    (halternate : EdgePath tail head fork alternate (tail e)) (he : flow e ≠ 0) :
    load fork * pathWeight (fun a => flow a / load (tail a)) reference *
      (pathWeight (fun a => flow a / load (tail a)) alternate *
        (flow e / load (tail e))) =
      load root * flow e *
        pathWeight (fun a => flow a / load (head a)) reference.reverse *
        pathWeight (fun a => flow a / load (head a)) alternate.reverse / load fork := by
  have hr := forward_div_load_eq_reverse_div_load tail head load flow hload hreference
  have ha := conserved_detour_crossing tail head load flow hload halternate he
  have hrewrite :
      pathWeight (fun a => flow a / load (tail a)) reference =
        load root * pathWeight (fun a => flow a / load (head a)) reference.reverse /
          load fork := by
    calc
      _ = (pathWeight (fun a => flow a / load (tail a)) reference / load root) *
          load root := (div_mul_cancel₀ _ (hload root).ne').symm
      _ = _ := by rw [hr]; ring
  calc
    _ = pathWeight (fun a => flow a / load (tail a)) reference *
        (load fork * (pathWeight (fun a => flow a / load (tail a)) alternate *
          (flow e / load (tail e)))) := by ring
    _ = _ := by rw [ha, hrewrite]; ring

private theorem edgePath_append (tail head : E → V) {u v : V} {p q : List E} :
    EdgePath tail head u (p ++ q) v ↔
      ∃ z, EdgePath tail head u p z ∧ EdgePath tail head z q v := by
  induction p generalizing u with
  | nil => simp [EdgePath]
  | cons e p ih =>
      change tail e = u ∧ EdgePath tail head (head e) (p ++ q) v ↔
        ∃ z, (tail e = u ∧ EdgePath tail head (head e) p z) ∧ EdgePath tail head z q v
      rw [ih]
      constructor
      · rintro ⟨he, z, hp, hq⟩
        exact ⟨z, ⟨he, hp⟩, hq⟩
      · rintro ⟨z, ⟨he, hp⟩, hq⟩
        exact ⟨he, z, hp, hq⟩

private theorem edgePath_end_unique {tail head : E → V} {u v w : V} {p : List E}
    (hv : EdgePath tail head u p v) (hw : EdgePath tail head u p w) : v = w := by
  induction p generalizing u with
  | nil => exact hv.symm.trans hw
  | cons e p ih => exact ih hv.2 hw.2

private theorem edgePath_reverse {tail head : E → V} {u v : V} {p : List E}
    (h : EdgePath tail head u p v) : EdgePath head tail v p.reverse u := by
  induction p generalizing u with
  | nil => exact h.symm
  | cons e p ih =>
      rw [List.reverse_cons, edgePath_append]
      exact ⟨head e, ih h.2, rfl, h.1⟩

private theorem edgePath_end_mem {tail head : E → V} {u v : V} {p : List E}
    (h : EdgePath tail head u p v) : v ∈ u :: p.map head := by
  induction p generalizing u with
  | nil => exact List.mem_cons.mpr (Or.inl h.symm)
  | cons e p ih => exact List.mem_cons_of_mem _ (ih h.2)

private theorem reversePath_end_lt [LinearOrder V] {tail head : E → V}
    (horder : ∀ e, tail e < head e) {u v : V} {p : List E}
    (h : EdgePath head tail u p v) (hn : p ≠ []) : v < u := by
  induction p generalizing u with
  | nil => exact (hn rfl).elim
  | cons e p ih =>
      have he := horder e
      rw [h.1] at he
      cases p with
      | nil => exact h.2 ▸ he
      | cons f q => exact (ih h.2 (by simp)).trans he

/-- Two reverse prefixes of one path are ordered by their end vertices. -/
private theorem reversePath_prefix_of_end_le [LinearOrder V] {tail head : E → V}
    (horder : ∀ e, tail e < head e) {u v w : V} {p q full : List E}
    (hp : EdgePath head tail u p v) (hq : EdgePath head tail u q w)
    (hpfull : p <+: full) (hqfull : q <+: full) (hwv : w ≤ v) : p <+: q := by
  by_cases hl : p.length ≤ q.length
  · rw [List.prefix_iff_eq_take] at hpfull hqfull ⊢
    calc
      p = List.take p.length full := hpfull
      _ = List.take p.length q := by rw [hqfull, List.take_take, min_eq_left hl]
  · have hqp : q <+: p := by
      rw [List.prefix_iff_eq_take] at hpfull hqfull ⊢
      calc
        q = List.take q.length full := hqfull
        _ = List.take q.length p := by rw [hpfull, List.take_take, min_eq_left (le_of_not_ge hl)]
    obtain ⟨d, hd⟩ := hqp
    have hdne : d ≠ [] := by
      intro he
      simp [he] at hd
      exact hl (hd ▸ le_rfl)
    rw [← hd, edgePath_append] at hp
    obtain ⟨z, hq', hz⟩ := hp
    have hw := edgePath_end_unique hq' hq
    exact (not_lt_of_ge hwv (hw ▸ reversePath_end_lt horder hz hdne)).elim

private def incoming [Fintype E] (head : E → V) [DecidableEq V] (v : V) : Finset E :=
  Finset.univ.filter (fun e => head e = v)

private def reversePaths [Fintype E] [DecidableEq E] [DecidableEq V]
    (tail head : E → V) : ℕ → V → Finset (List E)
  | 0, _ => {[]}
  | n + 1, v =>
      if (incoming head v).Nonempty then
        (incoming head v).biUnion (fun e => (reversePaths tail head n (tail e)).image (List.cons e))
      else {[]}

private theorem reversePaths_sum_step [Fintype E] [DecidableEq E] [DecidableEq V]
    (tail head : E → V) (n : ℕ) (v : V) (f : List E → ℝ)
    (h : (incoming head v).Nonempty) :
    ∑ p ∈ reversePaths tail head (n + 1) v, f p =
      ∑ e ∈ incoming head v, ∑ q ∈ reversePaths tail head n (tail e), f (e :: q) := by
  rw [reversePaths, if_pos h, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro e _
    exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro e _ d _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hq
    exact hne (List.cons.inj heq).1.symm

private theorem reversePaths_weight_sum [Fintype E] [DecidableEq E] [DecidableEq V]
    (tail head : E → V) (q : E → ℝ)
    (hq : ∀ v, (incoming head v).Nonempty → ∑ e ∈ incoming head v, q e = 1)
    (n : ℕ) (v : V) :
    ∑ p ∈ reversePaths tail head n v, pathWeight q p = 1 := by
  induction n generalizing v with
  | zero => simp [reversePaths, pathWeight]
  | succ n ih =>
      by_cases h : (incoming head v).Nonempty
      · rw [reversePaths_sum_step tail head n v _ h]
        simp only [pathWeight, List.map_cons, List.prod_cons]
        simp only [pathWeight] at ih
        simp only [← Finset.mul_sum, ih, mul_one, hq v h]
      · simp [reversePaths, h, pathWeight]

private theorem reversePaths_prefix_mass [Fintype E] [DecidableEq E] [DecidableEq V]
    (tail head : E → V) (q : E → ℝ)
    (hq : ∀ v, (incoming head v).Nonempty → ∑ e ∈ incoming head v, q e = 1)
    (n : ℕ) {v u : V} {p : List E} (hp : EdgePath head tail v p u) (hlen : p.length ≤ n) :
    (∑ r ∈ reversePaths tail head n v, if p <+: r then pathWeight q r else 0) =
      pathWeight q p := by
  classical
  induction n generalizing v p with
  | zero =>
      have : p = [] := List.length_eq_zero_iff.mp (by omega)
      subst p
      simp [reversePaths, pathWeight]
  | succ n ih =>
      cases p with
      | nil => simpa [pathWeight] using reversePaths_weight_sum tail head q hq (n+1) v
      | cons e p =>
          have he : e ∈ incoming head v := by simp [incoming, hp.1]
          rw [reversePaths_sum_step tail head n v _ ⟨e, he⟩]
          have He (d : E) (r : List E) :
              (if e :: p <+: d :: r then pathWeight q (d :: r) else 0) =
                if e = d then q e * (if p <+: r then pathWeight q r else 0) else 0 := by
            by_cases hed : e = d
            · subst d
              simp only [List.prefix_cons_inj, pathWeight, List.map_cons, List.prod_cons, ↓reduceIte]
              split <;> simp_all
            · have hn : ¬ e :: p <+: d :: r := by
                rintro ⟨s, eq⟩
                exact hed (List.cons.inj eq).1
              simp [hed, hn]
          simp_rw [He]
          simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum, Finset.sum_ite_eq,
            he, if_true, pathWeight, List.map_cons, List.prod_cons]
          simpa only [pathWeight] using
            congrArg (q e * ·) (ih hp.2 (by simpa using Nat.le_of_succ_le_succ hlen))


/-- The two original forward prefixes of an assignment. The crossing
edge follows the alternate prefix and is indexed separately. -/
structure TraceOwnershipPrefix (V E : Type*) where
  fork : V
  reference : List E
  alternate : List E
  deriving DecidableEq

private theorem trace_prefix_count [LinearOrder V] [DecidableEq E]
    (tail head : E → V) (horder : ∀ e, tail e < head e)
    (G : Finset V) (o u : V) (L : ℕ) (J : Finset (TraceOwnershipPrefix V E))
    (r s : List E)
    (hvalid : ∀ j ∈ J, EdgePath tail head j.fork j.reference o ∧
      EdgePath tail head j.fork j.alternate u ∧
      (G ∩ (o :: j.reference.reverse.map tail).toFinset ∩
        (u :: j.alternate.reverse.map tail).toFinset).card ≤ L)
    (hG : ∀ j ∈ J, j.fork ∈ G)
    (hprefix : ∀ j ∈ J, j.reference.reverse <+: r ∧ j.alternate.reverse <+: s) :
    J.card ≤ L := by
  classical
  by_cases hJ : J.Nonempty
  · let forks := J.image TraceOwnershipPrefix.fork
    have hf : forks.Nonempty := hJ.image _
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem forks hf)
    have hmin_le (j) (hj : j ∈ J) : j₀.fork ≤ j.fork := by
      rw [hmin]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
    refine (Finset.card_le_card_of_injOn TraceOwnershipPrefix.fork ?_ ?_).trans
      (hvalid j₀ hj₀).2.2
    · intro j hj
      have hr := edgePath_reverse (hvalid j hj).1
      have hs := edgePath_reverse (hvalid j hj).2.1
      have hp := reversePath_prefix_of_end_le horder hr (edgePath_reverse (hvalid j₀ hj₀).1)
        (hprefix j hj).1 (hprefix j₀ hj₀).1 (hmin_le j hj)
      have hq := reversePath_prefix_of_end_le horder hs (edgePath_reverse (hvalid j₀ hj₀).2.1)
        (hprefix j hj).2 (hprefix j₀ hj₀).2 (hmin_le j hj)
      simp only [Finset.mem_inter, List.mem_toFinset]
      have hr' : o :: j.reference.reverse.map tail <+: o :: j₀.reference.reverse.map tail := by
        obtain ⟨suffix, e⟩ := hp
        refine ⟨suffix.map tail, ?_⟩
        change o :: (j.reference.reverse.map tail ++ suffix.map tail) =
          o :: j₀.reference.reverse.map tail
        rw [← List.map_append, e]
      have hs' : u :: j.alternate.reverse.map tail <+: u :: j₀.alternate.reverse.map tail := by
        obtain ⟨suffix, e⟩ := hq
        refine ⟨suffix.map tail, ?_⟩
        change u :: (j.alternate.reverse.map tail ++ suffix.map tail) =
          u :: j₀.alternate.reverse.map tail
        rw [← List.map_append, e]
      exact ⟨⟨hG j hj, List.IsPrefix.mem (edgePath_end_mem hr) hr'⟩,
        List.IsPrefix.mem (edgePath_end_mem hs) hs'⟩
    · intro j hj k hk heq
      have hj' : j ∈ J := hj
      have hk' : k ∈ J := hk
      have hpaths := hvalid j hj'
      have hpaths' := hvalid k hk'
      have hjp := hprefix j hj'
      have hkp := hprefix k hk'
      have hr := reversePath_prefix_of_end_le horder (edgePath_reverse hpaths.1)
        (edgePath_reverse hpaths'.1) hjp.1 hkp.1 heq.ge
      have hr' := reversePath_prefix_of_end_le horder (edgePath_reverse hpaths'.1)
        (edgePath_reverse hpaths.1) hkp.1 hjp.1 heq.le
      have hs := reversePath_prefix_of_end_le horder (edgePath_reverse hpaths.2.1)
        (edgePath_reverse hpaths'.2.1) hjp.2 hkp.2 heq.ge
      have hs' := reversePath_prefix_of_end_le horder (edgePath_reverse hpaths'.2.1)
        (edgePath_reverse hpaths.2.1) hkp.2 hjp.2 heq.le
      have er := List.reverse_injective (hr.eq_of_length_le hr'.length_le)
      have es := List.reverse_injective (hs.eq_of_length_le hs'.length_le)
      cases j
      cases k
      congr
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

private theorem trace_crossing_ownership_sum [LinearOrder V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (load : V → ℝ) (flow : E → ℝ)
    (horder : ∀ e, tail e < head e) (hpos : ∀ v, 0 < load v)
    (hflow : ∀ e, 0 ≤ flow e)
    (hconserve : ∀ v, (incoming head v).Nonempty → ∑ e ∈ incoming head v, flow e = load v)
    (G : Finset V) (o : V) (e : E) (L : ℕ) (J : Finset (TraceOwnershipPrefix V E))
    (accept : TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a) (hload : ∀ v ∈ G, a ≤ load v)
    (hvalid : ∀ j ∈ J, j.fork ∈ G ∧ EdgePath tail head j.fork j.reference o ∧
      EdgePath tail head j.fork j.alternate (tail e) ∧
      (G ∩ (o :: j.reference.reverse.map tail).toFinset ∩
        (tail e :: j.alternate.reverse.map tail).toFinset).card ≤ L)
    (haccept : ∀ j ∈ J, accept j ≤ 1) :
    (∑ j ∈ J, load j.fork * pathWeight (fun d => flow d / load (tail d)) j.reference *
      (pathWeight (fun d => flow d / load (tail d)) j.alternate * (flow e / load (tail e))) *
      accept j) ≤ load o * flow e * ((L : ℝ) / a) := by
  classical
  let q (d : E) := flow d / load (head d)
  have hq v (hv : (incoming head v).Nonempty) : ∑ d ∈ incoming head v, q d = 1 := by
    rw [← incidence_kernel_sum (incoming head v) flow (hpos v).ne' (hconserve v hv)]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [incoming, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp [q, hd]
  let n := J.sup fun j => max j.reference.length j.alternate.length
  let R := reversePaths tail head n o
  let S := reversePaths tail head n (tail e)
  let mass := pathWeight q
  have hm (p : List E) : 0 ≤ mass p := by
    induction p with
    | nil => simp [mass, pathWeight]
    | cons d p ih =>
        exact mul_nonneg (div_nonneg (hflow d) (hpos _).le) ih
  let c (j : TraceOwnershipPrefix V E) := accept j / load j.fork
  let C (r s : List E) := J.filter
    (fun j => j.reference.reverse <+: r ∧ j.alternate.reverse <+: s)
  have hpathwise (r s : List E) : (∑ j ∈ C r s, c j) ≤ (L : ℝ) / a := by
    have hcount := trace_prefix_count tail head horder G o (tail e) L (C r s) r s
      (fun j hj => (hvalid j ((Finset.mem_filter.mp hj).1)).2)
      (fun j hj => (hvalid j ((Finset.mem_filter.mp hj).1)).1)
      (fun _ hj => (Finset.mem_filter.mp hj).2)
    calc
      _ ≤ ∑ _j ∈ C r s, (1 : ℝ) / a := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).1
        exact (div_le_div_of_nonneg_right (haccept j hj') (hpos _).le).trans
          (div_le_div_of_nonneg_left zero_le_one ha (hload _ (hvalid j hj').1))
      _ = ((C r s).card : ℝ) / a := by simp [div_eq_mul_inv]
      _ ≤ (L : ℝ) / a := div_le_div_of_nonneg_right (by exact_mod_cast hcount) ha.le
  have hpref (j) (hj : j ∈ J) :
      (∑ r ∈ R, if j.reference.reverse <+: r then mass r else 0) = mass j.reference.reverse ∧
      (∑ s ∈ S, if j.alternate.reverse <+: s then mass s else 0) = mass j.alternate.reverse := by
    have hlen : max j.reference.length j.alternate.length ≤ n :=
      Finset.le_sup (f := fun j => max j.reference.length j.alternate.length) hj
    exact ⟨reversePaths_prefix_mass tail head q hq n (edgePath_reverse (hvalid j hj).2.1)
        (by simpa using (le_max_left _ _).trans hlen),
      reversePaths_prefix_mass tail head q hq n (edgePath_reverse (hvalid j hj).2.2.1)
        (by simpa using (le_max_right _ _).trans hlen)⟩
  have havg :
      (∑ j ∈ J, mass j.reference.reverse * mass j.alternate.reverse * c j) =
        ∑ r ∈ R, ∑ s ∈ S, mass r * mass s * ∑ j ∈ C r s, c j := by
    calc
      _ = ∑ j ∈ J, (∑ r ∈ R, if j.reference.reverse <+: r then mass r else 0) *
          (∑ s ∈ S, if j.alternate.reverse <+: s then mass s else 0) * c j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(hpref j hj).1, (hpref j hj).2]
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum, C, Finset.sum_filter]
        simp_rw [Finset.sum_comm (s := S) (t := R)]
        rw [Finset.sum_comm (s := J) (t := R)]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm (s := J) (t := S)]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro j _
        by_cases h₁ : j.reference.reverse <+: r <;>
          by_cases h₂ : j.alternate.reverse <+: s <;> simp [h₁, h₂]
  have hfactor (j) (hj : j ∈ J) :
      load j.fork * pathWeight (fun d => flow d / load (tail d)) j.reference *
        (pathWeight (fun d => flow d / load (tail d)) j.alternate * (flow e / load (tail e))) *
        accept j = load o * flow e * (mass j.reference.reverse * mass j.alternate.reverse * c j) := by
    by_cases he : flow e = 0
    · simp [he]
    · rw [trace_original_edge_ownership_paths tail head load flow hpos (hvalid j hj).2.1
        (hvalid j hj).2.2.1 he]
      dsimp [mass, c, q]
      ring
  calc
    _ = ∑ j ∈ J, load o * flow e *
        (mass j.reference.reverse * mass j.alternate.reverse * c j) :=
      Finset.sum_congr rfl hfactor
    _ = load o * flow e * (∑ r ∈ R, ∑ s ∈ S, mass r * mass s * ∑ j ∈ C r s, c j) := by
      rw [← Finset.mul_sum, havg]
    _ ≤ load o * flow e * (∑ r ∈ R, ∑ s ∈ S, mass r * mass s * ((L : ℝ) / a)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hpos _).le (hflow e))
      exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hpathwise r s) (mul_nonneg (hm r) (hm s))
    _ = _ := by
      have hR : ∑ r ∈ R, mass r = 1 := reversePaths_weight_sum tail head q hq n o
      have hS : ∑ s ∈ S, mass s = 1 := reversePaths_weight_sum tail head q hq n (tail e)
      simp only [mul_assoc (mass _), ← Finset.mul_sum, ← Finset.sum_mul, hS, hR, one_mul]



private theorem forwardPath_end_le [LinearOrder V] {tail head : E → V}
    (horder : ∀ e, tail e < head e) {u v : V} {p : List E}
    (h : EdgePath tail head u p v) : u ≤ v := by
  cases p with
  | nil => exact le_of_eq h
  | cons e p => exact (reversePath_end_lt horder (edgePath_reverse h) (by simp)).le

/-- A forward original path that reaches the cut from below has a unique
crossing decomposition, even if its crossing is the first edge. -/
theorem trace_first_original_crossing [LinearOrder V] (tail head : E → V)
    (horder : ∀ e, tail e < head e) {u o v : V} {p : List E}
    (hp : EdgePath tail head u p v) (hu : u < o) (hv : o ≤ v) :
    ∃! z : List E × E × List E,
      p = z.1 ++ z.2.1 :: z.2.2 ∧ EdgePath tail head u z.1 (tail z.2.1) ∧
      tail z.2.1 < o ∧ o ≤ head z.2.1 ∧ EdgePath tail head (head z.2.1) z.2.2 v := by
  induction p generalizing u with
  | nil =>
      exact (not_lt_of_ge (hp ▸ hv) hu).elim
  | cons d p ih =>
      by_cases hd : o ≤ head d
      · refine ⟨([], d, p), ⟨rfl, hp.1.symm, hp.1.symm ▸ hu, hd, hp.2⟩, ?_⟩
        rintro ⟨pre, e, post⟩ ⟨hs, hpre, htail, _, _⟩
        cases pre with
        | nil =>
            change d :: p = e :: post at hs
            obtain ⟨rfl, rfl⟩ := List.cons.inj hs
            rfl
        | cons f pre =>
            change d :: p = f :: (pre ++ e :: post) at hs
            obtain ⟨rfl, _⟩ := List.cons.inj hs
            exact (not_lt_of_ge (hd.trans (forwardPath_end_le horder hpre.2)) htail).elim
      · obtain ⟨⟨pre, e, post⟩, ⟨hs, hpre, htail, hhead, hpost⟩, huniq⟩ :=
          ih hp.2 (lt_of_not_ge hd)
        refine ⟨(d :: pre, e, post), ⟨congrArg (List.cons d) hs, ⟨hp.1, hpre⟩,
          htail, hhead, hpost⟩, ?_⟩
        rintro ⟨pre', e', post'⟩ ⟨hs', hpre', htail', hhead', hpost'⟩
        cases pre' with
        | nil =>
            change d :: p = e' :: post' at hs'
            obtain ⟨rfl, _⟩ := List.cons.inj hs'
            exact (hd hhead').elim
        | cons f pre' =>
            change d :: p = f :: (pre' ++ e' :: post') at hs'
            obtain ⟨rfl, heq⟩ := List.cons.inj hs'
            have he := huniq (pre', e', post') ⟨heq, hpre'.2, htail', hhead', hpost'⟩
            exact congrArg (fun z : List E × E × List E => (d :: z.1, z.2)) he

/-- Shortening an alternate path through the tail of its crossing can
only remove common selected gates. The full path is recorded in reverse
order, starting at its final vertex. -/
theorem trace_crossing_common_card_le [DecidableEq V]
    (tail : E → V) (G : Finset V) (reference : Finset V) (v : V)
    (e : E) (pre post : List E) :
    (G ∩ reference ∩ (tail e :: pre.reverse.map tail).toFinset).card ≤
      (G ∩ reference ∩ (v :: (pre ++ e :: post).reverse.map tail).toFinset).card := by
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_inter, List.mem_toFinset] at hw ⊢
  refine ⟨hw.1, List.mem_cons_of_mem _ ?_⟩
  simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.map_append,
    List.map_cons, List.map_nil, List.singleton_append] using
      (List.mem_append_right (post.reverse.map tail) hw.2)

/-- Assign accepted forward probability to the first original edge crossing
the reference cut. For each crossing and root, an assignment contains one
labelled pair of prefixes. Its selected reference length is determined by
that prefix, and its continuation probability is at most one. The common
selected gates are counted through the crossing tail, which may be skipped
by the trace. The outer length sum therefore costs at most L/a times the
expected original crossing flow. -/
theorem trace_original_edge_ownership_sum [LinearOrder V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (load : V → ℝ) (flow : E → ℝ)
    (G : Finset V) (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a) (hG : G.Nonempty) (horder : ∀ e, tail e < head e)
    (hpos : ∀ v, 0 < load v) (hflow : ∀ e, 0 ≤ flow e)
    (hload : ∀ v ∈ G, a ≤ load v)
    (hconserve : ∀ v, (Finset.univ.filter (fun e => head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => head e = v), flow e = load v) :
    let cuts (o : V) := Finset.univ.filter (fun e => tail e < o ∧ o ≤ head e ∧ near o (head e))
    let traceLength (j : TraceOwnershipPrefix V E) :=
      j.reference.countP (fun e => decide (head e ∈ G))
    let W := ∑ o ∈ G, load o
    (∀ o ∈ G, ∀ e ∈ cuts o, ∀ j ∈ assignments o e,
      j.fork ∈ G ∧ EdgePath tail head j.fork j.reference o ∧
      EdgePath tail head j.fork j.alternate (tail e) ∧ traceLength j ∈ lengths ∧
      (G ∩ (o :: j.reference.reverse.map tail).toFinset ∩
        (tail e :: j.alternate.reverse.map tail).toFinset).card ≤ L ∧
      accept o e j ≤ 1) →
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (load j.fork * pathWeight (fun d => flow d / load (tail d)) j.reference *
          (pathWeight (fun d => flow d / load (tail d)) j.alternate *
            (flow e / load (tail e))) * accept o e j) / W)
      ≤ ((L : ℝ) / a) * ∑ o ∈ G, (load o / W) * ∑ e ∈ cuts o, flow e := by
  classical
  dsimp only
  let cuts (o : V) := Finset.univ.filter (fun e => tail e < o ∧ o ≤ head e ∧ near o (head e))
  let traceLength (j : TraceOwnershipPrefix V E) :=
    j.reference.countP (fun e => decide (head e ∈ G))
  let W := ∑ o ∈ G, load o
  intro hvalid
  have hW : 0 < W := Finset.sum_pos (fun o _ => hpos o) hG
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := lengths) (t := G)]
  apply Finset.sum_le_sum
  intro o ho
  rw [Finset.sum_comm (s := lengths) (t := cuts o)]
  apply Finset.sum_le_sum
  intro e he
  rw [Finset.sum_fiberwise_of_maps_to (g := traceLength)
    (fun j hj => (hvalid o ho e he j hj).2.2.2.1)]
  rw [← Finset.sum_div]
  have hc := trace_crossing_ownership_sum tail head load flow horder hpos hflow
    (by exact hconserve) G o e L (assignments o e) (accept o e) ha hload
    (fun j hj => by
      obtain ⟨hf, hr, hs, _, hcard, _⟩ := hvalid o ho e he j hj
      exact ⟨hf, hr, hs, hcard⟩)
    (fun j hj => (hvalid o ho e he j hj).2.2.2.2.2)
  exact (div_le_div_of_nonneg_right hc hW.le).trans (le_of_eq (by
    change load o * flow e * ((L : ℝ) / a) / W = ((L : ℝ) / a) * (load o / W * flow e)
    ring))

/-- Expansion of the block variance around the joint average. -/
theorem block_variance_drop {I : Type*} (blocks : Finset I)
    (x : I → ℝ) (mean : ℝ)
    (hmean : ∑ i ∈ blocks, x i = (blocks.card : ℝ) * mean) :
    (∑ i ∈ blocks, x i ^ 2) - (blocks.card : ℝ) * mean ^ 2 =
      ∑ i ∈ blocks, (x i - mean) ^ 2 := by
  calc
    _ = (∑ i ∈ blocks, x i ^ 2) - 2 * mean * (∑ i ∈ blocks, x i) +
          ∑ _i ∈ blocks, mean ^ 2 := by
      rw [hmean]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- A geometric list of weights spends at most twice a threshold on the
indices below that threshold. -/
theorem geometric_threshold_charge (scale : ℕ → ℝ) (bound : ℝ) (count : ℕ)
    (hbound : 0 ≤ bound) (hscale : ∀ j, 0 ≤ scale j)
    (hgrowth : ∀ j, 2 * scale j ≤ scale (j + 1)) :
    (∑ j ∈ Finset.range count, if scale j ≤ bound then scale j else 0) ≤ 2 * bound := by
  have h (n : ℕ) :
      let total := ∑ j ∈ Finset.range n, if scale j ≤ bound then scale j else 0
      total ≤ 2 * bound ∧ total ≤ scale n := by
    intro total
    induction n with
    | zero =>
        simp only [show total = 0 by simp [total]]
        exact ⟨by linarith, hscale 0⟩
    | succ n ih =>
        simp only [Finset.sum_range_succ, total]
        split_ifs with hk
        · constructor <;> linarith [ih.2, hgrowth n]
        · exact ⟨by simpa using ih.1, by linarith [ih.2, hscale n, hgrowth n]⟩
  exact (h count).1

/-- Changing truncations may spend a separate variation budget.
No bound on the squared size of the truncated observable is required. -/
theorem finite_scale_budget_pigeonhole (potential score variation : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n)
    (hstep : ∀ j < n, score j ≤ potential j - potential (j + 1) + variation j) :
    ∃ j < n, score j ≤ (potential 0 - potential n +
      ∑ i ∈ Finset.range n, variation i) / n := by
  let budget := potential 0 - potential n + ∑ i ∈ Finset.range n, variation i
  have htel (m : ℕ) :
      ∑ j ∈ Finset.range m, (potential j - potential (j + 1)) =
        potential 0 - potential m := by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hbound : ∑ j ∈ Finset.range n, score j ≤ budget := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, (potential j - potential (j + 1) + variation j) :=
        Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
      _ = budget := by rw [Finset.sum_add_distrib, htel]
  by_contra! h
  have hlt : (∑ _j ∈ Finset.range n, budget / (n : ℝ)) < ∑ j ∈ Finset.range n, score j := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_range.mpr hn⟩
    · exact fun j hj => h j (Finset.mem_range.mp hj)
  have hsum : (∑ _j ∈ Finset.range n, budget / (n : ℝ)) = budget := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  exact (not_lt_of_ge hbound) (hsum ▸ hlt)

/-- A cut-off sample may be zero on the discarded set. Its second moment
still dominates its target branch mean squared, up to the first-moment error. -/
theorem truncated_branch_mean_bound {I : Type*} (samples : Finset I)
    (weight sample : I → ℝ) (target : ℝ) (hweight : ∀ i ∈ samples, 0 ≤ weight i) :
    (∑ i ∈ samples, weight i) * target ^ 2 ≤
      (∑ i ∈ samples, weight i * sample i ^ 2) +
        2 * |target| * |(∑ i ∈ samples, weight i) * target -
          ∑ i ∈ samples, weight i * sample i| := by
  have hsq : 0 ≤ ∑ i ∈ samples, weight i * (sample i - target) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hweight i hi) (sq_nonneg _)
  have hsplit :
      (∑ i ∈ samples, weight i * (sample i - target) ^ 2) =
        (∑ i ∈ samples, weight i * sample i ^ 2) -
          2 * target * (∑ i ∈ samples, weight i * sample i) +
          (∑ i ∈ samples, weight i) * target ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit] at hsq
  have he := le_abs_self (target * ((∑ i ∈ samples, weight i) * target -
    ∑ i ∈ samples, weight i * sample i))
  rw [abs_mul] at he
  linarith only [hsq, he]


/-- A jump spends at most its second moment times a fixed constant
across all increasing candidate horizons. -/
theorem geometric_jump_charges (scale : ℕ → ℝ) (count : ℕ) {ρ x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hscale : ∀ j, 0 ≤ scale j)
    (hgrowth : ∀ j, 2 * scale j ≤ scale (j + 1)) :
    (∑ j ∈ Finset.range count, if ρ * scale j < x then scale j ^ 2 else 0) ≤
        2 * (x / ρ) ^ 2 ∧
    (∑ j ∈ Finset.range count, if ρ * scale j < x then scale j * x else 0) ≤
        2 * (x / ρ) * x := by
  have hbound := div_nonneg hx hρ.le
  have hle j (hj : ρ * scale j < x) : scale j ≤ x / ρ :=
    (le_div_iff₀ hρ).2 (by linarith [mul_comm ρ (scale j)])
  have hsq j : 2 * scale j ^ 2 ≤ scale (j + 1) ^ 2 := by
    nlinarith [mul_nonneg (hscale j) (hgrowth j |> sub_nonneg.mpr),
      mul_nonneg (hscale (j + 1)) (hgrowth j |> sub_nonneg.mpr), sq_nonneg (scale j)]
  constructor
  · apply le_trans (Finset.sum_le_sum ?_)
      (geometric_threshold_charge (fun j => scale j ^ 2) ((x / ρ) ^ 2) count
        (sq_nonneg _) (fun _ => sq_nonneg _) hsq)
    intro j _
    split_ifs with hj hj'
    · exact le_rfl
    · exact (hj' (by nlinarith [hle j hj, hscale j])).elim
    · exact sq_nonneg _
    · exact le_rfl
  · calc
      _ ≤ ∑ j ∈ Finset.range count, (if scale j ≤ x / ρ then scale j else 0) * x := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hj hj'
        · exact le_rfl
        · exact (hj' (hle j hj)).elim
        · exact mul_nonneg (hscale j) hx
        · simp
      _ = (∑ j ∈ Finset.range count, if scale j ≤ x / ρ then scale j else 0) * x :=
        (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (geometric_threshold_charge scale (x / ρ) count hbound hscale hgrowth) hx

end InterpolationReverseFlow

