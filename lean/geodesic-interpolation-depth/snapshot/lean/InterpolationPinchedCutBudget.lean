import InterpolationCurvedReplacement

/-! Necessary split activity for replaying the oscillatory depth witness. -/

open Set Metric Filter
open scoped unitInterval BigOperators

namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

variable {X : Type*} [MetricSpace X] {A : Type} [Fintype A] [DecidableEq A]

/-- Unfold one output. Shared gates occur separately in this tree. -/
def expanded (input : A → X) (step : ℕ → A → JoinInstruction A) : ℕ → A → Tree X
  | 0, a => .leaf (input a)
  | n+1, a => .join (step n a).fraction (expanded input step n (step n a).left)
      (expanded input step n (step n a).right)

omit [MetricSpace X] [Fintype A] [DecidableEq A] in
theorem expanded_leaves (input : A → X) (step : ℕ → A → JoinInstruction A) (n : ℕ) (a : A) :
    (expanded input step n a).LeavesIn (range input) := by
  induction n generalizing a with
  | zero => exact ⟨a,rfl⟩
  | succ n ih => exact ⟨ih _,ih _⟩

omit [Fintype A] [DecidableEq A] in
theorem expanded_value (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (a : A) :
    (expanded input step n a).value g = values g input id step n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [expanded,Tree.value,ih,values]

/-- Split activity counts the product of the two fractions without a
distance factor. Pulling the output masses back gives the exact weights. -/
def fractionCost (step : ℕ → A → JoinInstruction A) : ℕ → A → ℝ
  | 0, _ => 0
  | n+1, a => (1-(step n a).fraction.val)*(step n a).fraction.val

omit [MetricSpace X] in
theorem expanded_splitVariance (input : A → X) (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (w : A → ℝ) :
    (∑ a, w a * (expanded input step n a).splitVariance) =
      total step (fractionCost step) n w := by
  induction n generalizing w with
  | zero => simp [expanded,Tree.splitVariance,total,fractionCost]
  | succ n ih =>
    rw [total, ← ih, JoinInstruction.sum_pull_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [expanded,Tree.splitVariance,fractionCost]
    ring

omit [MetricSpace X] in
theorem expanded_target_splitVariance (input : A → X) (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (a : A) :
    (expanded input step n a).splitVariance = total step (fractionCost step) n (targetWeight a) := by
  simpa [targetWeight, ite_mul] using expanded_splitVariance input step n (targetWeight a)

/-- Per-layer caps give an upper bound on the total fraction cost, even
when different output branches repeatedly share one gate. -/
theorem fractionCost_le_sum_caps (step : ℕ → A → JoinInstruction A) (η : ℕ → ℝ)
    (n : ℕ) (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hη : ∀ j < n, ∀ i, fractionCost step (j+1) i ≤ η j) :
    total step (fractionCost step) n w ≤ ∑ j ∈ Finset.range n, η j := by
  induction n generalizing w with
  | zero => simp [total,fractionCost]
  | succ n ih =>
    rw [total,Finset.sum_range_succ]
    refine add_le_add (ih _ (JoinInstruction.pull_nonneg _ hw)
      ((JoinInstruction.pull_total _ _).trans hsum) (fun j hj => hη j (Nat.lt_succ_of_lt hj))) ?_
    calc
      _ ≤ ∑ i, w i * η n := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη n (Nat.lt_succ_self n) i) (hw i)
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

omit [Fintype A] [DecidableEq A] in
theorem fractionCost_le_of_near_copy (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A)
    {η : ℝ} (h : (step j i).fraction.val ≤ η ∨ 1-(step j i).fraction.val ≤ η) :
    fractionCost step (j+1) i ≤ η := by
  let t := (step j i).fraction
  change (1-(t : ℝ))*(t : ℝ) ≤ η
  rcases h with h | h
  · exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (sub_le_self 1 t.2.1) t.2.1 : _ ≤ (t : ℝ)).trans h
  · exact (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.mpr t.2.2) : _ ≤ 1-(t : ℝ)).trans h

/-- Replace a join of coincident actual parent values by a copy. -/
noncomputable def trimCoincident (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A) : JoinInstruction A := by
  classical
  let r := step j i
  exact if values g input id step j r.left = values g input id step j r.right
    then ⟨r.left,r.left,⟨0,by norm_num,by norm_num⟩⟩ else r

omit [Fintype A] [DecidableEq A] in
theorem trimCoincident_values (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (a : A) :
    values g input id (trimCoincident g input step) n a = values g input id step n a := by
  classical
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [values,ih,trimCoincident]
    by_cases h : values g input id step n (step n a).left = values g input id step n (step n a).right
    · simp only [h, if_true, Interpolation.interp, g.left, g.same _ (step n a).fraction.2]
    · simp [h]

omit [Fintype A] [DecidableEq A] in
theorem trimCoincident_fraction_eq_zero (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A)
    (h : let r := trimCoincident g input step j i
      values g input id (trimCoincident g input step) j r.left =
        values g input id (trimCoincident g input step) j r.right) :
    (trimCoincident g input step j i).fraction.val = 0 := by
  classical
  dsimp only at h
  simp only [trimCoincident_values] at h
  by_cases he : values g input id step j (step j i).left = values g input id step j (step j i).right
  · simp [trimCoincident,he]
  · exact (he (by simpa only [trimCoincident,if_neg he] using h)).elim

/-- The actual length of a gate's parent chord. -/
def parentDistance (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A) : ℝ :=
  dist (values g input id step j (step j i).left) (values g input id step j (step j i).right)

/-- Count the output mass of gates with appreciable fractions on short,
nonconstant chords. -/
noncomputable def activeShort (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (η L : ℝ) : ℕ → A → ℝ
  | 0, _ => 0
  | j+1, i => if 0 < parentDistance g input step j i ∧ parentDistance g input step j i ≤ L ∧
      η ≤ (step j i).fraction.val ∧ η ≤ 1-(step j i).fraction.val then 1 else 0

private def varianceCost (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) : ℕ → A → ℝ
  | 0 => fun _ => 0
  | j+1 => fun i => splitCost (values g input id step j (step j i).left)
      (values g input id step j (step j i).right) (step j i).fraction

omit [Fintype A] [DecidableEq A] in
private theorem fractionCost_le_activeShort (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) {η L : ℝ} (hη : 0 ≤ η) (hL : 0 < L)
    (htrim : ∀ j i, parentDistance g input step j i = 0 → (step j i).fraction.val = 0)
    (j : ℕ) (i : A) :
    fractionCost step (j+1) i ≤
      η + varianceCost g input step (j+1) i / L^2 + activeShort g input step η L (j+1) i/4 := by
  let t := (step j i).fraction
  let d := parentDistance g input step j i
  let w := (1-(t : ℝ))*(t : ℝ)
  have hd : 0 ≤ d := dist_nonneg
  have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1
  have hcost : 0 ≤ w*d^2/L^2 := by positivity
  have hactive : 0 ≤ activeShort g input step η L (j+1) i := by
    simp only [activeShort]
    split_ifs <;> norm_num
  change w ≤ η + w*d^2/L^2 + activeShort g input step η L (j+1) i/4
  by_cases hz : d = 0
  · have ht := htrim j i hz
    dsimp only [w,t]
    rw [ht,mul_zero]
    positivity
  by_cases hlong : L < d
  · have hsq : L^2 ≤ d^2 := pow_le_pow_left₀ hL.le hlong.le _
    have hb : w ≤ w*d^2/L^2 :=
      (le_div_iff₀ (sq_pos_of_pos hL)).2 (mul_le_mul_of_nonneg_left hsq hw)
    linarith only [hb,hη,hactive]
  by_cases ht : η ≤ (t : ℝ) ∧ η ≤ 1-(t : ℝ)
  · have hi : activeShort g input step η L (j+1) i = 1 :=
      if_pos ⟨lt_of_le_of_ne hd (Ne.symm hz),le_of_not_gt hlong,ht⟩
    rw [hi]
    have hq : w ≤ 1/4 := by dsimp [w]; nlinarith only [sq_nonneg ((t : ℝ)-1/2)]
    linarith only [hq,hη,hcost]
  · push_neg at ht
    have hm : (t : ℝ) ≤ η ∨ 1-(t : ℝ) ≤ η := by
      by_cases h : η ≤ (t : ℝ)
      · exact Or.inr (ht h).le
      · exact Or.inl (le_of_not_ge h)
    have hh := fractionCost_le_of_near_copy step j i hm
    change w ≤ η at hh
    linarith only [hh,hcost,hactive]

private theorem total_fractionCost_le_activeShort (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) {η L : ℝ} (hη : 0 ≤ η) (hL : 0 < L)
    (htrim : ∀ j i, parentDistance g input step j i = 0 → (step j i).fraction.val = 0)
    (n : ℕ) (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    total step (fractionCost step) n w ≤ n*η + total step (varianceCost g input step) n w / L^2 +
      total step (activeShort g input step η L) n w / 4 := by
  induction n generalizing w with
  | zero => simp [total,fractionCost,varianceCost,activeShort]
  | succ n ih =>
    have hbelow := ih _ (JoinInstruction.pull_nonneg (step n) hw)
      ((JoinInstruction.pull_total (step n) w).trans hsum)
    have habove := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (fractionCost_le_activeShort g input step hη hL htrim n i) (hw i)
    simp only [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.sum_mul,hsum,one_mul] at habove
    simp only [total,Nat.cast_succ,add_mul,one_mul,add_div]
    linarith only [hbelow,habove]

/-- A replay with high total split activity must assign substantial mass to
short, genuinely two-parent gates, if its length and initial diameter are
bounded. The normalization excludes joins of coincident parent values. -/
theorem activeShort_gt_of_fraction_budget (g : Interpolation X)
    (hc : LowerSquareComparison g) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (a : A)
    {D η L m : ℝ} (hD : ∀ i, dist (input i) (input a) ≤ D)
    (hη : 0 ≤ η) (hL : 0 < L) (hsmall : (n : ℝ)*η ≤ m/16)
    (hscale : 8*D^2 ≤ L^2*m)
    (htrim : ∀ j i, parentDistance g input step j i = 0 → (step j i).fraction.val = 0)
    (hbudget : m/4 < total step (fractionCost step) n (targetWeight a)) :
    m/4 < total step (activeShort g input step η L) n (targetWeight a) := by
  have hw (i : A) : 0 ≤ targetWeight a i := by
    by_cases h : i = a <;> simp [targetWeight,h]
  have hsum : ∑ i, targetWeight a i = 1 := by simp [targetWeight]
  have hm (n : ℕ) (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ∀ i, 0 ≤ cutWeight step 0 n w i := by
    induction n generalizing w with
    | zero => exact hw
    | succ n ih => exact ih _ (JoinInstruction.pull_nonneg _ hw)
  have hmass : ∑ i, cutWeight step 0 n (targetWeight a) i = 1 :=
    (cutWeight_total step 0 n _).trans hsum
  have hbound := split_variance_le hc input id step (input a) n a
  have henergy : total step (varianceCost g input step) n (targetWeight a) ≤ D^2 := by
    have hb : (∑ i, cutWeight step 0 n (targetWeight a) i * dist (input i) (input a)^2) ≤ D^2 := calc
      _ ≤ ∑ i, cutWeight step 0 n (targetWeight a) i * D^2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (hD i) _) (hm n _ hw i)
      _ = _ := by rw [← Finset.sum_mul,hmass,one_mul]
    dsimp only at hbound
    change total step (varianceCost g input step) n (targetWeight a) + _ ≤ _ at hbound
    simp only [id_eq] at hbound
    linarith only [hbound,hb,sq_nonneg (dist (values g input id step n a) (input a))]
  have hquot : total step (varianceCost g input step) n (targetWeight a)/L^2 ≤ m/8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hL)).2
    exact henergy.trans (by linarith only [hscale])
  have htotal := total_fractionCost_le_activeShort g input step hη hL htrim n _ hw hsum
  linarith only [htotal,hbudget,hquot,hsmall]

/-- Interpret the weighted error budget as a bound on the actual
scheduled value, before compiling or discarding any slots. -/
theorem target_dist_le_total_referenceDefect {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : A → X) (step : ℕ → A → JoinInstruction A)
    (ref : ℕ → A → X) (n : ℕ) (a : A) :
    dist (ref n a) (values g input id step n a) ≤
      total step (referenceDefect g input id step ref) n (targetWeight a) := by
  let e j i := dist (ref j i) (values g input id step j i)
  let cost := referenceDefect g input id step ref
  have hlocal j i : e (j+1) i ≤ cost (j+1) i +
      ((1-(step j i).fraction.val)*e j (step j i).left +
        (step j i).fraction.val*e j (step j i).right) :=
    (dist_triangle _ (g.interp (ref j (step j i).left) (ref j (step j i).right)
      (step j i).fraction) _).trans (add_le_add_left (paired_dist_le_of_lower hc hs _ _ _ _ _) _)
  have hw (i : A) : 0 ≤ targetWeight a i := by
    by_cases h : i = a <;> simp [targetWeight,h]
  have h := weighted_le_total step e cost (fun _ => le_rfl) hlocal n (targetWeight a) hw
  simpa [targetWeight,e,cost] using h

omit [Fintype A] [DecidableEq A] in
/-- Fraction caps are preserved when coincident parents are replaced by copies. -/
theorem trimCoincident_near_copy (g : Interpolation X) (input : A → X)
    (step : ℕ → A → JoinInstruction A) (j : ℕ) (a : A) {η : ℝ} (hη : 0 ≤ η)
    (h : (step j a).fraction.val ≤ η ∨ 1-(step j a).fraction.val ≤ η) :
    (trimCoincident g input step j a).fraction.val ≤ η ∨
      1-(trimCoincident g input step j a).fraction.val ≤ η := by
  classical
  by_cases he : values g input id step j (step j a).left = values g input id step j (step j a).right
  · exact Or.inl (by simpa [trimCoincident,he] using hη)
  · simpa [trimCoincident,he] using h

/-- With unit output mass, pruning always keeps at least one gate per
layer. A linear bound on pruned gates thus bounds the number of cuts. -/
theorem layers_le_gateCount (step : ℕ → A → JoinInstruction A) (n : ℕ)
    (w : A → ℝ) (hsum : ∑ i, w i = 1) : n ≤ gateCount step n w := by
  induction n generalizing w with
  | zero => simp [gateCount]
  | succ n ih =>
    have hcard : 1 ≤ (support w).card := by
      apply Finset.card_pos.mpr
      by_contra hn
      have hz : (∑ i, w i) ≤ 0 := by
        apply Finset.sum_nonpos
        intro i _
        exact le_of_not_gt (fun hi => hn ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩⟩)
      linarith only [hsum,hz]
    rw [gateCount]
    exact Nat.add_le_add (ih _ ((JoinInstruction.pull_total (step n) w).trans hsum)) hcard

/-- An exact radial endpoint near each donor bounds the total replay
defect, with all distances tested on the reference configurations. -/
theorem reference_defect_le_of_endpoint_tolerance {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (ref : ℕ → A → X) (step : ℕ → A → JoinInstruction A) (n : ℕ) (a : A)
    {o : X} {R C : ℝ} (hC : 0 ≤ C) (hsmall : 2*R*C < 1)
    (hball : ∀ j i, dist (ref j i) o ≤ R)
    (hendpoint : ∀ j i, let r := step j i
      ∃ y', g.interp (ref j r.left) y' r.fraction = ref (j+1) i ∧
        dist y' (ref j r.right) ≤ C*(1-r.fraction.val)*dist (ref j r.left) (ref j r.right)^2) :
    total step (referenceDefect g (ref 0) id step ref) n (targetWeight a) ≤
      C/(1-2*R*C)*R^2 := by
  let c := C/(1-2*R*C)
  let V j i := c * dist (ref j i) o^2
  let err := referenceDefect g (ref 0) id step ref
  have hp : 0 < 1-2*R*C := sub_pos.mpr hsmall
  have hc₀ : 0 ≤ c := div_nonneg hC hp.le
  have hstep (j : ℕ) (i : A) : err (j+1) i + V (j+1) i ≤
      (1-(step j i).fraction.val)*V j (step j i).left + (step j i).fraction.val*V j (step j i).right := by
    obtain ⟨y',hy',hd⟩ := hendpoint j i
    have hh := ThreeLive.affordable_replacement_of_close_endpoint hc hs (step j i).fraction hy' hd
    have hpot := mul_le_mul_of_nonneg_left
      (ThreeLive.reference_step_potential hc (hball j (step j i).left)
        (hball j (step j i).right) (hball (j+1) i) (step j i).fraction hh) hc₀
    have heq : c*(1-2*R*C) = C := div_mul_cancel₀ _ hp.ne'
    change err (j+1) i ≤ _ at hh
    simp only [mul_add, ← mul_assoc c (1-2*R*C), heq] at hpot
    dsimp only [V]
    linarith only [hh,hpot]
  have hw (i : A) : 0 ≤ targetWeight a i := by
    by_cases h : i = a <;> simp [targetWeight,h]
  have hmass (k : ℕ) (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) (i : A) :
      0 ≤ cutWeight step 0 k w i := by
    induction k generalizing w with
    | zero => exact hw i
    | succ k ih => exact ih _ (JoinInstruction.pull_nonneg (step (0+k)) hw)
  have hcert := total_add_potential_le step err V (by simp [err,referenceDefect]) hstep n _ hw
  have hsum : (∑ i, cutWeight step 0 n (targetWeight a) i) = 1 := by
    rw [cutWeight_total]
    simp [targetWeight]
  have hstart : (∑ i, cutWeight step 0 n (targetWeight a) i * V 0 i) ≤ c*R^2 := calc
    _ ≤ ∑ i, cutWeight step 0 n (targetWeight a) i * (c*R^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hball 0 i) _) hc₀)
        (hmass n _ hw i)
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  have hfinal : 0 ≤ (∑ i, targetWeight a i * V n i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg hc₀ (sq_nonneg _))
  exact (le_add_of_nonneg_right hfinal).trans (hcert.trans hstart)

end KKM.InterpolationTreeClipping.Oracle.ReplayFlow

namespace KKM.InterpolationSharpness

open ManifoldLength CartanHadamardNormalAtlas
open InterpolationTreeClipping InterpolationTreeClipping.Oracle HullStageDescent
open OscillatoryDepthLowerBound OscillatoryHadamard OscillatoryCollarSplit
open OscillatoryKleinFan (Domain)

set_option maxRecDepth 4096 in
/-- Retain the fraction-variance lower bound of the actual oscillatory
witness when passing from its chart metric to the bundled pinched atlas. -/
theorem hadamard_fraction_variance_witness :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      ∀ m : ℕ, 0 < m →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ T : InterpolationTreeClipping.Tree M, T.LeavesIn S → T.splitVariance ≤ (m : ℝ)/4 →
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (T.value H.interpolation) := by
  obtain ⟨A,hA,hcomparison⟩ := oscillatory_global_comparisons
  obtain ⟨a,ρ,θ,c,ha,hab,_,_,hc,hbound⟩ := sharp_depth_lower_bound_below_with_tree_bounds A hA
  have ha' : a ∈ Icc 0 1 := ⟨ha.le,hab.trans (min_le_right _ _)⟩
  refine ⟨c,hc,?_⟩
  intro K D hK hD hKD m hm
  let s := Real.sqrt (2/K)
  let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
  let δ := θ*(ρ*D/s)/Real.sqrt ((m : ℝ)+1)
  obtain ⟨hδ,hpin,hresult⟩ := hbound K D hK hD hKD m
  have hδ' : δ ∈ Icc 0 1 := ⟨hδ.1.le,hδ.2⟩
  letI : MetricSpace Domain := lengthMetric ha' hδ'
  obtain ⟨g,hchord,hspeed,hcat,_,hsq⟩ :=
    hcomparison a δ ha' hδ' (hab.trans (min_le_left _ _)) hδ.1
  obtain ⟨_,S,hcard,hdiam,N,z,hz,_,_,htree⟩ :=
    @hresult Domain (lengthMetric ha' hδ') (Equiv.refl Domain) g 2 hsq hspeed hcat
      (hasLengthDistance ha' hδ') hchord
  let d := @depthRescaledMetric Domain (lengthMetric ha' hδ') s hs
  letI : MetricSpace Domain := d
  letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
  letI : Dist Domain := d.toDist
  let G := @depthRescaledInterpolation Domain (lengthMetric ha' hδ') g s hs
  let H := rescaledOscillatoryHadamardThreeAtlas hs ha' hδ' hK.le hpin
  have hH := rescaledOscillatoryHadamardThreeAtlas_pinched hs ha' hδ' hK.le hpin
  have he := H.interpolation_eq G
  refine ⟨Domain,Unit,d,H,hH,S,hcard,hdiam,N,z,?_,?_⟩
  · simpa only [he] using hz
  · intro T hT hv
    have hvalue : T.value H.interpolation = T.value G := by
      clear hT hv
      induction T with
      | leaf x => rfl
      | join t l r hl hr => simp only [InterpolationTreeClipping.Tree.value, he, hl, hr]
    rw [hvalue]
    exact htree T hm hT hv

/-- A depth-O(m) target retains a fixed fraction of the oscillatory
separation from all trees of insufficient split activity. -/
theorem linear_depth_fraction_variance_witness :
    ∃ (c : ℝ) (B : ℕ), 0 < c ∧ 3 ≤ B ∧
      ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ, 0 < m →
        ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
          letI : MetricSpace M := d
          H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ z ∈ stage H.interpolation.interp S (B*(m+1)),
              ∀ T : InterpolationTreeClipping.Tree M, T.LeavesIn S → T.splitVariance ≤ (m : ℝ)/4 →
                c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (T.value H.interpolation) := by
  obtain ⟨c,hc,hw⟩ := hadamard_fraction_variance_witness
  let A := (80/3 : ℝ)*Real.sqrt 6
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt ((4*A/c)^2)
  let B := b+3
  have hB : 3 ≤ B := by dsimp [B]; omega
  have hBr : (b : ℝ) ≤ B := by exact_mod_cast (Nat.le_add_right b 3)
  have hBroot : 4*A/c ≤ Real.sqrt (B : ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg B)).2 (hb.le.trans hBr)
  refine ⟨c/2,B,by positivity,hB,?_⟩
  intro K D hK hD hKD m hm
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,hsep⟩ := hw K D hK hD hKD m hm
  letI : MetricSpace M := d
  let g := H.interpolation
  let N' := B*(m+1)
  let Q := closure (hull g.interp S)
  let W := stage g.interp S N'
  let e := c*K*D^3/Real.sqrt ((m : ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hf : S.Finite := finite_of_ncard_ne_zero (by rw [hcard]; decide)
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hcard
    omega
  have hpair x (hx : x ∈ S) y (hy : y ∈ S) :=
    (dist_le_diam_of_mem hf.isBounded hx hy).trans hdiam
  have hn' : 3 ≤ N' := hB.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hzQ : z ∈ Q := subset_closure (mem_iUnion.2 ⟨N,hz⟩)
  have hWQ : W ⊆ Q := fun _ hx => subset_closure (mem_iUnion.2 ⟨N',hx⟩)
  have hW : W.Nonempty := hne.mono (stage_mono _ _ (Nat.zero_le N'))
  have hbQ : Bornology.IsBounded Q := Metric.isBounded_iff.2 ⟨D,closure_hull_dist_le hpair⟩
  have hfin := hausdorffEdist_ne_top_of_nonempty_of_bounded ⟨z,hzQ⟩ hW hbQ (hbQ.subset hWQ)
  have hupper := hadamard_depth_upper_at_depth H hK.le hD.le hne
    (H.sectionalBoundsOn hpin _) hpair N' hn'
  have hr : Real.sqrt (B : ℝ)*Real.sqrt ((m : ℝ)+1) ≤ Real.sqrt ((N' : ℝ)+1) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg B)]
    apply Real.sqrt_le_sqrt
    simp only [N', Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have hden : (4*A/c)*Real.sqrt ((m : ℝ)+1) ≤ Real.sqrt ((N' : ℝ)+1) :=
    (mul_le_mul_of_nonneg_right hBroot (Real.sqrt_nonneg _)).trans hr
  have happrox : hausdorffDist W Q ≤ e/4 := calc
    _ ≤ A*K*D^3/Real.sqrt ((N' : ℝ)+1) := hupper.trans (min_le_right _ _)
    _ ≤ A*K*D^3/((4*A/c)*Real.sqrt ((m : ℝ)+1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by dsimp only [e]; field_simp [hc.ne',hA.ne',Real.sqrt_ne_zero'.2 (by positivity : 0 < (m : ℝ)+1)]; ring
  have hnear : infDist z W ≤ e/4 :=
    (infDist_le_hausdorffDist_of_mem hzQ hfin).trans (by rwa [hausdorffDist_comm])
  obtain ⟨z',hz',hzdist⟩ := (infDist_lt_iff hW).1 (show infDist z W < e/2 by linarith)
  refine ⟨M,ι,d,H,hpin,S,hcard,hdiam,z',hz',?_⟩
  intro T hT hv
  have ht := hsep T hT hv
  have htri := dist_triangle z z' (T.value g)
  change e ≤ _ at ht
  change c/2*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z' (T.value g)
  rw [show c/2*K*D^3/Real.sqrt ((m : ℝ)+1) = e/2 by dsimp [e]; ring]
  linarith only [ht,htri,hzdist]

/-- Any three-slot replay reaching the depth-O(m) witness below its
separation scale has large split activity. If it uses at most a fixed
multiple of m layers, appreciable mass must pass through genuinely mixed
joins of length on the scale D/sqrt(m) or shorter. -/
theorem pinched_short_donor_budget :
    ∃ (c : ℝ) (B : ℕ), 0 < c ∧ 3 ≤ B ∧
      ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ, 0 < m →
        ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
          letI : MetricSpace M := d
          H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ z ∈ stage H.interpolation.interp S (B*(m+1)),
              ∀ (input : Fin 3 → M), range input = S →
              ∀ (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3),
                let g := H.interpolation
                let s := ReplayFlow.trimCoincident g input step
                dist z (ReplayFlow.values g input id step n a) < c*K*D^3/Real.sqrt ((m : ℝ)+1) →
                (m : ℝ)/4 < ReplayFlow.total s (ReplayFlow.fractionCost s) n (ReplayFlow.targetWeight a) ∧
                  ∀ η L : ℝ, 0 ≤ η → 0 < L → (n : ℝ)*η ≤ (m : ℝ)/16 →
                    8*D^2 ≤ L^2*(m : ℝ) →
                    (m : ℝ)/4 < ReplayFlow.total s (ReplayFlow.activeShort g input s η L)
                      n (ReplayFlow.targetWeight a) := by
  obtain ⟨c,B,hc,hB,hw⟩ := linear_depth_fraction_variance_witness
  refine ⟨c,B,hc,hB,?_⟩
  intro K D hK hD hKD m hm
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,z,hz,hsep⟩ := hw K D hK hD hKD m hm
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  obtain ⟨hcompare,_⟩ : SquareComparison H.interpolation K ∧ EndpointSpeed H.interpolation :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
      (H.sectionalBoundsOn hpin univ)
  refine ⟨M,ι,d,H,hpin,S,hcard,hdiam,z,hz,?_⟩
  intro input hinput step n a g s herr
  have hf : Bornology.IsBounded S := hinput ▸ (Set.finite_range input).isBounded
  have hD' (i : Fin 3) : dist (input i) (input a) ≤ D :=
    (dist_le_diam_of_mem hf (hinput ▸ ⟨i,rfl⟩) (hinput ▸ ⟨a,rfl⟩)).trans hdiam
  have hb : (m : ℝ)/4 < ReplayFlow.total s (ReplayFlow.fractionCost s) n (ReplayFlow.targetWeight a) := by
    by_contra! h
    rw [← ReplayFlow.expanded_target_splitVariance input s] at h
    have ht := hsep (ReplayFlow.expanded input s n a) (hinput ▸ ReplayFlow.expanded_leaves input s n a) h
    rw [ReplayFlow.expanded_value, ReplayFlow.trimCoincident_values] at ht
    exact (not_lt_of_ge ht) herr
  refine ⟨hb, fun η L hη hL hsmall hscale => ?_⟩
  refine ReplayFlow.activeShort_gt_of_fraction_budget g hcompare.lower input s n a hD'
    hη hL hsmall hscale (fun j i h => ?_) hb
  exact ReplayFlow.trimCoincident_fraction_eq_zero g input step j i (dist_eq_zero.mp h)

/-- The same pinched witness rules out reference certificates whose replay
has too little minority fraction across its cuts. Copies and unequal
minority caps at different cuts are included. -/
theorem pinched_near_copy_reference_obstruction :
    ∃ (c : ℝ) (B : ℕ), 0 < c ∧ 3 ≤ B ∧
      ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ, 0 < m →
        ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
          letI : MetricSpace M := d
          H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ z ∈ stage H.interpolation.interp S (B*(m+1)),
              ∀ (ref : ℕ → Fin 3 → M), range (ref 0) = S →
              ∀ (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3) (η : ℕ → ℝ),
                ref n a = z → (∀ j < n, 0 ≤ η j) →
                (∀ j < n, ∀ i, (step j i).fraction.val ≤ η j ∨ 1-(step j i).fraction.val ≤ η j) →
                (∑ j ∈ Finset.range n, η j) ≤ (m : ℝ)/4 →
                let gap := c*K*D^3/Real.sqrt ((m : ℝ)+1)
                gap ≤ ReplayFlow.total step (ReplayFlow.referenceDefect H.interpolation (ref 0) id step ref)
                    n (ReplayFlow.targetWeight a) ∧
                  ∀ (o : M) (R C : ℝ), 0 ≤ C → 2*R*C < 1 →
                    (∀ j i, dist (ref j i) o ≤ R) →
                    (∀ j i, let r := step j i
                      ∃ y', H.interpolation.interp (ref j r.left) y' r.fraction = ref (j+1) i ∧
                        dist y' (ref j r.right) ≤ C*(1-r.fraction.val)*dist (ref j r.left) (ref j r.right)^2) →
                    gap ≤ C/(1-2*R*C)*R^2 := by
  obtain ⟨c,B,hc,hB,hw⟩ := pinched_short_donor_budget
  refine ⟨c,B,hc,hB,?_⟩
  intro K D hK hD hKD m hm
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,z,hz,hbudget⟩ := hw K D hK hD hKD m hm
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  obtain ⟨hcompare,hs⟩ : SquareComparison H.interpolation K ∧ EndpointSpeed H.interpolation :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
      (H.sectionalBoundsOn hpin univ)
  refine ⟨M,ι,d,H,hpin,S,hcard,hdiam,z,hz,?_⟩
  intro ref hinput step n a η hterminal hη hnear hsum
  let s := ReplayFlow.trimCoincident H.interpolation (ref 0) step
  have hnon (i : Fin 3) : 0 ≤ ReplayFlow.targetWeight a i := by
    by_cases h : i = a <;> simp [ReplayFlow.targetWeight,h]
  have hcap (j : ℕ) (hj : j < n) (i : Fin 3) : ReplayFlow.fractionCost s (j+1) i ≤ η j :=
    ReplayFlow.fractionCost_le_of_near_copy s j i
      (ReplayFlow.trimCoincident_near_copy _ _ _ j i (hη j hj) (hnear j hj i))
  have hsmall := (ReplayFlow.fractionCost_le_sum_caps s η n _ hnon
      (by simp [ReplayFlow.targetWeight]) hcap).trans hsum
  have hdist := ReplayFlow.target_dist_le_total_referenceDefect hcompare.lower hs (ref 0) step ref n a
  rw [hterminal] at hdist
  let gap := c*K*D^3/Real.sqrt ((m : ℝ)+1)
  have hlow : gap ≤ ReplayFlow.total step
      (ReplayFlow.referenceDefect H.interpolation (ref 0) id step ref) n (ReplayFlow.targetWeight a) := by
    by_contra! h
    exact (not_lt_of_ge hsmall) (hbudget (ref 0) hinput step n a (hdist.trans_lt h)).1
  exact ⟨hlow, fun _ _ _ hC hsmall hball hendpoint =>
    hlow.trans (ReplayFlow.reference_defect_le_of_endpoint_tolerance hcompare.lower hs
      ref step n a hC hsmall hball hendpoint)⟩

end KKM.InterpolationSharpness

namespace KKM.InterpolationSharpness

open ManifoldLength CartanHadamardNormalAtlas
open InterpolationTreeClipping InterpolationTreeClipping.Oracle HullStageDescent
open OscillatoryDepthLowerBound OscillatoryHadamard OscillatoryCollarSplit
open OscillatoryKleinFan (Domain)

set_option maxRecDepth 4096 in
/-- The explicit oscillatory witness separates all shared replays within the cubic
gate budget. The register set is arbitrary and endpoint copies are free. -/
theorem hadamard_cubic_gate_lower_bound :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      ∀ m : ℕ, 0 < m →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ depth : ℕ, ∃ z ∈ stage H.interpolation.interp S depth,
            ∀ {J : Type} [Fintype J] [DecidableEq J] (input : J → M)
              (step : ℕ → J → JoinInstruction J) (n : ℕ) (out : J),
              (∀ i, input i ∈ S) → 4 * (ReplayFlow.mixingGateCount step n : ℝ)^2 ≤ (m : ℝ)^3 →
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (ReplayFlow.values H.interpolation input id step n out) := by
  obtain ⟨A,hA,hcomparison⟩ := oscillatory_global_comparisons
  obtain ⟨a,ρ,θ,c,ha,hab,_,_,hc,hbound⟩ := sharp_depth_lower_bound_below_with_gate_bounds A hA
  have ha' : a ∈ Icc 0 1 := ⟨ha.le,hab.trans (min_le_right _ _)⟩
  refine ⟨c,hc,?_⟩
  intro K D hK hD hKD m hm
  let s := Real.sqrt (2/K)
  let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
  let δ := θ*(ρ*D/s)/Real.sqrt ((m : ℝ)+1)
  obtain ⟨hδ,hpin,hresult⟩ := hbound K D hK hD hKD m
  have hδ' : δ ∈ Icc 0 1 := ⟨hδ.1.le,hδ.2⟩
  letI : MetricSpace Domain := lengthMetric ha' hδ'
  obtain ⟨g,hchord,hspeed,hcat,_,hsq⟩ :=
    hcomparison a δ ha' hδ' (hab.trans (min_le_left _ _)) hδ.1
  obtain ⟨_,S,hcard,hdiam,N,z,hz,_,_,_,hgate⟩ :=
    @hresult Domain (lengthMetric ha' hδ') (Equiv.refl Domain) g 2 hsq hspeed hcat
      (hasLengthDistance ha' hδ') hchord
  let d := @depthRescaledMetric Domain (lengthMetric ha' hδ') s hs
  letI : MetricSpace Domain := d
  letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
  letI : Dist Domain := d.toDist
  let G := @depthRescaledInterpolation Domain (lengthMetric ha' hδ') g s hs
  let H := rescaledOscillatoryHadamardThreeAtlas hs ha' hδ' hK.le hpin
  have hH := rescaledOscillatoryHadamardThreeAtlas_pinched hs ha' hδ' hK.le hpin
  have he := H.interpolation_eq G
  refine ⟨Domain,Unit,d,H,hH,S,hcard,hdiam,N,z,?_,?_⟩
  · simpa only [he] using hz
  · intro J _ _ input step n out hinput hcount
    have heval (j : ℕ) (i : J) :
        ReplayFlow.values H.interpolation input id step j i =
          ReplayFlow.values G input id step j i := by
      induction j generalizing i with
      | zero => rfl
      | succ j ih => simp only [ReplayFlow.values, he, ih]
    rw [heval]
    exact hgate input step n out hm hinput hcount

/-- In the pinched class the number of mixed joins needed at accuracy ε
is at least a fixed multiple of ((KD^3/\varepsilon)^3). -/
theorem hadamard_gate_lower_bound_at_accuracy :
    ∃ c > (0 : ℝ), ∀ (K D ε : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      0 < ε → ε ≤ c*K*D^3/4 →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ depth : ℕ, ∃ z ∈ stage H.interpolation.interp S depth,
            ∀ {J : Type} [Fintype J] [DecidableEq J] (input : J → M)
              (step : ℕ → J → JoinInstruction J) (n : ℕ) (out : J),
              (∀ i, input i ∈ S) →
              dist z (ReplayFlow.values H.interpolation input id step n out) ≤ ε →
              (c*K*D^3/(4*ε))^3/2 < (ReplayFlow.mixingGateCount step n : ℝ) := by
  obtain ⟨c,hc,H⟩ := hadamard_cubic_gate_lower_bound
  refine ⟨c,hc,?_⟩
  intro K D ε hK hD hKD hε hsmall
  let x := c*K*D^3/(4*ε)
  let m := ⌈x^2⌉₊
  have hx : 1 ≤ x := (le_div_iff₀ (by positivity)).2 (by linarith only [hsmall])
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hxm : x^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 0 < m := by
    by_contra! hh
    have he : m = 0 := by omega
    rw [he, Nat.cast_zero] at hxm
    nlinarith only [hxm, hx, sq_nonneg (x-1)]
  have hm' : (m : ℝ) < x^2+1 := Nat.ceil_lt_add_one (sq_nonneg x)
  have hr : Real.sqrt ((m : ℝ)+1) ≤ 2*x := by
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*x)
    rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ)+1)]
    nlinarith only [hm', hx, sq_nonneg (x-1)]
  have hgap : 2*ε ≤ c*K*D^3/Real.sqrt ((m : ℝ)+1) := calc
    _ = c*K*D^3/(2*x) := by
      dsimp only [x]
      field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hr
  obtain ⟨M,ι,d,atlas,hpin,S,hcard,hdiam,N,z,hz,hsep⟩ := H K D hK hD hKD m hm
  letI : MetricSpace M := d
  refine ⟨M,ι,d,atlas,hpin,S,hcard,hdiam,N,z,hz,?_⟩
  intro J _ _ input step n out hin hout
  change x^3/2 < _
  apply lt_of_not_ge
  intro hgate
  have hbudget : 4 * (ReplayFlow.mixingGateCount step n : ℝ)^2 ≤ (m : ℝ)^3 := calc
    _ ≤ 4*(x^3/2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hgate _) (by norm_num)
    _ = (x^2)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hxm _
  linarith only [hgap.trans ((hsep input step n out hin hbudget).trans hout), hε]

end KKM.InterpolationSharpness
