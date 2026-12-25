import InterpolationGateBudget
import InterpolationManifoldExactQueries
import OscillatoryPaperSharpness

/-! Consistent weights and a sparse compilation theorem for a shared replay. -/

open scoped unitInterval BigOperators
open Set Metric

namespace KKM.InterpolationTreeClipping.Oracle

noncomputable section

namespace JoinInstruction

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Remove unused parent references at interpolation fractions zero and one. -/
private def trim (s : JoinInstruction A) : JoinInstruction A :=
  ⟨if (s.fraction : ℝ) = 1 then s.right else s.left,
    if (s.fraction : ℝ) = 0 then s.left else s.right, s.fraction⟩

omit [Fintype A] [DecidableEq A] in
private theorem trim_interp {X : Type*} [MetricSpace X] (g : Interpolation X)
    (u : A → X) (s : JoinInstruction A) :
    g.interp (u s.trim.left) (u s.trim.right) s.trim.fraction =
      g.interp (u s.left) (u s.right) s.fraction := by
  by_cases hz : (s.fraction : ℝ) = 0
  · have hn : (s.fraction : ℝ) ≠ 1 := by rw [hz]; norm_num
    simp only [trim, hz, hn, if_true, if_false, zero_ne_one, Interpolation.interp, g.left]
  by_cases ho : (s.fraction : ℝ) = 1
  · simp only [trim, hz, ho, if_true, if_false, one_ne_zero, Interpolation.interp, g.right]
  · simp [trim, hz, ho]

private theorem pull_pos_left (step : A → JoinInstruction A) {w : A → ℝ}
    (hw : ∀ b, 0 ≤ w b) {b : A} (hb : 0 < w b) (ht : (step b).fraction.val < 1) :
    0 < pull step w (step b).left := by
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => w i * ((if (step i).left = (step b).left then (1 : ℝ) - (step i).fraction else 0) +
      (if (step i).right = (step b).left then (step i).fraction.val else 0)))
    (fun i _ => by
      apply mul_nonneg (hw i)
      apply add_nonneg
      · split_ifs <;> first | exact sub_nonneg.mpr (step i).fraction.2.2 | exact le_rfl
      · split_ifs <;> first | exact (step i).fraction.2.1 | exact le_rfl)
    (Finset.mem_univ b)
  simp only [if_pos rfl] at hle
  apply lt_of_lt_of_le _ hle
  apply mul_pos hb
  have hn : 0 ≤ (if (step b).right = (step b).left then (step b).fraction.val else 0) := by
    split_ifs <;> first | exact (step b).fraction.2.1 | exact le_rfl
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) hn

private theorem pull_pos_right (step : A → JoinInstruction A) {w : A → ℝ}
    (hw : ∀ b, 0 ≤ w b) {b : A} (hb : 0 < w b) (ht : 0 < (step b).fraction.val) :
    0 < pull step w (step b).right := by
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => w i * ((if (step i).left = (step b).right then (1 : ℝ) - (step i).fraction else 0) +
      (if (step i).right = (step b).right then (step i).fraction.val else 0)))
    (fun i _ => by
      apply mul_nonneg (hw i)
      apply add_nonneg
      · split_ifs <;> first | exact sub_nonneg.mpr (step i).fraction.2.2 | exact le_rfl
      · split_ifs <;> first | exact (step i).fraction.2.1 | exact le_rfl)
    (Finset.mem_univ b)
  simp only [if_pos rfl] at hle
  apply lt_of_lt_of_le _ hle
  apply mul_pos hb
  have hn : 0 ≤ (if (step b).left = (step b).right then 1 - (step b).fraction.val else 0) := by
    split_ifs <;> first | exact sub_nonneg.mpr (step b).fraction.2.2 | exact le_rfl
  exact add_pos_of_nonneg_of_pos hn ht

private theorem pull_pos_trim (step : A → JoinInstruction A) {w : A → ℝ}
    (hw : ∀ b, 0 ≤ w b) {b : A} (hb : 0 < w b) :
    0 < pull step w (step b).trim.left ∧ 0 < pull step w (step b).trim.right := by
  have hL (h : (step b).fraction.val < 1) := pull_pos_left step hw hb h
  have hR (h : 0 < (step b).fraction.val) := pull_pos_right step hw hb h
  constructor
  · by_cases h : (step b).fraction.val = 1
    · simpa only [trim, h, if_true] using hR (by rw [h]; norm_num)
    · simpa only [trim, h, if_false] using hL (lt_of_le_of_ne (step b).fraction.2.2 h)
  · by_cases h : (step b).fraction.val = 0
    · simpa only [trim, h, if_true] using hL (by rw [h]; norm_num)
    · simpa only [trim, h, if_false] using hR (lt_of_le_of_ne (step b).fraction.2.1 (Ne.symm h))

end JoinInstruction

namespace ReplayFlow

open JoinInstruction

variable {ι A : Type} [Fintype A] [DecidableEq A]

/-- The positive mass indices of a single cut. -/
def support (w : A → ℝ) : Finset A := Finset.univ.filter fun a => 0 < w a

/-- Count the distinct positive mass gates over all layers. Input slots are free. -/
def gateCount (step : ℕ → A → JoinInstruction A) : ℕ → (A → ℝ) → ℕ
  | 0, _ => 0
  | m+1, w => gateCount step m (pull (step m) w) + (support w).card

/-- A bound on the number of positive mass gates at every cut above the inputs. -/
def HasWidth (step : ℕ → A → JoinInstruction A) (B : ℕ) : ℕ → (A → ℝ) → Prop
  | 0, _ => True
  | m+1, w => HasWidth step B m (pull (step m) w) ∧ (support w).card ≤ B

theorem gateCount_le_of_width (step : ℕ → A → JoinInstruction A) {B m : ℕ} {w : A → ℝ}
    (h : HasWidth step B m w) : gateCount step m w ≤ m * B := by
  induction m generalizing w with
  | zero => simp [gateCount]
  | succ m ih =>
    exact (Nat.add_le_add (ih h.1) h.2).trans_eq (Nat.succ_mul m B).symm

variable {X : Type*} [MetricSpace X]


/-- Compile just the positive mass part of the replay. For a zero fraction,
the unused reference can be redirected to the used parent. -/
theorem exists_live_program (g : Interpolation X) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (m : ℕ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ P : JoinProgram ι ↥(support w), P.gateCount = gateCount step m w ∧
      ∀ a, P.eval g input a = values g input seed step m a := by
  induction m generalizing w with
  | zero => exact ⟨.inputs (fun a => seed a), rfl, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨P, hcount, heval⟩ := ih (pull (step m) w) (pull_nonneg (step m) hw)
    have hp (a : ↥(support w)) := JoinInstruction.pull_pos_trim (step m) hw
      (show 0 < w a from (Finset.mem_filter.1 a.property).2)
    let ins (a : ↥(support w)) : JoinInstruction ↥(support (pull (step m) w)) :=
      ⟨⟨(step m a).trim.left, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp a).1⟩⟩,
        ⟨(step m a).trim.right, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp a).2⟩⟩,
        (step m a).fraction⟩
    refine ⟨.layer P ins, ?_, ?_⟩
    · simp only [JoinProgram.gateCount, gateCount, hcount, Fintype.card_coe]
    · intro a
      simp only [JoinProgram.eval, values, heval, ins]
      exact JoinInstruction.trim_interp g _ (step m a)

/-- The weighted sum of local errors, using the weights induced by the replay. -/
def total (step : ℕ → A → JoinInstruction A) (cost : ℕ → A → ℝ) : ℕ → (A → ℝ) → ℝ
  | 0, w => ∑ a, w a * cost 0 a
  | m+1, w => total step cost m (pull (step m) w) + ∑ a, w a * cost (m+1) a

/-- A local scalar inequality pushes through the actual cut weights. -/
theorem weighted_le_total (step : ℕ → A → JoinInstruction A) (e cost : ℕ → A → ℝ)
    (h0 : ∀ a, e 0 a ≤ cost 0 a)
    (hstep : ∀ m a, e (m+1) a ≤ cost (m+1) a +
      ((1 - (step m a).fraction) * e m (step m a).left +
        (step m a).fraction * e m (step m a).right))
    (m : ℕ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a, w a * e m a ≤ total step cost m w := by
  induction m generalizing w with
  | zero => exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h0 a) (hw a)
  | succ m ih =>
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hstep m a) (hw a)
    have heq :
        (∑ b, w b * (cost (m+1) b +
          ((1 - (step m b).fraction) * e m (step m b).left +
            (step m b).fraction * e m (step m b).right))) =
        (∑ b, w b * cost (m+1) b) + (∑ a, pull (step m) w a * e m a) := by
      rw [sum_pull_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      exact mul_add _ _ _
    rw [heq] at h
    calc
      _ ≤ _ := h
      _ = (∑ a, pull (step m) w a * e m a) + ∑ b, w b * cost (m+1) b := add_comm _ _
      _ ≤ total step cost (m+1) w :=
        add_le_add_right (ih (pull (step m) w) (pull_nonneg (step m) hw)) _

/-- The per-gate defect of the prescribed reference points. -/
def referenceDefect (g : Interpolation X) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (ref : ℕ → A → X) : ℕ → A → ℝ
  | 0, i => dist (ref 0 i) (input (seed i))
  | j+1, i => dist (ref (j+1) i)
    (g.interp (ref j (step j i).left) (ref j (step j i).right) (step j i).fraction)

/-- Compile a bounded width replay and charge errors only with the weights
induced by the chosen interpolation fractions. -/
theorem exists_target_replay {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) (seed : A → ι) (step : ℕ → A → JoinInstruction A)
    (ref : ℕ → A → X) (m : ℕ) (a : A) {B : ℕ} {ε : ℝ}
    (hwidth : HasWidth step B m (targetWeight a))
    (herror : total step (referenceDefect g input seed step ref) m (targetWeight a) ≤ ε) :
    ∃ P : JoinProgram ι ↥(support (targetWeight a)), P.gateCount ≤ m * B ∧
      ∀ i, dist (ref m a) (P.eval g input i) ≤ ε := by
  have hnon : ∀ i, 0 ≤ targetWeight a i := by
    intro i
    unfold targetWeight
    split_ifs <;> norm_num
  obtain ⟨P, hP, heval⟩ := exists_live_program g input seed step m _ hnon
  refine ⟨P, hP.le.trans (gateCount_le_of_width step hwidth), ?_⟩
  intro i
  have hi : i.val = a := by
    have h := (Finset.mem_filter.1 i.property).2
    by_contra hne
    simp [targetWeight, hne] at h
  let e k j := dist (ref k j) (values g input seed step k j)
  let cost := referenceDefect g input seed step ref
  have hlocal k j : e (k+1) j ≤ cost (k+1) j +
      ((1 - (step k j).fraction) * e k (step k j).left +
        (step k j).fraction * e k (step k j).right) := by
    exact (dist_triangle _ (g.interp (ref k (step k j).left) (ref k (step k j).right)
      (step k j).fraction) _).trans (add_le_add_left (paired_dist_le_of_lower hc hs _ _ _ _ _) _)
  have h := weighted_le_total step e cost (fun _ => le_rfl) hlocal m (targetWeight a) hnon
  rw [heval, hi]
  change total step cost m (targetWeight a) ≤ ε at herror
  exact (show e m a ≤ total step cost m (targetWeight a) by simpa [targetWeight] using h).trans herror

end ReplayFlow
end
end KKM.InterpolationTreeClipping.Oracle


namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

open scoped unitInterval BigOperators
open Set Metric HullStageDescent JoinInstruction

noncomputable section

variable {ι A : Type} [Fintype A] [DecidableEq A]
variable {X : Type*} [MetricSpace X]

/-- A charge paid by a decrease in a scalar potential telescopes with the
weights determined by the selected joins. -/
theorem total_add_potential_le (step : ℕ → A → JoinInstruction A) (cost V : ℕ → A → ℝ)
    (h0 : ∀ a, cost 0 a ≤ 0)
    (hstep : ∀ m a, cost (m+1) a + V (m+1) a ≤
      (1 - (step m a).fraction) * V m (step m a).left +
        (step m a).fraction * V m (step m a).right)
    (m : ℕ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    total step cost m w + ∑ a, w a * V m a ≤
      ∑ a, cutWeight step 0 m w a * V 0 a := by
  induction m generalizing w with
  | zero =>
    have hz : (∑ a, w a * cost 0 a) ≤ 0 := by
      exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hw a) (h0 a)
    exact add_le_of_nonpos_left hz
  | succ m ih =>
    have h : (∑ a, w a * cost (m+1) a) + ∑ a, w a * V (m+1) a ≤
        ∑ a, pull (step m) w a * V m a := by
      rw [sum_pull_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hstep m a) (hw a)
    rw [total, add_assoc, cutWeight, zero_add]
    exact (add_le_add_left h _).trans (ih (pull (step m) w) (pull_nonneg (step m) hw))

/-- Use actual squared distances as the potential. A shared gate's CAT(0)
split variance is charged with its collected mass. -/
theorem split_variance_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (input : ι → X) (seed : A → ι) (step : ℕ → A → JoinInstruction A)
    (o : X) (m : ℕ) (a : A) :
    let cost : ℕ → A → ℝ
      | 0 => fun _ => 0
      | j+1 => fun i => splitCost (values g input seed step j (step j i).left)
        (values g input seed step j (step j i).right) (step j i).fraction
    total step cost m (targetWeight a) + dist (values g input seed step m a) o ^ 2 ≤
      ∑ i, cutWeight step 0 m (targetWeight a) i * dist (input (seed i)) o ^ 2 := by
  dsimp only
  let cost : ℕ → A → ℝ
    | 0 => fun _ => 0
    | j+1 => fun i => splitCost (values g input seed step j (step j i).left)
      (values g input seed step j (step j i).right) (step j i).fraction
  let V j i := dist (values g input seed step j i) o ^ 2
  have hstep (j : ℕ) (i : A) : cost (j+1) i + V (j+1) i ≤
      (1 - (step j i).fraction) * V j (step j i).left +
      (step j i).fraction * V j (step j i).right := by
    exact (le_sub_iff_add_le.mp (hc o _ _ (step j i).fraction))
  have hw (i : A) : 0 ≤ targetWeight a i := by
    by_cases h : i = a <;> simp [targetWeight,h]
  have h := total_add_potential_le step cost V (fun _ => le_rfl) hstep m (targetWeight a) hw
  have he : (∑ i, targetWeight a i * V m i) = V m a := by simp [targetWeight]
  rw [he] at h
  exact h

/-- Charge each local replay defect to a fixed multiple of the split variance.
The result uses at most B gates per layer and stays within the initial squared-radius budget. -/
theorem exists_target_replay_of_variance {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) (seed : A → ι) (step : ℕ → A → JoinInstruction A)
    (ref : ℕ → A → X) (o : X) (m : ℕ) (a : A) {B : ℕ} {C R : ℝ}
    (hC : 0 ≤ C) (hseed : ∀ i, dist (input (seed i)) o ≤ R)
    (hwidth : HasWidth step B m (targetWeight a))
    (h0 : ∀ i, ref 0 i = input (seed i))
    (hlocal : ∀ j i, referenceDefect g input seed step ref (j+1) i ≤ C *
      splitCost (values g input seed step j (step j i).left)
        (values g input seed step j (step j i).right) (step j i).fraction) :
    ∃ P : JoinProgram ι ↥(support (targetWeight a)), P.gateCount ≤ m * B ∧
      ∀ i, dist (ref m a) (P.eval g input i) ≤ C * R ^ 2 := by
  let V j i := C * dist (values g input seed step j i) o ^ 2
  have hbase (i : A) : referenceDefect g input seed step ref 0 i ≤ 0 := by
    simp [referenceDefect, h0 i]
  have hstep j i :
      referenceDefect g input seed step ref (j+1) i + V (j+1) i ≤
        (1 - (step j i).fraction) * V j (step j i).left +
        (step j i).fraction * V j (step j i).right := by
    refine (add_le_add_right (hlocal j i) _).trans ?_
    have h := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp (hc o
      (values g input seed step j (step j i).left) (values g input seed step j (step j i).right)
      (step j i).fraction)) hC
    dsimp only [V, values]
    linarith only [h]
  have hw (i : A) : 0 ≤ targetWeight a i := by
    by_cases h : i = a <;> simp [targetWeight,h]
  have hmass_nonneg (k d : ℕ) {w : A → ℝ} (hw : ∀ i, 0 ≤ w i) (i : A) :
      0 ≤ cutWeight step k d w i := by
    induction d generalizing w with
    | zero => exact hw i
    | succ d ih => exact ih (pull_nonneg (step (k+d)) hw)
  have hpot := total_add_potential_le step _ V hbase hstep m (targetWeight a) hw
  have hterminal : (∑ i, targetWeight a i * V m i) = V m a := by simp [targetWeight]
  have hmass : ∑ i, cutWeight step 0 m (targetWeight a) i = 1 := by
    rw [cutWeight_total]
    simp [targetWeight]
  have hinitial : ∑ i, cutWeight step 0 m (targetWeight a) i * V 0 i ≤ C * R^2 := calc
    _ ≤ ∑ i, cutWeight step 0 m (targetWeight a) i * (C * R^2) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hseed i) _) hC)
        (hmass_nonneg 0 m hw i)
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]
  rw [hterminal] at hpot
  have hfinal : 0 ≤ V m a := mul_nonneg hC (sq_nonneg _)
  have herr := (le_add_of_nonneg_right hfinal).trans (hpot.trans hinitial)
  exact exists_target_replay hc hs input seed step ref m a hwidth herr

/-- Once the live cut values lie in a segment-closed set, the live suffix
values remain there. This uses the actual positive mass parents. -/
theorem live_mem_of_cut_mem {g : Interpolation X} (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) {U : Set X} (hU : SegmentClosed g.interp U)
    (k d : ℕ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hcut : ∀ a, 0 < cutWeight step k d w a → values g input seed step k a ∈ U) :
    ∀ a, 0 < w a → values g input seed step (k+d) a ∈ U := by
  induction d generalizing w with
  | zero => exact hcut
  | succ d ih =>
    intro a ha
    have hlower := ih (pull (step (k+d)) w) (pull_nonneg (step (k+d)) hw) hcut
    have hp := JoinInstruction.pull_pos_trim (step (k+d)) hw ha
    change g.interp (values g input seed step (k+d) (step (k+d) a).left)
      (values g input seed step (k+d) (step (k+d) a).right) (step (k+d) a).fraction ∈ U
    rw [← JoinInstruction.trim_interp g (values g input seed step (k+d)) (step (k+d) a)]
    exact hU _ (hlower _ hp.1) _ (hlower _ hp.2) _

omit [Fintype A] [DecidableEq A] in
private theorem values_mem_stage {g : Interpolation X} (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (m : ℕ) (i : A) :
    values g input seed step m i ∈ stage g.interp (range input) m := by
  induction m generalizing i with
  | zero => exact ⟨seed i, rfl⟩
  | succ m ih =>
    exact Or.inr ⟨_, ih (step m i).left, _, ih (step m i).right, _, rfl⟩

open private reverse_interp from InterpolationCurvatureDepth in
private theorem chord_segmentClosed {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (x y : X) : SegmentClosed g.interp (range (g.interp x y)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ u
  have forward (s t u : I) (hst : s.val ≤ t.val) :
      g.interp (g.interp x y s) (g.interp x y t) u ∈ range (g.interp x y) := by
    let a : ℝ := (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)
    have ha₀ : 0 ≤ a := add_nonneg
      (mul_nonneg (sub_nonneg.mpr u.2.2) s.2.1) (mul_nonneg u.2.1 t.2.1)
    have ha₁ : a ≤ 1 := by
      have h := add_le_add (mul_le_mul_of_nonneg_left s.2.2 (sub_nonneg.mpr u.2.2))
        (mul_le_mul_of_nonneg_left t.2.2 u.2.1)
      dsimp only [a]
      linarith only [h]
    exact ⟨⟨a, ha₀, ha₁⟩, (g.subsegment x y s.2 t.2 hst u.2).symm⟩
  rcases le_total s.val t.val with h | h
  · exact forward s t u h
  · rw [reverse_interp hc hs]
    exact forward t s _ h

/-- If at most two values remain at cut k, the rest of the replay stays on
their chord and cannot progress past the next hull stage. -/
theorem target_mem_stage_of_two_live {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (k d : ℕ) (a : A)
    (hsmall : (support (cutWeight step k d (targetWeight a))).card ≤ 2) :
    values g input seed step (k+d) a ∈ stage g.interp (range input) (k+1) := by
  let s := support (cutWeight step k d (targetWeight a))
  obtain ⟨b,c,hbc⟩ : ∃ b c : A, s ⊆ {b,c} := by
    change s.card ≤ 2 at hsmall
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
    · exact ⟨a,a,by rw [Finset.card_eq_zero.1 h]; exact Finset.empty_subset _⟩
    · obtain ⟨b,hb⟩ := Finset.card_eq_one.1 h
      exact ⟨b,b,by rw [hb]; simp⟩
    · obtain ⟨b,c,_,hbc⟩ := Finset.card_eq_two.1 h
      exact ⟨b,c,hbc ▸ Finset.Subset.refl _⟩
  let x := values g input seed step k b
  let y := values g input seed step k c
  have hw (i : A) : 0 ≤ targetWeight a i := by
    by_cases h : i = a <;> simp [targetWeight,h]
  have ha : 0 < targetWeight a a := by simp [targetWeight]
  have hcut (i : A) (hi : 0 < cutWeight step k d (targetWeight a) i) :
      values g input seed step k i ∈ range (g.interp x y) := by
    have hmem : i ∈ ({b,c} : Finset A) := hbc (Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩)
    rcases Finset.mem_insert.1 hmem with rfl | hi
    · exact ⟨0,g.left x y⟩
    · have := Finset.mem_singleton.1 hi
      subst i
      exact ⟨1,g.right x y⟩
  obtain ⟨t, ht⟩ := live_mem_of_cut_mem input seed step (chord_segmentClosed hc hs x y)
    k d (targetWeight a) hw hcut a ha
  exact Or.inr ⟨x, values_mem_stage input seed step k b, y, values_mem_stage input seed step k c, t, ht⟩

end
end KKM.InterpolationTreeClipping.Oracle.ReplayFlow



namespace KKM.InterpolationSharpness

open Set Metric HullStageDescent InterpolationTreeClipping
open InterpolationTreeClipping.Oracle
open scoped BigOperators

/-- A two-value bottleneck at any cut at or below k incurs the depth-(k+1) lower-bound
scale, regardless of the size and depth of the chosen suffix. -/
theorem two_live_cut_lower_bound :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ k : ℕ,
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ {A α : Type} [Fintype A] [DecidableEq A]
              (input : α → M) (_ : range input = S) (seed : A → α)
              (step : ℕ → A → JoinInstruction A) (j d : ℕ) (a : A), j ≤ k →
              (ReplayFlow.support (ReplayFlow.cutWeight step j d (ReplayFlow.targetWeight a))).card ≤ 2 →
              c*K*D^3/Real.sqrt ((k : ℝ)+2) ≤
                dist z (ReplayFlow.values H.interpolation input seed step (j+d) a) := by
  obtain ⟨c,hc,hw⟩ := hadamard_depth_sharpness
  refine ⟨c,hc,?_⟩
  intro K D hK hD hKD k
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,hbound,_⟩ := hw K D hK hD hKD (k+1)
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  obtain ⟨hcompare,hs⟩ : SquareComparison H.interpolation K ∧ EndpointSpeed H.interpolation :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
      (H.sectionalBoundsOn hpin univ)
  refine ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,?_⟩
  intro A α _ _ input hinput seed step j d a hj ha
  have hy := ReplayFlow.target_mem_stage_of_two_live hcompare.lower hs input seed step j d a ha
  rw [hinput] at hy
  have hy' := stage_mono H.interpolation.interp S (Nat.succ_le_succ hj) hy
  have hb := hbound.trans (infDist_le_dist_of_mem hy')
  exact_mod_cast hb

end KKM.InterpolationSharpness

#print axioms KKM.InterpolationTreeClipping.Oracle.ReplayFlow.exists_live_program
#print axioms KKM.InterpolationTreeClipping.Oracle.ReplayFlow.exists_target_replay
#print axioms KKM.InterpolationTreeClipping.Oracle.ReplayFlow.target_mem_stage_of_two_live
#print axioms KKM.InterpolationTreeClipping.Oracle.ReplayFlow.split_variance_le
#print axioms KKM.InterpolationSharpness.two_live_cut_lower_bound
#print axioms KKM.InterpolationTreeClipping.Oracle.ReplayFlow.exists_target_replay_of_variance
