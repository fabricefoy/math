import InterpolationReplayFlow

/-! Contraction and an exact cyclic midpoint replay on three live slots. -/

open Set Metric Filter
open scoped unitInterval BigOperators Topology

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

open HullStageDescent

noncomputable section

variable {X : Type*} [MetricSpace X]

open private subsegment_distance from InterpolationDepthOracle in
/-- Two joins sharing a parent contract by the larger fraction measured from
that parent when all three parent distances are bounded by D. -/
theorem shared_parent_dist_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) {o x y : X} {D : ℝ}
    (hxy : dist x y ≤ D) (hox : dist o x ≤ D) (hoy : dist o y ≤ D) (s t : I) :
    dist (g.interp o x s) (g.interp o y t) ≤ max (s : ℝ) (t : ℝ) * D := by
  have forward (x y : X) (s t : I) (hst : s ≤ t)
      (hxy : dist x y ≤ D) (hoy : dist o y ≤ D) :
      dist (g.interp o x s) (g.interp o y t) ≤ (t : ℝ) * D := by
    calc
      _ ≤ dist (g.interp o x s) (g.interp o y s) +
          dist (g.interp o y s) (g.interp o y t) := dist_triangle _ _ _
      _ ≤ (s : ℝ) * D + ((t : ℝ) - s) * D := by
        apply add_le_add
        · have h := paired_dist_le_of_lower hc hs o x o y s
          simp only [dist_self, mul_zero, zero_add] at h
          exact h.trans (mul_le_mul_of_nonneg_left hxy s.2.1)
        · rw [subsegment_distance g hs o y s t hst]
          exact mul_le_mul_of_nonneg_left hoy (sub_nonneg.mpr hst)
      _ = _ := by ring
  rcases le_total s t with h | h
  · rw [max_eq_right (show (s : ℝ) ≤ (t : ℝ) from h)]
    exact forward x y s t h hxy hoy
  · rw [max_eq_left (show (t : ℝ) ≤ (s : ℝ) from h), dist_comm]
    exact forward y x t s h (by rwa [dist_comm]) hox

private theorem pairs_intersect :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by decide

open private reverse_interp from InterpolationCurvatureDepth in
private theorem from_common_parent {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (x : Fin 3 → X) (j : JoinInstruction (Fin 3)) (p : Fin 3)
    {q : ℝ} (hL : 1 - (j.fraction : ℝ) ≤ q) (hR : (j.fraction : ℝ) ≤ q)
    (hp : p = j.left ∨ p = j.right) :
    ∃ i : Fin 3, ∃ t : I, (t : ℝ) ≤ q ∧
      g.interp (x j.left) (x j.right) j.fraction = g.interp (x p) (x i) t := by
  rcases hp with rfl | rfl
  · exact ⟨j.right, j.fraction, hR, rfl⟩
  · exact ⟨j.left, _, hL, reverse_interp hc hs _ _ _⟩

/-- Each output uses two distinct slots and places at least tau on each parent. -/
def Mixes (step : Fin 3 → JoinInstruction (Fin 3)) (τ : ℝ) : Prop :=
  ∀ i, (step i).left ≠ (step i).right ∧
    τ ≤ (step i).fraction.val ∧ (step i).fraction.val ≤ 1 - τ

/-- Every pair of binary joins on three slots has a common parent. -/
theorem mixing_dist_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (x : Fin 3 → X) (step : Fin 3 → JoinInstruction (Fin 3))
    {τ D : ℝ} (hmix : Mixes step τ) (hD : ∀ i j, dist (x i) (x j) ≤ D) (i j : Fin 3) :
    dist (g.interp (x (step i).left) (x (step i).right) (step i).fraction)
      (g.interp (x (step j).left) (x (step j).right) (step j).fraction) ≤ (1 - τ) * D := by
  obtain ⟨p, hi, hj⟩ : ∃ p, (p = (step i).left ∨ p = (step i).right) ∧
      (p = (step j).left ∨ p = (step j).right) := by
    rcases pairs_intersect _ _ _ _ (hmix i).1 (hmix j).1 with h|h|h|h
    · exact ⟨_, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, Or.inr rfl, Or.inl h⟩
    · exact ⟨_, Or.inr rfl, Or.inr h⟩
  obtain ⟨u, s, hsq, hsi⟩ := from_common_parent hc hs x (step i) p
    (by linarith only [(hmix i).2.1]) (hmix i).2.2 hi
  obtain ⟨v, t, htq, htj⟩ := from_common_parent hc hs x (step j) p
    (by linarith only [(hmix j).2.1]) (hmix j).2.2 hj
  rw [hsi, htj]
  exact (shared_parent_dist_le hc hs (hD u v) (hD p u) (hD p v) s t).trans
    (mul_le_mul_of_nonneg_right (max_le hsq htq) (dist_nonneg.trans (hD u v)))

/-- Diameter bound after k steps, with potentially different mixing amounts
at different cuts. -/
theorem prefix_diameter_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (τ : ℕ → ℝ) {D : ℝ} (hD : ∀ i j, dist (input i) (input j) ≤ D) {k : ℕ}
    (hmix : ∀ j < k, Mixes (step j) (τ j)) (i j : Fin 3) :
    dist (ReplayFlow.values g input id step k i) (ReplayFlow.values g input id step k j) ≤
      D * ∏ a ∈ Finset.range k, (1 - τ a) := by
  induction k generalizing i j with
  | zero => simpa [ReplayFlow.values] using hD i j
  | succ k ih =>
    have hdiam u v := ih (fun a ha => hmix a (Nat.lt_succ_of_lt ha)) u v
    have h := mixing_dist_le hc hs (ReplayFlow.values g input id step k) (step k)
      (hmix k (Nat.lt_succ_self k)) hdiam i j
    change _ ≤ _
    rw [Finset.prod_range_succ]
    simpa only [ReplayFlow.values, mul_left_comm, mul_comm, mul_assoc] using h

/-- A suffix of arbitrary length stays in the enclosing ball at the earlier cut. -/
theorem suffix_dist_le {g : Interpolation X} (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (k d : ℕ) (o : X) {R : ℝ}
    (hR : ∀ i, dist (ReplayFlow.values g input id step k i) o ≤ R) (i : Fin 3) :
    dist (ReplayFlow.values g input id step (k+d) i) o ≤ R := by
  induction d generalizing i with
  | zero => exact hR i
  | succ d ih =>
    exact g.mem_closedBall (ih (step (k+d) i).left) (ih (step (k+d) i).right)
      (step (k+d) i).fraction

/-- Any requested target incurs the distance to the prefix stage minus the
smallest radius certified at the end of the mixing prefix. -/
theorem target_dist_ge_of_mixing_prefix {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (τ : ℕ → ℝ) {D : ℝ} (hD : ∀ i j, dist (input i) (input j) ≤ D)
    (k d : ℕ) (hmix : ∀ j < k, Mixes (step j) (τ j)) (z : X) (i : Fin 3) :
    infDist z (stage g.interp (range input) k) - D * (∏ a ∈ Finset.range k, (1 - τ a)) ≤
      dist z (ReplayFlow.values g input id step (k+d) i) := by
  let y := ReplayFlow.values g input id step k (0 : Fin 3)
  have hy : ∀ j, dist (ReplayFlow.values g input id step k j) y ≤ _ :=
    fun j => prefix_diameter_le hc hs input step τ hD hmix j 0
  have htail := suffix_dist_le input step k d y hy i
  have hmem (n : ℕ) (j : Fin 3) :
      ReplayFlow.values g input id step n j ∈ stage g.interp (range input) n := by
    induction n generalizing j with
    | zero => exact ⟨j,rfl⟩
    | succ n ih => exact Or.inr ⟨_, ih (step n j).left, _, ih (step n j).right, _, rfl⟩
  have h0 := infDist_le_dist_of_mem (x := z) (hmem k 0 : y ∈ stage g.interp (range input) k)
  have htri := dist_triangle z (ReplayFlow.values g input id step (k+d) i) y
  linarith only [h0, htail, htri]

/-- Cyclically take the three edge midpoints. -/
def midpointStep (_ : ℕ) (i : Fin 3) : JoinInstruction (Fin 3) :=
  ⟨i, i + 1, FiniteSampling.half⟩

theorem midpointStep_mixes (j : ℕ) : Mixes (midpointStep j) (1/2) := by
  intro i
  have hi : i ≠ i + 1 := by decide +revert
  exact ⟨hi, le_rfl, by norm_num [midpointStep, FiniteSampling.half]⟩

private theorem midpoint_pull_pos (j : ℕ) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a i : Fin 3) (ha : 0 < w a) (hi : a = i ∨ a + 1 = i) :
    0 < JoinInstruction.pull (midpointStep j) w i := by
  unfold JoinInstruction.pull
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (f := fun b => w b * ((if (midpointStep j b).left = i then
      (1 : ℝ) - (midpointStep j b).fraction else 0) +
        (if (midpointStep j b).right = i then (midpointStep j b).fraction.val else 0)))
    (fun b _ => by
      simp only [midpointStep, FiniteSampling.half]
      apply mul_nonneg (hw b)
      split_ifs <;> norm_num)
    (Finset.mem_univ a)
  apply lt_of_lt_of_le _ h
  apply mul_pos ha
  rcases hi with h | h
  · simp only [midpointStep, FiniteSampling.half, h, if_pos rfl]
    split_ifs <;> norm_num
  · simp only [midpointStep, FiniteSampling.half, h, if_true]
    split_ifs <;> norm_num

private theorem three_offsets :
    ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = (a + 1) + 1 := by decide

/-- Two steps from a single output already give positive weight to every slot.
Full support persists at every earlier cut. -/
theorem three_live_before_final_two (k d : ℕ) (a : Fin 3) :
    ReplayFlow.support (ReplayFlow.cutWeight midpointStep k (d+2) (ReplayFlow.targetWeight a)) =
      Finset.univ := by
  have base (k : ℕ) (a i : Fin 3) :
      0 < ReplayFlow.cutWeight midpointStep k 2 (ReplayFlow.targetWeight a) i := by
    let w := ReplayFlow.targetWeight a
    have hw (b : Fin 3) : 0 ≤ w b := by
      by_cases h : b = a <;> simp [w, ReplayFlow.targetWeight, h]
    have ha : 0 < w a := by simp [w, ReplayFlow.targetWeight]
    let v := JoinInstruction.pull (midpointStep (k+1)) w
    have hv := JoinInstruction.pull_nonneg (midpointStep (k+1)) hw
    have h₀ : 0 < v a := midpoint_pull_pos _ w hw a a ha (Or.inl rfl)
    have h₁ : 0 < v (a+1) := midpoint_pull_pos _ w hw a (a+1) ha (Or.inr rfl)
    rcases three_offsets a i with h | h | h
    · rw [h]
      exact midpoint_pull_pos k v hv a a h₀ (Or.inl rfl)
    · rw [h]
      exact midpoint_pull_pos k v hv a (a+1) h₀ (Or.inr rfl)
    · rw [h]
      exact midpoint_pull_pos k v hv (a+1) ((a+1)+1) h₁ (Or.inr rfl)
  have earlier (k d : ℕ) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 3) :
      0 < ReplayFlow.cutWeight midpointStep k d w i := by
    induction d generalizing w with
    | zero => exact hw i
    | succ d ih => exact ih _ (fun i => midpoint_pull_pos (k+d) w (fun j => (hw j).le) i i (hw i) (Or.inl rfl))
  have splice (k d e : ℕ) (w : Fin 3 → ℝ) :
      ReplayFlow.cutWeight midpointStep k (d+e) w =
      ReplayFlow.cutWeight midpointStep k d (ReplayFlow.cutWeight midpointStep (k+d) e w) := by
    induction e generalizing w with
    | zero => rfl
    | succ e ih =>
      simp only [Nat.add_succ, ReplayFlow.cutWeight, Nat.add_assoc]
      exact ih _
  apply Finset.eq_univ_of_forall
  intro i
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [splice]; exact earlier k d _ (base (k+d) a) i⟩

/-- In a replay of m+2 layers, the top two cuts use one and two gates.
All m preceding gate layers use three. -/
theorem midpoint_gateCount (m : ℕ) (a : Fin 3) :
    ReplayFlow.gateCount midpointStep (m+2) (ReplayFlow.targetWeight a) = 3*m+3 := by
  let w := ReplayFlow.targetWeight a
  let v := JoinInstruction.pull (midpointStep (m+1)) w
  have hv : ReplayFlow.support v = {a,a+1} := by
    ext i
    have hs : ReplayFlow.support v = Finset.univ.filter (fun i => 0 < v i) := rfl
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, v, JoinInstruction.pull, w, ReplayFlow.targetWeight, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', if_true, if_pos (Finset.mem_univ a),
      midpointStep, FiniteSampling.half]
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      simp [Ne.symm h'.1, Ne.symm h'.2] at h
    · rintro (rfl | rfl) <;> split_ifs <;> norm_num at *
  have hvc : (ReplayFlow.support v).card = 2 := by
    have hne : a ≠ a+1 := (midpointStep_mixes (m+1) a).1
    rw [hv, Finset.card_pair hne]
  have hw : ReplayFlow.support w = {a} := by
    ext i
    by_cases h : i = a <;> simp [w, ReplayFlow.support, ReplayFlow.targetWeight, h]
  have full : ∀ n (q : Fin 3 → ℝ), (∀ i, 0 < q i) →
      ReplayFlow.gateCount midpointStep n q = 3*n := by
    intro n
    induction n with
    | zero => simp [ReplayFlow.gateCount]
    | succ n ih =>
      intro q hq
      have hs : ReplayFlow.support q = Finset.univ :=
        Finset.eq_univ_of_forall fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, hq i⟩
      rw [ReplayFlow.gateCount, ih, hs, Finset.card_univ, Fintype.card_fin]
      · omega
      · intro i
        exact midpoint_pull_pos n q (fun i => (hq i).le) i i (hq i) (Or.inl rfl)
  have hq (i : Fin 3) : 0 < JoinInstruction.pull (midpointStep m) v i := by
    have hi : i ∈ ReplayFlow.support (JoinInstruction.pull (midpointStep m) v) := by
      have h : ReplayFlow.support (ReplayFlow.cutWeight midpointStep m (0+2) w) =
          Finset.univ := three_live_before_final_two m 0 a
      exact h.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.1 hi).2
  change ReplayFlow.gateCount midpointStep m (JoinInstruction.pull (midpointStep m) v) +
    (ReplayFlow.support v).card + (ReplayFlow.support w).card = 3*m+3
  rw [full _ _ hq, hvc, hw, Finset.card_singleton]

/-- Every finite cyclic replay has a shared program of at most 3m joins.
The references are the exact scheduled values and every local defect vanishes. -/
theorem exists_midpoint_replay (g : Interpolation X) (input : Fin 3 → X) (m : ℕ) (a : Fin 3) :
    ∃ P : JoinProgram (Fin 3) ↥(ReplayFlow.support (ReplayFlow.targetWeight a)),
      P.gateCount ≤ 3*m ∧
      (∀ j, P.eval g input j = ReplayFlow.values g input id midpointStep m a) ∧
      ∀ k j, ReplayFlow.referenceDefect g input id midpointStep
        (ReplayFlow.values g input id midpointStep) k j = 0 := by
  have hw (i : Fin 3) : 0 ≤ ReplayFlow.targetWeight a i := by
    by_cases h : i = a <;> simp [ReplayFlow.targetWeight,h]
  have hwid (m : ℕ) (w : Fin 3 → ℝ) : ReplayFlow.HasWidth midpointStep 3 m w := by
    induction m generalizing w with
    | zero => exact trivial
    | succ m ih =>
      exact ⟨ih _, by simpa using Finset.card_le_univ (ReplayFlow.support w)⟩
  obtain ⟨P,hP,he⟩ := ReplayFlow.exists_live_program g input id midpointStep m _ hw
  refine ⟨P,hP.le.trans (by simpa only [Nat.mul_comm] using
    ReplayFlow.gateCount_le_of_width midpointStep (hwid m (ReplayFlow.targetWeight a))),?_,?_⟩
  · intro j
    have hj : j.val = a := by
      have h := (Finset.mem_filter.1 j.property).2
      by_contra hn
      simp [ReplayFlow.targetWeight, hn] at h
    rw [he, hj]
  · intro k j
    cases k <;> simp [ReplayFlow.referenceDefect, ReplayFlow.values]

end
end KKM.InterpolationTreeClipping.Oracle.ThreeLive


namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

open Set Metric Filter
open scoped unitInterval BigOperators Topology

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- Exponential contraction bounds the total mixing possible in a prefix
whose approximation error is smaller than the depth separation. -/
theorem target_dist_ge_of_mixing_sum {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (τ : ℕ → ℝ) {D : ℝ} (hD : ∀ i j, dist (input i) (input j) ≤ D)
    (k d : ℕ) (hmix : ∀ j < k, Mixes (step j) (τ j)) (z : X) (i : Fin 3) :
    infDist z (HullStageDescent.stage g.interp (range input) k) -
        D * Real.exp (-∑ a ∈ Finset.range k, τ a) ≤
      dist z (ReplayFlow.values g input id step (k+d) i) := by
  have hp : (∏ a ∈ Finset.range k, (1 - τ a)) ≤ Real.exp (-∑ a ∈ Finset.range k, τ a) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro j hj
      linarith only [(hmix j (Finset.mem_range.1 hj) 0).2.2, (step j 0).fraction.2.1]
    · intro j _
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-τ j)
  have hD₀ : 0 ≤ D := dist_nonneg.trans (hD 0 0)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hp hD₀) _).trans
    (target_dist_ge_of_mixing_prefix hc hs input step τ hD k d hmix z i)

/-- Before reaching a separated target, the cumulative mixing in a prefix is
limited by the diameter divided by the remaining depth separation. -/
theorem mixing_sum_le_of_error_budget {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (τ : ℕ → ℝ) {D ε : ℝ} (hD₀ : 0 < D) (hD : ∀ i j, dist (input i) (input j) ≤ D)
    (k d : ℕ) (hmix : ∀ j < k, Mixes (step j) (τ j)) (z : X) (i : Fin 3)
    (hsep : ε < infDist z (HullStageDescent.stage g.interp (range input) k))
    (herr : dist z (ReplayFlow.values g input id step (k+d) i) ≤ ε) :
    ∑ a ∈ Finset.range k, τ a ≤
      Real.log (D / (infDist z (HullStageDescent.stage g.interp (range input) k) - ε)) := by
  let L := infDist z (HullStageDescent.stage g.interp (range input) k)
  let S := ∑ a ∈ Finset.range k, τ a
  have htail := (target_dist_ge_of_mixing_sum hc hs input step τ hD k d hmix z i).trans herr
  change L - D * Real.exp (-S) ≤ ε at htail
  change S ≤ Real.log (D / (L - ε))
  have hgap : 0 < L - ε := sub_pos.mpr hsep
  apply (Real.le_log_iff_exp_le (div_pos hD₀ hgap)).2
  apply (le_div_iff₀ hgap).2
  rw [Real.exp_neg, ← div_eq_mul_inv] at htail
  have h := (le_div_iff₀ (Real.exp_pos S)).1 (show L - ε ≤ D / Real.exp S by linarith)
  simpa only [mul_comm] using h

/-- Every uniformly mixed three-slot replay converges to a common value in
a complete space. The bound holds for every slot at every cut. -/
theorem exists_limit_of_uniform_mixing [CompleteSpace X] {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    {τ D : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hD : ∀ i j, dist (input i) (input j) ≤ D)
    (hmix : ∀ j, Mixes (step j) τ) :
    ∃ q : X, (∀ i, Tendsto (fun m => ReplayFlow.values g input id step m i) atTop (𝓝 q)) ∧
      ∀ k i, dist (ReplayFlow.values g input id step k i) q ≤ D*(1-τ)^k := by
  let x k i := ReplayFlow.values g input id step k i
  let r k := D*(1-τ)^k
  have hl k i j : dist (x k i) (x k j) ≤ r k := by
    simpa [x, r, Finset.prod_const] using
      prefix_diameter_le hc hs input step (fun _ => τ) hD (k := k) (fun j _ => hmix j) i j
  have ht k m (hkm : k ≤ m) i j : dist (x m i) (x k j) ≤ r k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkm
    exact suffix_dist_le input step k d (x k j) (fun i => hl k i j) i
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hτ₁) (sub_lt_self 1 hτ)).const_mul D
  have hcau : CauchySeq (fun k => x k 0) := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hε))
    exact ⟨N, fun m hm => (ht N m hm 0 0).trans_lt (hN N le_rfl)⟩
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hcau
  have hlimit (k : ℕ) (i : Fin 3) : dist (x k i) q ≤ r k :=
    le_of_tendsto (tendsto_const_nhds.dist hq) (eventually_atTop.2
      ⟨k, fun m hm => by rw [dist_comm]; exact ht k m hm 0 i⟩)
  refine ⟨q, ?_, hlimit⟩
  intro i
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hε))
  exact ⟨N, fun m hm => (hlimit m i).trans_lt (hN m hm)⟩

/-- The concrete midpoint replay approximates its common limit with at most
3m gates and exact joins. -/
theorem exists_midpoint_center [CompleteSpace X] {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (input : Fin 3 → X) {D : ℝ}
    (hD : ∀ i j, dist (input i) (input j) ≤ D) :
    ∃ q : X, ∀ m (a : Fin 3),
      ∃ P : JoinProgram (Fin 3) ↥(ReplayFlow.support (ReplayFlow.targetWeight a)),
        P.gateCount ≤ 3*m ∧ ∀ i, dist (P.eval g input i) q ≤ D*(1/2)^m := by
  obtain ⟨q,_,hq⟩ := exists_limit_of_uniform_mixing hc hs input midpointStep
    (τ := 1/2) (by norm_num) (by norm_num) hD midpointStep_mixes
  refine ⟨q, fun m a => ?_⟩
  obtain ⟨P,hP,he,_⟩ := exists_midpoint_replay g input m a
  exact ⟨P,hP,fun i => by rw [he]; convert hq m a using 3; norm_num⟩

end
end KKM.InterpolationTreeClipping.Oracle.ThreeLive


namespace KKM.InterpolationSharpness

open Filter Set Metric HullStageDescent InterpolationTreeClipping
open InterpolationTreeClipping.Oracle InterpolationTreeClipping.Oracle.ThreeLive
open scoped BigOperators Topology

open private values_mem_stage from InterpolationReplayFlow in
/-- For every fixed interior fraction bound, the realized pinched class
contains a target that all such three-slot programs miss by a positive amount. -/
theorem uniform_mixing_three_live_obstruction :
    ∃ c > (0 : ℝ), ∀ (K D τ : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → 0 < τ → τ ≤ 1/2 →
      ∃ k : ℕ, ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ (input : Fin 3 → M) (_ : range input = S)
              (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (m : ℕ) (a : Fin 3),
              (∀ j < min m k, Mixes (step j) τ) →
              (c*K*D^3/Real.sqrt ((k : ℝ)+1))/2 ≤
                dist z (ReplayFlow.values H.interpolation input id step m a) := by
  obtain ⟨c,hc,hw⟩ := hadamard_depth_sharpness
  refine ⟨c,hc,?_⟩
  intro K D τ hK hD hKD hτ hτ₂
  have hr₀ : 0 ≤ 1 - τ := by linarith
  have hr₁ : 1 - τ < 1 := by linarith
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(1-τ)^n) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, add_zero] using
      (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  have hc₀ : 0 < c*K*D^2/2 := by positivity
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hc₀)).exists
  have hroot : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [Nat.cast_nonneg (α := ℝ) k]
  have htail : D*(1-τ)^k ≤ (c*K*D^3/Real.sqrt ((k : ℝ)+1))/2 := by
    have hbound : D*(1-τ)^k * Real.sqrt ((k : ℝ)+1) ≤ c*K*D^3/2 := calc
      _ = D*(Real.sqrt ((k : ℝ)+1)*(1-τ)^k) := by ring
      _ ≤ D*(c*K*D^2/2) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hroot (pow_nonneg hr₀ k)).trans hk.le) hD.le
      _ = _ := by ring
    have h := (le_div_iff₀ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (k : ℝ)+1))).2 hbound
    convert h using 1
    ring
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,hbound,_⟩ := hw K D hK hD hKD k
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  obtain ⟨hcompare,hs⟩ : SquareComparison H.interpolation K ∧ EndpointSpeed H.interpolation :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
      (H.sectionalBoundsOn hpin univ)
  refine ⟨k,M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,?_⟩
  intro input hinput step m a hmix
  by_cases hm : k ≤ m
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    have hdiam' (i j : Fin 3) : dist (input i) (input j) ≤ D := by
      have hS : Bornology.IsBounded S := hinput ▸ (Set.finite_range input).isBounded
      exact (dist_le_diam_of_mem hS (hinput ▸ ⟨i,rfl⟩) (hinput ▸ ⟨j,rfl⟩)).trans hdiam
    have hpref : ∀ j < k, Mixes (step j) τ := by
      simpa only [min_eq_right hm] using hmix
    have hgap := target_dist_ge_of_mixing_prefix hcompare.lower hs input step (fun _ => τ)
      hdiam' k l hpref z a
    simp only [hinput, Finset.prod_const, Finset.card_range] at hgap
    linarith only [hgap, hbound, htail]
  · have hm' : m ≤ k := (lt_of_not_ge hm).le
    have hmem := (values_mem_stage input id step m a :
      ReplayFlow.values H.interpolation input id step m a ∈
        stage H.interpolation.interp (range input) m)
    rw [hinput] at hmem
    have hle := infDist_le_dist_of_mem (x := z) (stage_mono _ _ hm' hmem)
    have hpos : 0 ≤ c*K*D^3/Real.sqrt ((k : ℝ)+1) := by positivity
    linarith only [hbound, hle, hpos]

end KKM.InterpolationSharpness

#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.target_dist_ge_of_mixing_prefix
#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.three_live_before_final_two
#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.exists_midpoint_replay
#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.target_dist_ge_of_mixing_sum
#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.exists_midpoint_center
#print axioms KKM.InterpolationSharpness.uniform_mixing_three_live_obstruction
#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.midpoint_gateCount

#print axioms KKM.InterpolationTreeClipping.Oracle.ThreeLive.mixing_sum_le_of_error_budget
