import InterpolationPinchedCutBudget

/-! An obstruction to reusing only short donors in a serial three-slot replay. -/

open Set Metric
open scoped unitInterval BigOperators

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

open HullStageDescent

variable {X : Type*} [MetricSpace X]

/-- Each output is either a copy of an available value or a join
along a chord of length at most L. -/
def ShortDonorLayer (g : Interpolation X) (L : ℝ) (x y : Fin 3 → X) : Prop :=
  ∀ a, y a ∈ range x ∨ ∃ (i j : Fin 3) (t : I), dist (x i) (x j) ≤ L ∧
    y a = g.interp (x i) (x j) t

private theorem third_index :
    ∀ i j : Fin 3, i ≠ j → ∃ c : Fin 3, ∀ a, a = i ∨ a = j ∨ a = c := by decide

private theorem chord_diameter_le (g : Interpolation X) {x y : X} {L : ℝ}
    (h : dist x y ≤ L) {p q : X} (hp : p ∈ range (g.interp x y)) (hq : q ∈ range (g.interp x y)) :
    dist p q ≤ L := by
  obtain ⟨s,rfl⟩ := hp
  obtain ⟨t,rfl⟩ := hq
  have hpx : dist x (g.interp x y s) ≤ L := by
    have hh := g.dist_le x y x s.property
    rw [dist_self, mul_zero, zero_add, dist_comm y x] at hh
    rw [dist_comm]
    exact hh.trans ((mul_le_mul_of_nonneg_left h s.2.1).trans
      (mul_le_of_le_one_left (dist_nonneg.trans h) s.2.2))
  have hpy : dist y (g.interp x y s) ≤ L := by
    have hh := g.dist_le x y y s.property
    rw [dist_self, mul_zero, add_zero] at hh
    rw [dist_comm (x := y) (y := g.interp x y s)]
    exact hh.trans ((mul_le_mul_of_nonneg_left h (sub_nonneg.mpr s.2.2)).trans
      (mul_le_of_le_one_left (dist_nonneg.trans h) (sub_le_self 1 s.2.1)))
  rw [dist_comm]
  calc
    _ ≤ (1-(t : ℝ))*dist x (g.interp x y s)+(t : ℝ)*dist y (g.interp x y s) :=
      g.dist_le x y (g.interp x y s) t.property
    _ ≤ (1-(t : ℝ))*L+(t : ℝ)*L := add_le_add
      (mul_le_mul_of_nonneg_left hpx (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hpy t.2.1)
    _ = _ := by ring

open private chord_segmentClosed from InterpolationReplayFlow in
/-- A sequence of short donor layers either stays within one original
chord and an untouched value, or meets a cut where all three values are
close and shallow. This includes simultaneous moves and copying any slot. -/
theorem shortDonor_shallow_or_small {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) {L : ℝ} (hL : 0 ≤ L) (x : ℕ → Fin 3 → X) (n : ℕ)
    (hshort : ∀ j < n, ShortDonorLayer g L (x j) (x (j+1))) {S : Set X} (k : ℕ)
    (hin : ∀ i, x 0 i ∈ stage g.interp S k) :
    (∀ i, x n i ∈ stage g.interp S (k+1)) ∨
      ∃ j ≤ n, (∀ i, x j i ∈ stage g.interp S (k+1)) ∧ ∀ a b, dist (x j a) (x j b) ≤ 2*L := by
  let chord (i j : Fin 3) := range (g.interp (x 0 i) (x 0 j))
  let usesPair (d : ℕ) (i j c : Fin 3) := ∀ a, x d a ∈ chord i j ∨ x d a = x 0 c
  let small (d : ℕ) := (∀ i, x d i ∈ stage g.interp S (k+1)) ∧
    ∀ a b, dist (x d a) (x d b) ≤ 2*L
  have horigStage (d : ℕ) (h : ∀ a, x d a ∈ range (x 0)) :
      ∀ a, x d a ∈ stage g.interp S (k+1) := by
    intro a
    obtain ⟨i,hi⟩ := h a
    exact hi ▸ Or.inl (hin i)
  have hpairStage (d : ℕ) (i j c : Fin 3) (h : usesPair d i j c) :
      ∀ a, x d a ∈ stage g.interp S (k+1) := by
    intro a
    rcases h a with ⟨t,ht⟩ | ha
    · exact Or.inr ⟨_,hin i,_,hin j,t,ht⟩
    · exact ha.symm ▸ Or.inl (hin c)
  have advance {d : ℕ} (hd : d < n) {i j c : Fin 3}
      (hijL : dist (x 0 i) (x 0 j) ≤ L) (hpair : usesPair d i j c) (hn : ¬small d) :
      usesPair (d+1) i j c := by
    have cross (a b : Fin 3) (ha : x d a ∈ chord i j) (hb : x d b = x 0 c) :
        L < dist (x d a) (x d b) := by
      by_contra! hab
      apply hn
      refine ⟨hpairStage d i j c hpair,fun v w => ?_⟩
      rcases hpair v with hv | hv <;> rcases hpair w with hw | hw
      · exact (chord_diameter_le g hijL hv hw).trans (by linarith)
      · have hh := (dist_triangle (x d v) (x d a) (x d w)).trans
          (add_le_add (chord_diameter_le g hijL hv ha) (by simpa [hw,hb] using hab))
        simpa [two_mul] using hh
      · have hh := (dist_triangle (x d w) (x d a) (x d v)).trans
          (add_le_add (chord_diameter_le g hijL hw ha) (by simpa [hv,hb] using hab))
        simpa [dist_comm (x d v) (x d w),two_mul] using hh
      · rw [hv,hw,dist_self]
        positivity
    intro a
    rcases hshort d hd a with ⟨v,hv⟩ | ⟨v,w,t,hvw,he⟩
    · exact hv ▸ hpair v
    · rw [he]
      rcases hpair v with hv | hv <;> rcases hpair w with hw | hw
      · exact Or.inl (chord_segmentClosed hc hs _ _ _ hv _ hw t)
      · exact ((not_lt_of_ge hvw) (cross v w hv hw)).elim
      · exact ((not_lt_of_ge hvw) (dist_comm (x d w) (x d v) ▸ cross w v hw hv)).elim
      · exact Or.inr (by rw [hv,hw]; exact g.same _ t.2)
  have state (d : ℕ) (hd : d ≤ n) :
      ((∀ a, x d a ∈ range (x 0)) ∨
        ∃ i j c, dist (x 0 i) (x 0 j) ≤ L ∧ usesPair d i j c) ∨
        ∃ b ≤ d, small b := by
    induction d with
    | zero => exact Or.inl (Or.inl fun a => ⟨a,rfl⟩)
    | succ d ih =>
      have hlt : d < n := lt_of_lt_of_le (Nat.lt_succ_self _) hd
      rcases ih hlt.le with (horig | ⟨i,j,c,hijL,hpair⟩) | ⟨b,hb,he⟩
      · by_cases hedge : ∃ a b : Fin 3, x d a ≠ x d b ∧ dist (x d a) (x d b) ≤ L
        · obtain ⟨a,b,hab,habL⟩ := hedge
          obtain ⟨i,hi⟩ := horig a
          obtain ⟨j,hj⟩ := horig b
          have hij : i ≠ j := by intro h; subst j; exact hab (hi.symm.trans hj)
          obtain ⟨c,hc'⟩ := third_index i j hij
          have hL' : dist (x 0 i) (x 0 j) ≤ L := by rwa [hi,hj]
          have hu : usesPair d i j c := by
            intro v
            obtain ⟨w,hw⟩ := horig v
            rw [← hw]
            rcases hc' w with rfl | rfl | rfl
            · exact Or.inl ⟨0,g.left _ _⟩
            · exact Or.inl ⟨1,g.right _ _⟩
            · exact Or.inr rfl
          by_cases hsmall : small d
          · exact Or.inr ⟨d,Nat.le_succ _,hsmall⟩
          · exact Or.inl (Or.inr ⟨i,j,c,hL',advance hlt hL' hu hsmall⟩)
        · refine Or.inl (Or.inl fun a => ?_)
          rcases hshort d hlt a with ⟨v,hv⟩ | ⟨v,w,t,hvw,he⟩
          · exact hv ▸ horig v
          · have h : x d v = x d w := by
              by_contra h
              exact hedge ⟨v,w,h,hvw⟩
            rw [he,h,Interpolation.interp,g.same _ t.2]
            exact horig w
      · by_cases hsmall : small d
        · exact Or.inr ⟨d,Nat.le_succ _,hsmall⟩
        · exact Or.inl (Or.inr ⟨i,j,c,hijL,advance hlt hijL hpair hsmall⟩)
      · exact Or.inr ⟨b,hb.trans (Nat.le_succ _),he⟩
  rcases state n le_rfl with (h | ⟨i,j,c,_,h⟩) | h
  · exact Or.inl (horigStage n h)
  · exact Or.inl (hpairStage n i j c h)
  · exact Or.inr h

private theorem weighted_suffix_distance {A : Type} [Fintype A] [DecidableEq A]
    {g : Interpolation X} (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (x y : A → X) (step : ℕ → A → JoinInstruction A) (k n : ℕ) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * dist (ReplayFlow.values g x id (fun j => step (k+j)) n i)
      (ReplayFlow.values g y id (fun j => step (k+j)) n i)) ≤
        ∑ i, ReplayFlow.cutWeight step k n w i * dist (x i) (y i) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have h := ih _ (JoinInstruction.pull_nonneg (step (k+n)) hw)
    rw [ReplayFlow.cutWeight]
    refine le_trans ?_ h
    rw [JoinInstruction.sum_pull_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (paired_dist_le_of_lower hc hs _ _ _ _ _) (hw i)

open private chord_segmentClosed from InterpolationReplayFlow in
/-- Removing a slot at a cut costs at most its collected output mass
times its distance to a retained slot. The modified suffix lies on the
chord of the two retained values. -/
theorem merge_slot_at_cut {g : Interpolation X} (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (j n : ℕ) (a i b : Fin 3) (hib : i ≠ b) {S : Set X} (k : ℕ)
    (hstage : ∀ v, ReplayFlow.values g input id step j v ∈ stage g.interp S k) :
    ∃ y ∈ stage g.interp S (k+1),
      dist (ReplayFlow.values g input id step (j+n) a) y ≤
        ReplayFlow.cutWeight step j n (ReplayFlow.targetWeight a) i *
          dist (ReplayFlow.values g input id step j i) (ReplayFlow.values g input id step j b) := by
  classical
  let x := ReplayFlow.values g input id step j
  let u (v : Fin 3) := if v = i then x b else x v
  let substep (l : ℕ) := step (j+l)
  have he (l : ℕ) (v : Fin 3) :
      ReplayFlow.values g x id substep l v = ReplayFlow.values g input id step (j+l) v := by
    induction l generalizing v with
    | zero => rfl
    | succ l ih => simp only [Nat.add_succ,ReplayFlow.values,ih,substep]; rfl
  obtain ⟨c,hc'⟩ := third_index i b hib
  let U := range (g.interp (x b) (x c))
  have hu (v : Fin 3) : u v ∈ U := by
    by_cases h : v = i
    · rw [show u v = x b by simp [u,h]]
      exact ⟨0,g.left _ _⟩
    · rw [show u v = x v by simp [u,h]]
      rcases hc' v with h' | rfl | rfl
      · contradiction
      · exact ⟨0,g.left _ _⟩
      · exact ⟨1,g.right _ _⟩
  have hy (l : ℕ) (v : Fin 3) : ReplayFlow.values g u id substep l v ∈ U := by
    induction l generalizing v with
    | zero => exact hu v
    | succ l ih => exact chord_segmentClosed hc hs _ _ _ (ih _) _ (ih _) _
  obtain ⟨t,ht⟩ := hy n a
  refine ⟨_, Or.inr ⟨_,hstage b,_,hstage c,t,ht⟩,?_⟩
  have hw (v : Fin 3) : 0 ≤ ReplayFlow.targetWeight a v := by
    by_cases h : v = a <;> simp [ReplayFlow.targetWeight,h]
  have hh := weighted_suffix_distance hc hs x u step j n _ hw
  simp only [ReplayFlow.targetWeight,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at hh
  have hsimp (v : Fin 3) : dist (x v) (u v) = if v = i then dist (x i) (x b) else 0 := by
    by_cases h : v = i <;> simp [u,h]
  change dist (ReplayFlow.values g x id substep n a) (ReplayFlow.values g u id substep n a) ≤ _ at hh
  simpa only [he,hsimp,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hh

/-- The normalized mass on a slot at cut j, measured from the chosen
output of depth n. -/
def donorMass (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3) (j : ℕ) :
    Fin 3 → ℝ :=
  ReplayFlow.cutWeight step j (n-j) (ReplayFlow.targetWeight a)

theorem donorMass_nonneg (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3) (j : ℕ) :
    ∀ i, 0 ≤ donorMass step n a j i := by
  have h (d : ℕ) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ∀ i, 0 ≤ ReplayFlow.cutWeight step j d w i := by
    induction d generalizing w with
    | zero => exact hw
    | succ d ih => exact ih _ (JoinInstruction.pull_nonneg _ hw)
  exact h _ _ (fun i => by by_cases he : i = a <;> simp [ReplayFlow.targetWeight,he])

private theorem cutWeight_pull_first (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (j d : ℕ)
    (w : Fin 3 → ℝ) :
    ReplayFlow.cutWeight step j (d+1) w =
      JoinInstruction.pull (step j) (ReplayFlow.cutWeight step (j+1) d w) := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simp only [ReplayFlow.cutWeight, Nat.add_succ, ← Nat.succ_add]
    exact ih _

private theorem donorMass_pull (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) {n j : ℕ}
    (a : Fin 3) (hj : j < n) :
    donorMass step n a j = JoinInstruction.pull (step j) (donorMass step n a (j+1)) := by
  unfold donorMass
  rw [show n-j = (n-(j+1))+1 by omega]
  exact cutWeight_pull_first step _ _ _

/-- Metric variance carried by one layer's collected output mass. -/
def donorLayerEnergy (g : Interpolation X) (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3) (j : ℕ) : ℝ :=
  ∑ i, donorMass step n a (j+1) i *
    ((1-(step j i).fraction.val)*(step j i).fraction.val*ReplayFlow.parentDistance g input step j i^2)

theorem donorLayerEnergy_nonneg (g : Interpolation X) (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3) (j : ℕ) :
    0 ≤ donorLayerEnergy g input step n a j := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (donorMass_nonneg step n a (j+1) i) ?_
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (step j i).fraction.2.2) (step j i).fraction.2.1)
    (sq_nonneg _)

theorem sum_donorLayerEnergy_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3)
    (o : X) {D : ℝ} (hD : ∀ i, dist (input i) o ≤ D) :
    (∑ j ∈ Finset.range n, donorLayerEnergy g input step n a j) ≤ D^2 := by
  let V j i := dist (ReplayFlow.values g input id step j i) o^2
  let Q j := ∑ i, donorMass step n a j i * V j i
  have hstep (j : ℕ) (hj : j < n) : donorLayerEnergy g input step n a j + Q (j+1) ≤ Q j := by
    simp only [Q,donorLayerEnergy,donorMass_pull step a hj,JoinInstruction.sum_pull_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (donorMass_nonneg step n a (j+1) i)
    exact le_sub_iff_add_le.mp (hc o
      (ReplayFlow.values g input id step j (step j i).left)
      (ReplayFlow.values g input id step j (step j i).right) (step j i).fraction)
  have hsum (d : ℕ) (hd : d ≤ n) :
      (∑ j ∈ Finset.range d, donorLayerEnergy g input step n a j) + Q d ≤ Q 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hlt : d < n := lt_of_lt_of_le (Nat.lt_succ_self _) hd
      rw [Finset.sum_range_succ,add_assoc]
      exact (add_le_add_left (hstep d hlt) _).trans (ih hlt.le)
  have hmass : ∑ i, donorMass step n a 0 i = 1 := by
    rw [donorMass,ReplayFlow.cutWeight_total]
    simp [ReplayFlow.targetWeight]
  have hstart : Q 0 ≤ D^2 := calc
    _ ≤ ∑ i, donorMass step n a 0 i * D^2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hD i) _) (donorMass_nonneg step n a 0 i)
    _ = _ := by rw [← Finset.sum_mul,hmass,one_mul]
  have hfinal : 0 ≤ Q n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (donorMass_nonneg step n a n i) (sq_nonneg _)
  exact (le_add_of_nonneg_right hfinal).trans ((hsum n le_rfl).trans hstart)

end KKM.InterpolationTreeClipping.Oracle.ThreeLive

namespace KKM.InterpolationSharpness

open HullStageDescent InterpolationTreeClipping InterpolationTreeClipping.Oracle
open InterpolationTreeClipping.Oracle.ThreeLive

/-- The cubic error of compressing a tail to two joins is governed by the
diameter at the chosen cut. -/
noncomputable def donorTailError (K r : ℝ) : ℝ := (5/3 : ℝ)*(1+K*r^2/3)*K*r^3

/-- At a small cut, the whole suffix can be replaced by two joins of the
cut values, irrespective of suffix length. -/
theorem small_cut_suffix_near_stage {X ι : Type} [MetricSpace X]
    (H : HadamardThreeAtlas ι X) {K r : ℝ} (hK : 0 ≤ K) (hpin : H.pinched K)
    (hr : 0 < r) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (j n : ℕ) (a : Fin 3) {S : Set X} (k : ℕ)
    (hstage : ∀ i, ReplayFlow.values H.interpolation input id step j i ∈ stage H.interpolation.interp S k)
    (hdiam : ∀ i i', dist (ReplayFlow.values H.interpolation input id step j i)
      (ReplayFlow.values H.interpolation input id step j i') ≤ r) :
    ∃ y ∈ stage H.interpolation.interp S (k+2),
      dist y (ReplayFlow.values H.interpolation input id step (j+n) a) ≤ donorTailError K r := by
  let g := H.interpolation
  let x := ReplayFlow.values g input id step j
  let substep (l : ℕ) := step (j+l)
  have he (l : ℕ) (i : Fin 3) :
      ReplayFlow.values g x id substep l i = ReplayFlow.values g input id step (j+l) i := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih => simp only [Nat.add_succ,ReplayFlow.values,ih,substep]; rfl
  let T := ReplayFlow.expanded x substep n a
  obtain ⟨s,t,hh⟩ := two_join_curved_error_upper H hK hpin hr x hdiam T
    (ReplayFlow.expanded_leaves x substep n a)
  rw [show T.value g = _ from (ReplayFlow.expanded_value g x substep n a).trans (he n a)] at hh
  have hxy : g.interp (x 0) (x 1) s ∈ stage g.interp S (k+1) :=
    Or.inr ⟨_,hstage 0,_,hstage 1,s,rfl⟩
  exact ⟨_,Or.inr ⟨_,hxy,_,Or.inl (hstage 2),t,rfl⟩,hh⟩

/-- Each layer which may use long donors costs two stages after compressing
its preceding short block, unless an earlier shallow cut already has small
diameter. -/
theorem few_long_donor_layers_shallow_or_small {X : Type*} [MetricSpace X]
    {g : Interpolation X} (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    {L : ℝ} (hL : 0 ≤ L) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (j n : ℕ) {S : Set X} (k : ℕ) (exceptions : Finset ℕ)
    (hstage : ∀ i, ReplayFlow.values g input id step j i ∈ stage g.interp S k)
    (hshort : ∀ l < n, j+l ∉ exceptions → ShortDonorLayer g L
      (ReplayFlow.values g input id step (j+l))
      (ReplayFlow.values g input id step (j+(l+1)))) :
    (∀ i, ReplayFlow.values g input id step (j+n) i ∈ stage g.interp S (k+2*exceptions.card+1)) ∨
      ∃ l ≤ n, (∀ i, ReplayFlow.values g input id step (j+l) i ∈ stage g.interp S (k+2*exceptions.card+1)) ∧
        ∀ a b, dist (ReplayFlow.values g input id step (j+l) a)
          (ReplayFlow.values g input id step (j+l) b) ≤ 2*L := by
  classical
  induction n using Nat.strong_induction_on generalizing j k exceptions with
  | h n ih =>
    by_cases hex : ∃ l < n, j+l ∈ exceptions
    · let l := Nat.find hex
      have hlt : l < n := (Nat.find_spec hex).1
      have hmem : j+l ∈ exceptions := (Nat.find_spec hex).2
      have hp (b : ℕ) (hb : b < l) : ShortDonorLayer g L
          (ReplayFlow.values g input id step (j+b))
          (ReplayFlow.values g input id step (j+(b+1))) :=
        hshort b (hb.trans hlt) (fun h => Nat.find_min hex hb ⟨hb.trans hlt,h⟩)
      rcases shortDonor_shallow_or_small hc hs hL
          (fun d => ReplayFlow.values g input id step (j+d)) l hp k hstage with
          hleft | ⟨v,hv,hs',hd⟩
      · obtain ⟨d,hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
        have hnext (i : Fin 3) : ReplayFlow.values g input id step (j+(l+1)) i ∈ stage g.interp S (k+2) := by
          rw [Nat.add_succ]
          exact Or.inr ⟨_,hleft _,_,hleft _,_,rfl⟩
        let E := exceptions.erase (j+l)
        have hE : E.card+1 = exceptions.card := by
          dsimp [E]
          rw [Finset.card_erase_of_mem hmem, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,hmem⟩)]
        have htail (b : ℕ) (hb : b < d) (hnE : j+(l+1)+b ∉ E) :
            ShortDonorLayer g L (ReplayFlow.values g input id step (j+(l+1)+b))
              (ReplayFlow.values g input id step (j+(l+1)+(b+1))) := by
          have hnot : j+(l+1)+b ∉ exceptions := by
            intro hv'
            exact hnE (Finset.mem_erase.2 ⟨by omega,hv'⟩)
          have h := hshort (l+1+b) (by omega) (by simpa only [Nat.add_assoc] using hnot)
          simpa only [Nat.add_assoc] using h
        have out := ih d (by omega) (j+(l+1)) (k+2) E hnext htail
        have hdepth : k+2+2*E.card+1 = k+2*exceptions.card+1 := by omega
        rw [hdepth] at out
        rcases out with h | ⟨u,hu,hstage',hdiam⟩
        · exact Or.inl (by simpa only [show j+(l+1)+d = j+n by omega] using h)
        · refine Or.inr ⟨l+1+u,by omega,?_ ,?_⟩
          · simpa only [Nat.add_assoc] using hstage'
          · simpa only [Nat.add_assoc] using hdiam
      · exact Or.inr ⟨v,hv.trans hlt.le,fun i => stage_mono _ _ (by omega) (hs' i),hd⟩
    · rcases shortDonor_shallow_or_small hc hs hL
          (fun d => ReplayFlow.values g input id step (j+d)) n
          (fun l hl => hshort l hl (fun h => hex ⟨l,hl,h⟩)) k hstage with
          hleft | ⟨v,hv,hs',hd⟩
      · exact Or.inl (fun i => stage_mono _ _ (by omega) (hleft i))
      · exact Or.inr ⟨v,hv,fun i => stage_mono _ _ (by omega) (hs' i),hd⟩

/-- The number of exceptional layers bounds the approximate stage, with a
single cubic error for the entire suffix following a small cut. -/
theorem few_long_donor_layers_near_stage {X ι : Type} [MetricSpace X]
    (H : HadamardThreeAtlas ι X) {K L : ℝ} (hK : 0 ≤ K) (hpin : H.pinched K)
    (hL : 0 < L) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (j n : ℕ) (a : Fin 3) {S : Set X} (k : ℕ) (exceptions : Finset ℕ)
    (hstage : ∀ i, ReplayFlow.values H.interpolation input id step j i ∈ stage H.interpolation.interp S k)
    (hshort : ∀ l < n, j+l ∉ exceptions → ShortDonorLayer H.interpolation L
      (ReplayFlow.values H.interpolation input id step (j+l))
      (ReplayFlow.values H.interpolation input id step (j+(l+1)))) :
    ∃ y ∈ stage H.interpolation.interp S (k+2*exceptions.card+3),
      dist y (ReplayFlow.values H.interpolation input id step (j+n) a) ≤ donorTailError K (2*L) := by
  letI := H.complete
  letI := H.simplyConnected
  let g := H.interpolation
  obtain ⟨hc,hs⟩ : SquareComparison g K ∧ EndpointSpeed g :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK
      (H.sectionalBoundsOn hpin univ)
  rcases few_long_donor_layers_shallow_or_small hc.lower hs hL.le input step j n k exceptions
      hstage hshort with h | ⟨v,hv,hs',hd⟩
  · refine ⟨_,stage_mono _ _ (by omega : k+2*exceptions.card+1 ≤ k+2*exceptions.card+3) (h a),?_⟩
    rw [dist_self]
    unfold donorTailError
    positivity
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
    simpa only [← Nat.add_assoc] using
      small_cut_suffix_near_stage H hK hpin (show 0 < 2*L by positivity) input step
        (j+v) d a (k+2*exceptions.card+1) hs' hd

private theorem stage_gap_from_fraction_gap {X : Type*} [MetricSpace X]
    {g : Interpolation X} {S : Set X} {m : ℕ} {z : X} {e : ℝ}
    (hgap : ∀ T : InterpolationTreeClipping.Tree X, T.LeavesIn S → T.splitVariance ≤ (m : ℝ)/4 →
      e ≤ dist z (T.value g)) {k : ℕ} (hk : k ≤ m) {w : X}
    (hw : w ∈ stage g.interp S k) : e ≤ dist z w := by
  obtain ⟨T,hT,he,hdepth⟩ := exists_tree_of_mem_stage hw
  rw [← he]
  have hn : (T.interpolationDepth : ℝ) ≤ m := by exact_mod_cast (hdepth.trans hk)
  exact hgap T hT (T.splitVariance_le_depth.trans (div_le_div_of_nonneg_right hn (by norm_num)))

private theorem prefix_card_eq {E : Finset ℕ} {n q : ℕ} (hq : q ≤ ((Finset.range n).filter (· ∈ E)).card) :
    ∃ p ≤ n, ((Finset.range p).filter (· ∈ E)).card = q := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using (Nat.eq_zero_of_le_zero (by simpa using hq)).symm⟩
  | succ n ih =>
    by_cases h : q ≤ ((Finset.range n).filter (· ∈ E)).card
    · obtain ⟨p,hp,he⟩ := ih h
      exact ⟨p,hp.trans (Nat.le_succ _),he⟩
    · have hb : ((Finset.range (n+1)).filter (· ∈ E)).card ≤
          ((Finset.range n).filter (· ∈ E)).card+1 := by
        rw [Finset.range_succ,Finset.filter_insert]
        split_ifs
        · exact Finset.card_insert_le _ _
        · omega
      exact ⟨n+1,le_rfl,by omega⟩

/-- Enough exceptional layers must occur before the target can become
accessible. If each such layer uses a long join with both fractions at
least tau, the required energy has a quantitative lower bound. -/
theorem balanced_long_donor_energy {X ι : Type} [MetricSpace X]
    (H : HadamardThreeAtlas ι X) {K D L τ e : ℝ}
    (hK : 0 ≤ K) (hpin : H.pinched K) (hD : 0 < D) (hL : 0 < L) (hτ : 0 ≤ τ)
    (htail : donorTailError K (2*L) < e/2)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (m q n : ℕ) (a : Fin 3) (hq : 2*q+3 ≤ m) (z : X)
    (hdiam : ∀ i j, dist (input i) (input j) ≤ D)
    (hgap : ∀ w ∈ stage H.interpolation.interp (range input) m, e ≤ dist z w)
    (herr : dist z (ReplayFlow.values H.interpolation input id step n a) ≤ e/2)
    (E : Finset ℕ) (hE : E ⊆ Finset.range n)
    (hshort : ∀ j < n, j ∉ E → ShortDonorLayer H.interpolation L
      (ReplayFlow.values H.interpolation input id step j)
      (ReplayFlow.values H.interpolation input id step (j+1)))
    (hlong : ∀ j ∈ E, ∃ b : Fin 3, L ≤ ReplayFlow.parentDistance H.interpolation input step j b ∧
      τ ≤ (step j b).fraction.val ∧ τ ≤ 1-(step j b).fraction.val) :
    (q : ℝ)*(e/(2*D))*τ^2*L^2 ≤ D^2 := by
  letI := H.complete
  letI := H.simplyConnected
  let g := H.interpolation
  let S := range input
  let x := ReplayFlow.values g input id step
  obtain ⟨hc,hs⟩ : SquareComparison g K ∧ EndpointSpeed g :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK
      (H.sectionalBoundsOn hpin univ)
  have hin (i : Fin 3) : x 0 i ∈ stage g.interp S 0 := ⟨i,rfl⟩
  have hsmall (j : ℕ) (hj : j ≤ n) (k : ℕ) (hk : k+2 ≤ m)
      (hs' : ∀ i, x j i ∈ stage g.interp S k) (hd : ∀ i i', dist (x j i) (x j i') ≤ 2*L) : False := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨y,hy,hclose⟩ := small_cut_suffix_near_stage H hK hpin (show 0 < 2*L by positivity)
      input step j r a k hs' hd
    have h := hgap y (stage_mono _ _ hk hy)
    rw [← hr] at hclose
    linarith only [h,hclose,herr,htail,dist_triangle z (x n a) y,dist_comm y (x n a)]
  have hcount : q ≤ E.card := by
    by_contra! h
    obtain ⟨y,hy,he'⟩ := few_long_donor_layers_near_stage H hK hpin hL input step 0 n a 0 E hin
      (by simpa only [zero_add] using hshort)
    have hh := hgap y (stage_mono _ _ (by omega) hy)
    simp only [zero_add] at he'
    linarith only [hh,he',herr,htail,dist_triangle z (x n a) y,dist_comm y (x n a)]
  have hnorm : (Finset.range n).filter (· ∈ E) = E := by
    ext i
    exact ⟨fun hi => (Finset.mem_filter.1 hi).2,fun hi => Finset.mem_filter.2 ⟨hE hi,hi⟩⟩
  obtain ⟨p,hp,hpcount⟩ := prefix_card_eq (E := E) (n := n) (q := q) (by rwa [hnorm])
  let P := (Finset.range p).filter (· ∈ E)
  have hP : P ⊆ Finset.range n :=
    (Finset.filter_subset _ _).trans (Finset.range_mono hp)
  have hmass (j : ℕ) (hj : j ∈ P) (b : Fin 3) :
      e/(2*D) ≤ donorMass step n a (j+1) b := by
    have hjp : j < p := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    let F := (Finset.range (j+1)).filter (· ∈ E)
    have hF : F ⊆ P := Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_of_lt hjp))
    have hFc : F.card ≤ q := (Finset.card_le_card hF).trans_eq hpcount
    have hlocal (l : ℕ) (hl : l < j+1) (hF : 0+l ∉ F) : ShortDonorLayer g L (x (0+l)) (x (0+(l+1))) := by
      have hnot : l ∉ E := fun h => hF (by simpa [F] using And.intro hl h)
      simpa only [zero_add] using hshort l (by omega) hnot
    rcases few_long_donor_layers_shallow_or_small hc.lower hs hL.le input step 0 (j+1) 0 F hin hlocal
        with hcut | ⟨v,hv,hs',hdiam'⟩
    · have hshallow (i : Fin 3) : x (j+1) i ∈ stage g.interp S (2*F.card+1) := by
        simpa only [zero_add] using hcut i
      have hbn : b ≠ b+1 := by decide +revert
      let r := n-(j+1)
      obtain ⟨y,hy,hyerr⟩ := merge_slot_at_cut hc.lower hs input step (j+1) r a b (b+1) hbn
        (2*F.card+1) hshallow
      have hstage := hgap y (stage_mono _ _ (by omega) hy)
      have hf (v : X) (hv : v ∈ S) (w : X) (hw : w ∈ S) : dist v w ≤ D := by
        obtain ⟨i,hi⟩ := hv
        obtain ⟨i',hi'⟩ := hw
        rw [← hi, ← hi']
        exact hdiam i i'
      have hDD := closure_hull_dist_le (g := g) (S := S) hf
        (x (j+1) b) (subset_closure (mem_iUnion.2 ⟨_,hshallow b⟩))
        (x (j+1) (b+1)) (subset_closure (mem_iUnion.2 ⟨_,hshallow (b+1)⟩))
      have hbound := hyerr.trans (mul_le_mul_of_nonneg_left hDD (donorMass_nonneg step n a (j+1) b))
      rw [show j+1+r = n by dsimp [r]; omega] at hbound
      change dist (x n a) y ≤ donorMass step n a (j+1) b * D at hbound
      change dist z (x n a) ≤ e/2 at herr
      apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
      linarith only [hstage,hbound,herr,dist_triangle z (x n a) y]
    · have hvn : v ≤ n := by omega
      exact (hsmall v hvn (2*F.card+1) (by omega)
        (by simpa only [zero_add] using hs') (by simpa only [zero_add] using hdiam')).elim
  let E₀ := e/(2*D)*τ^2*L^2
  have hcost (j : ℕ) (hj : j ∈ P) : E₀ ≤ donorLayerEnergy g input step n a j := by
    obtain ⟨b,hb,h₁,h₂⟩ := hlong j (Finset.mem_filter.1 hj).2
    have hterm : τ^2*L^2 ≤ (1-(step j b).fraction.val)*(step j b).fraction.val*
        ReplayFlow.parentDistance g input step j b^2 := by
      rw [sq τ]
      exact mul_le_mul (mul_le_mul h₂ h₁ hτ (sub_nonneg.mpr (step j b).fraction.2.2))
        (pow_le_pow_left₀ hL.le hb _) (sq_nonneg _)
        (mul_nonneg (sub_nonneg.mpr (step j b).fraction.2.2) (step j b).fraction.2.1)
    unfold donorLayerEnergy
    refine (show E₀ ≤ _ from ?_).trans (Finset.single_le_sum (f := fun i =>
      donorMass step n a (j+1) i *
        ((1-(step j i).fraction.val)*(step j i).fraction.val*ReplayFlow.parentDistance g input step j i^2))
      (fun i _ => mul_nonneg (donorMass_nonneg step n a (j+1) i)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (step j i).fraction.2.2)
          (step j i).fraction.2.1) (sq_nonneg _))) (Finset.mem_univ b))
    dsimp [E₀]
    rw [mul_assoc]
    exact mul_le_mul (hmass j hj b) hterm (by positivity) (donorMass_nonneg step n a (j+1) b)
  calc
    _ = (q : ℝ)*E₀ := by dsimp [E₀]; ring
    _ = ∑ j ∈ P, E₀ := by rw [Finset.sum_const, nsmul_eq_mul, hpcount]
    _ ≤ ∑ j ∈ P, donorLayerEnergy g input step n a j := Finset.sum_le_sum hcost
    _ ≤ ∑ j ∈ Finset.range n, donorLayerEnergy g input step n a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hP (fun j _ _ => donorLayerEnergy_nonneg g input step n a j)
    _ ≤ _ := sum_donorLayerEnergy_le hc.lower input step n a (input a) (fun i => hdiam i a)

open private values_mem_stage from InterpolationReplayFlow in
/-- The same linear-depth pinched witness rules out an early small cut or
an early start to a suffix consisting entirely of short joins and copies. Both
claims are independent of the length of the suffix. -/
theorem pinched_short_donor_obstruction :
    ∃ (c : ℝ) (B : ℕ), 0 < c ∧ 3 ≤ B ∧
      ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ, 0 < m →
        ∃ (X ι : Type) (d : MetricSpace X) (H : @HadamardThreeAtlas ι X d),
          letI : MetricSpace X := d
          H.pinched K ∧ ∃ S : Set X, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ z ∈ stage H.interpolation.interp S (B*(m+1)),
              ∀ (input : Fin 3 → X), range input = S →
                ∀ (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (j n : ℕ) (a : Fin 3),
                  let g := H.interpolation
                  let x (l : ℕ) := ReplayFlow.values g input id step (j+l)
                  let gap := c*K*D^3/Real.sqrt ((m : ℝ)+1)
                  (∀ r > 0, j+2 ≤ m → (∀ i i', dist (x 0 i) (x 0 i') ≤ r) →
                    gap - donorTailError K r ≤ dist z (x n a)) ∧
                  ∀ L > 0, ∀ E : Finset ℕ, j+2*E.card+3 ≤ m →
                    (∀ l < n, j+l ∉ E → ShortDonorLayer g L (x l) (x (l+1))) →
                    gap - donorTailError K (2*L) ≤ dist z (x n a) := by
  obtain ⟨c,B,hc,hB,hw⟩ := linear_depth_fraction_variance_witness
  refine ⟨c,B,hc,hB,?_⟩
  intro K D hK hD hKD m hm
  obtain ⟨X,ι,d,H,hpin,S,hcard,hdiam,z,hz,hgap⟩ := hw K D hK hD hKD m hm
  letI : MetricSpace X := d
  refine ⟨X,ι,d,H,hpin,S,hcard,hdiam,z,hz,?_⟩
  intro input hinput step j n a g x gap
  have hin (i : Fin 3) : x 0 i ∈ stage g.interp S j := by
    exact hinput ▸ (values_mem_stage input id step j i : _)
  constructor
  · intro r hr hj hd
    obtain ⟨y,hy,he⟩ := small_cut_suffix_near_stage H hK.le hpin hr input step j n a j hin hd
    have hl := stage_gap_from_fraction_gap hgap hj hy
    linarith only [hl,he,dist_triangle z (x n a) y,dist_comm y (x n a)]
  · intro L hL E hj hshort
    obtain ⟨y,hy,he⟩ := few_long_donor_layers_near_stage H hK.le hpin hL input step j n a j E hin hshort
    have hl := stage_gap_from_fraction_gap hgap hj hy
    linarith only [hl,he,dist_triangle z (x n a) y,dist_comm y (x n a)]

/-- For each fixed positive balance bound, sufficiently deep pinched
witnesses force some long join to violate it. Short joins may have
arbitrary fractions, and literal copies are allowed at every cut. -/
theorem pinched_fixed_balance_long_donor_obstruction :
    ∃ (c ρ : ℝ), 0 < c ∧ 0 < ρ ∧ ∀ (K D τ : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → 0 < τ →
      ∀ N₀ : ℕ, ∃ s ≥ N₀,
        let m : ℕ := 4*s^6
        let L := ρ*D/(s : ℝ)
        ∃ (X ι : Type) (d : MetricSpace X) (H : @HadamardThreeAtlas ι X d),
          letI : MetricSpace X := d
          H.pinched K ∧ ∃ S : Set X, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
              ∀ (input : Fin 3 → X), range input = S →
                ∀ (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3),
                  let ε := c*K*D^3/(2*Real.sqrt ((m : ℝ)+1))
                  (dist z (ReplayFlow.values H.interpolation input id step n a) ≤ ε ∨
                    ∃ (ref : ℕ → Fin 3 → X) (o : X) (R C : ℝ),
                      ref 0 = input ∧ ref n a = z ∧ 0 ≤ C ∧ 2*R*C < 1 ∧
                      C/(1-2*R*C)*R^2 ≤ ε ∧ (∀ j i, dist (ref j i) o ≤ R) ∧
                      ∀ j i, let r := step j i
                        ∃ y', H.interpolation.interp (ref j r.left) y' r.fraction = ref (j+1) i ∧
                          dist y' (ref j r.right) ≤ C*(1-r.fraction.val)*dist (ref j r.left) (ref j r.right)^2) →
                  ∃ j < n, ∃ b : Fin 3, L < ReplayFlow.parentDistance H.interpolation input step j b ∧
                    0 < (step j b).fraction.val ∧ (step j b).fraction.val < 1 ∧
                    ((step j b).fraction.val < τ ∨ 1-(step j b).fraction.val < τ) := by
  classical
  obtain ⟨c,B,hc,hB,hw⟩ := linear_depth_fraction_variance_witness
  let ρ := min (1/2 : ℝ) (c/200)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨c,ρ,hc,hρ,?_⟩
  intro K D τ hK hD hKD hτ N₀
  have hρ₁ : ρ ≤ 1/2 := min_le_left _ _
  have hρ₂ : ρ ≤ c/200 := min_le_right _ _
  let A := c*K*D^2*τ^2*ρ^2/6
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (1/A)
  let s := b+N₀+2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hsb : (b : ℝ) ≤ s := by exact_mod_cast (show b ≤ s by dsimp [s]; omega)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hsR
  have hAs : 1 < A*s := by linarith only [(div_lt_iff₀ hA).1 (hb.trans_le hsb)]
  let q := s^6
  let m := 4*q
  have hq0 : 2 ≤ q := by
    dsimp [q]
    exact hs.trans (Nat.le_self_pow (by decide : 6 ≠ 0) s)
  have hNs : N₀ ≤ s := by dsimp [s]; omega
  have hqm : 2*q+3 ≤ m := by dsimp [m]; omega
  let L := ρ*D/(s : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let e := c*K*D^3/Real.sqrt ((m : ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hroot : Real.sqrt ((m : ℝ)+1) ≤ 3*(s : ℝ)^3 := by
    apply (Real.sqrt_le_left (by positivity)).2
    have hs6 : (1 : ℝ) ≤ (s : ℝ)^6 := one_le_pow₀ hsR
    push_cast [m,q]
    nlinarith only [hs6]
  have he' : c*K*D^3/(3*(s : ℝ)^3) ≤ e :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hroot
  have h2L : 2*L ≤ D := by
    dsimp [L]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hs₀).2
    nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hD.le,
      mul_le_mul_of_nonneg_left hsR hD.le]
  have hfactor : 1+K*(2*L)^2/3 ≤ 2 := by
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 2*L) h2L 2) hK.le
    linarith only [hsq,hKD]
  have hρsq : ρ^2 ≤ 1/4 := by nlinarith only [pow_le_pow_left₀ hρ.le hρ₁ 2]
  have hρcube : ρ^3 ≤ c/800 := by
    have h := mul_le_mul_of_nonneg_left hρsq hρ.le
    nlinarith only [h,hρ₂]
  have htail : donorTailError K (2*L) < e/2 := calc
    _ ≤ (5/3 : ℝ)*2*K*(2*L)^3 := by
      unfold donorTailError
      have h := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ (5/3 : ℝ)*K*(2*L)^3 by positivity)
      nlinarith only [h]
    _ = (80/3 : ℝ)*K*D^3*ρ^3/(s : ℝ)^3 := by dsimp [L]; ring
    _ ≤ (80/3 : ℝ)*K*D^3*(c/800)/(s : ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρcube (by positivity)) (by positivity)
    _ < e/2 := by
      have hh : (80/3 : ℝ)*K*D^3*(c/800)/(s : ℝ)^3 = (c*K*D^3/(3*(s : ℝ)^3))/10 := by ring
      rw [hh]
      linarith only [he',he]
  have hover : D^2 < (q : ℝ)*(e/(2*D))*τ^2*L^2 := calc
    _ < (A*s)*D^2 := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hAs (sq_pos_of_pos hD)
    _ = (q : ℝ)*((c*K*D^3/(3*(s : ℝ)^3))/(2*D))*τ^2*L^2 := by
      dsimp [A,q,L]
      push_cast
      field_simp [hD.ne',hs₀.ne']
      ring
    _ ≤ _ := by gcongr
  obtain ⟨X,ι,d,H,hpin,S,hcard,hdiam,z,hz,hgap⟩ := hw K D hK hD hKD m (by omega)
  letI : MetricSpace X := d
  let g := H.interpolation
  refine ⟨s,hNs,X,ι,d,H,hpin,S,hcard,hdiam,B*(m+1),z,hz,?_⟩
  intro input hinput step n a ε hsuccess
  have hacc : dist z (ReplayFlow.values g input id step n a) ≤ ε := by
    rcases hsuccess with h | ⟨ref,o,R,C,hseed,hend,hC,hsmall,hε,hball,hendpoint⟩
    · exact h
    · letI := H.complete
      letI := H.simplyConnected
      obtain ⟨hcompare,hs⟩ : SquareComparison g K ∧ EndpointSpeed g :=
        InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
          H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
          (H.sectionalBoundsOn hpin univ)
      have hsum := ReplayFlow.reference_defect_le_of_endpoint_tolerance hcompare.lower hs
        ref step n a hC hsmall hball hendpoint
      have herr := (ReplayFlow.target_dist_le_total_referenceDefect hcompare.lower hs
        (ref 0) step ref n a).trans (hsum.trans hε)
      simpa only [hseed,hend] using herr
  have herr : dist z (ReplayFlow.values g input id step n a) ≤ e/2 := by
    convert hacc using 1
    dsimp [e]
    ring
  let E := (Finset.range n).filter (fun j => ∃ b : Fin 3,
    L < ReplayFlow.parentDistance g input step j b ∧
      0 < (step j b).fraction.val ∧ (step j b).fraction.val < 1)
  by_contra! hn
  have hshort (j : ℕ) (hj : j < n) (hnot : j ∉ E) :
      ShortDonorLayer g L (ReplayFlow.values g input id step j)
        (ReplayFlow.values g input id step (j+1)) := by
    intro b
    by_cases hzero : (step j b).fraction.val = 0
    · exact Or.inl ⟨(step j b).left, by simp [ReplayFlow.values,Interpolation.interp,hzero,g.left]⟩
    by_cases hone : (step j b).fraction.val = 1
    · exact Or.inl ⟨(step j b).right, by simp [ReplayFlow.values,Interpolation.interp,hone,g.right]⟩
    have hℓ : ReplayFlow.parentDistance g input step j b ≤ L := by
      by_contra! h
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, b,h,
        lt_of_le_of_ne (step j b).fraction.2.1 (Ne.symm hzero),
        lt_of_le_of_ne (step j b).fraction.2.2 hone⟩)
    exact Or.inr ⟨_,_,(step j b).fraction,hℓ,rfl⟩
  have hlong (j : ℕ) (hj : j ∈ E) : ∃ b : Fin 3,
      L ≤ ReplayFlow.parentDistance g input step j b ∧ τ ≤ (step j b).fraction.val ∧
        τ ≤ 1-(step j b).fraction.val := by
    obtain ⟨hj', b, hℓ, h₀, h₁⟩ := Finset.mem_filter.1 hj
    obtain ⟨ha,hb⟩ := hn j (Finset.mem_range.1 hj') b hℓ h₀ h₁
    exact ⟨b,hℓ.le,ha,hb⟩
  have hD' (i j : Fin 3) : dist (input i) (input j) ≤ D :=
    (dist_le_diam_of_mem ((hinput ▸ (Set.finite_range input)).isBounded)
      (hinput ▸ ⟨i,rfl⟩) (hinput ▸ ⟨j,rfl⟩)).trans hdiam
  rw [← hinput] at hgap
  exact (not_lt_of_ge (balanced_long_donor_energy H hK.le hpin hD hL hτ.le htail input step
    m q n a hqm z hD' (fun w hw => stage_gap_from_fraction_gap hgap le_rfl hw) herr E
    (Finset.filter_subset _ _) hshort hlong)) hover

end KKM.InterpolationSharpness
