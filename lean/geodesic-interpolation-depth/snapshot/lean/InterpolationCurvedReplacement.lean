import InterpolationNearCopy
import NestedHullsTree
import InterpolationJointRegrouping

/-! Variance charges for branch replacements chosen on a reference replay. -/

open Set Metric
open scoped unitInterval BigOperators

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The price test can be made on the reference parents. The reference
defect changes the squared-radius potential by at most twice the radius
times that defect. -/
theorem reference_step_potential {g : Interpolation X} (hc : LowerSquareComparison g)
    {o x y q : X} {R C : ℝ} (hx : dist x o ≤ R) (hy : dist y o ≤ R)
    (hq : dist q o ≤ R) (t : I)
    (herror : dist q (g.interp x y t) ≤ C * splitCost x y t) :
    (1 - 2*R*C) * splitCost x y t + dist q o^2 ≤
      (1 - (t : ℝ)) * dist x o^2 + (t : ℝ) * dist y o^2 := by
  let z := g.interp x y t
  have hz : dist z o ≤ R := g.mem_closedBall hx hy t
  have hdiff : dist q o^2 - dist z o^2 ≤ 2*R * dist q z := by
    have htri : dist q o - dist z o ≤ dist q z := by linarith [dist_triangle q z o]
    calc
      _ = (dist q o - dist z o) * (dist q o + dist z o) := by ring
      _ ≤ dist q z * (dist q o + dist z o) :=
        mul_le_mul_of_nonneg_right htri (add_nonneg dist_nonneg dist_nonneg)
      _ ≤ _ := by
        rw [mul_comm (2*R)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hq,hz]) dist_nonneg
  have hR : 0 ≤ R := dist_nonneg.trans hx
  have hcharge := mul_le_mul_of_nonneg_left herror (by positivity : 0 ≤ 2*R)
  have hcat : splitCost x y t ≤ _ - dist z o^2 := hc o x y t
  change dist q z ≤ _ at herror
  change 2*R*dist q z ≤ _ at hcharge
  linarith only [hdiff,hcharge,hcat]

/-- Compile three reference slots whose changes pass the price test on their
reference parents. The terminal squared radius can be deducted from the budget. -/
theorem exists_replay_of_reference_variance {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (ref : ℕ → Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (m : ℕ) (a : Fin 3) {o : X} {R C : ℝ} (hC : 0 ≤ C) (hsmall : 2*R*C < 1)
    (hball : ∀ j i, dist (ref j i) o ≤ R)
    (hlocal : ∀ j i, ReplayFlow.referenceDefect g (ref 0) id step ref (j+1) i ≤
      C * splitCost (ref j (step j i).left) (ref j (step j i).right) (step j i).fraction) :
    ∃ P : JoinProgram (Fin 3) ↥(ReplayFlow.support (ReplayFlow.targetWeight a)),
      P.gateCount ≤ 3*m ∧ ∀ i, dist (ref m a) (P.eval g (ref 0) i) ≤
        C/(1-2*R*C) * (R^2 - dist (ref m a) o^2) := by
  let c := C/(1-2*R*C)
  have hpos : 0 < 1-2*R*C := sub_pos.mpr hsmall
  have hc₀ : 0 ≤ c := div_nonneg hC hpos.le
  let V j i := c * dist (ref j i) o ^ 2
  let err := ReplayFlow.referenceDefect g (ref 0) id step ref
  have hV (j : ℕ) (i : Fin 3) : err (j+1) i + V (j+1) i ≤
      (1 - (step j i).fraction) * V j (step j i).left +
        (step j i).fraction * V j (step j i).right := by
    have hh := mul_le_mul_of_nonneg_left
      (reference_step_potential hc (hball j (step j i).left) (hball j (step j i).right)
        (hball (j+1) i) (step j i).fraction (hlocal j i)) hc₀
    have heq : c * (1-2*R*C) = C := div_mul_cancel₀ _ hpos.ne'
    dsimp [V]
    have he := hlocal j i
    change err (j+1) i ≤ _ at he
    simp only [mul_add, ← mul_assoc c (1-2*R*C), heq] at hh
    linarith only [he, hh]
  have hw (i : Fin 3) : 0 ≤ ReplayFlow.targetWeight a i := by
    by_cases h : i = a <;> simp [ReplayFlow.targetWeight,h]
  have hwidth (n : ℕ) (w : Fin 3 → ℝ) : ReplayFlow.HasWidth step 3 n w := by
    induction n generalizing w with
    | zero => trivial
    | succ n ih => exact ⟨ih _, by simpa using Finset.card_le_univ (ReplayFlow.support w)⟩
  have hmass (j n : ℕ) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ∀ i, 0 ≤ ReplayFlow.cutWeight step j n w i := by
    induction n generalizing w with
    | zero => exact hw
    | succ n ih => exact ih _ (JoinInstruction.pull_nonneg _ hw)
  have htot : ∑ i, ReplayFlow.cutWeight step 0 m (ReplayFlow.targetWeight a) i = 1 := by
    rw [ReplayFlow.cutWeight_total]
    simp [ReplayFlow.targetWeight]
  have hstart : (∑ i, ReplayFlow.cutWeight step 0 m (ReplayFlow.targetWeight a) i * V 0 i) ≤
      c * R^2 := calc
    _ ≤ ∑ i, ReplayFlow.cutWeight step 0 m (ReplayFlow.targetWeight a) i * (c * R^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (hball 0 i) _) hc₀) (hmass 0 m _ hw i)
    _ = _ := by rw [← Finset.sum_mul, htot, one_mul]
  have hbudget := (ReplayFlow.total_add_potential_le step err V
    (by simp [err, ReplayFlow.referenceDefect]) hV m (ReplayFlow.targetWeight a) hw).trans hstart
  have hterminal : (∑ i, ReplayFlow.targetWeight a i * V m i) = V m a := by
    simp [ReplayFlow.targetWeight]
  rw [hterminal] at hbudget
  have hfinal : ReplayFlow.total step err m (ReplayFlow.targetWeight a) ≤
      c * (R^2 - dist (ref m a) o^2) := by
    dsimp [V] at hbudget
    linarith only [hbudget]
  obtain ⟨P,hP,he⟩ := ReplayFlow.exists_target_replay hc hs (ref 0) id step ref m a
    (hwidth m _) hfinal
  exact ⟨P, by simpa [Nat.mul_comm] using hP, he⟩

open private subsegment_distance from InterpolationDepthOracle in
/-- If the donor is far enough from the retained parent, radial matching
has a unique fraction at the reference child's radius. Among all fractions,
this choice costs at most twice the smallest distance to the reference. -/
theorem radial_retiming {g : Interpolation X} (hs : EndpointSpeed g)
    {b y q : X} (hby : b ≠ y) (hr : dist q b ≤ dist b y) :
    ∃ t : I, dist (g.interp b y t) b = dist q b ∧
      (∀ s : I, dist (g.interp b y s) b = dist q b → s = t) ∧
      ∀ s : I, dist q (g.interp b y t) ≤ 2 * dist q (g.interp b y s) := by
  have hℓ := dist_pos.mpr hby
  let t : I := ⟨dist q b / dist b y, div_nonneg dist_nonneg hℓ.le, (div_le_one hℓ).2 hr⟩
  have ht : dist (g.interp b y t) b = dist q b := by
    rw [(hs b y t).1]
    exact div_mul_cancel₀ _ hℓ.ne'
  refine ⟨t,ht, ?_, ?_⟩
  · intro s h
    apply Subtype.ext
    exact mul_right_cancel₀ hℓ.ne' (by rw [← (hs b y s).1, ← (hs b y t).1, h, ht])
  · intro s
    have he : dist (g.interp b y s) (g.interp b y t) =
        |dist (g.interp b y s) b - dist (g.interp b y t) b| := by
      rw [(hs b y s).1, (hs b y t).1, ← sub_mul, abs_mul, abs_of_nonneg hℓ.le]
      rcases le_total s t with h | h
      · rw [subsegment_distance g hs b y s t h,
          abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from h))]
        ring
      · rw [dist_comm, subsegment_distance g hs b y t s h,
          abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from h))]
    have hle := abs_dist_sub_le (g.interp b y s) q b
    rw [ht] at he
    have hd := dist_triangle q (g.interp b y s) (g.interp b y t)
    rw [he] at hd
    linarith only [hd, hle, dist_comm (g.interp b y s) q]

/-- Retiming and donor choice for a prescribed sequence of reference slots.
A stationary reference slot is copied, and every moving slot takes its
fraction from the radius of its intended replacement. -/
theorem exists_retimed_replacement {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (ref : ℕ → Fin 3 → X) (m : ℕ) (a : Fin 3) {o : X} {R C : ℝ}
    (hC : 0 ≤ C) (hsmall : 2*R*C < 1) (hball : ∀ j i, dist (ref j i) o ≤ R)
    (hmatch : ∀ j i, ref (j+1) i ≠ ref j i →
      ∃ (b : Fin 3) (t : I), b ≠ i ∧
        dist (g.interp (ref j i) (ref j b) t) (ref j i) = dist (ref (j+1) i) (ref j i) ∧
        dist (ref (j+1) i) (g.interp (ref j i) (ref j b) t) ≤
          C * splitCost (ref j i) (ref j b) t) :
    ∃ step : ℕ → Fin 3 → JoinInstruction (Fin 3),
      (∀ j i, (step j i).left = i ∧
        (ref (j+1) i = ref j i → (step j i).fraction.val = 0)) ∧
      (∀ j i, ReplayFlow.referenceDefect g (ref 0) id step ref (j+1) i ≤
        C * splitCost (ref j (step j i).left) (ref j (step j i).right) (step j i).fraction) ∧
      ∃ P : JoinProgram (Fin 3) ↥(ReplayFlow.support (ReplayFlow.targetWeight a)),
        P.gateCount ≤ 3*m ∧ ∀ i, dist (ref m a) (P.eval g (ref 0) i) ≤
          C/(1-2*R*C) * (R^2 - dist (ref m a) o^2) := by
  classical
  have hchoice (j : ℕ) (i : Fin 3) :
      ∃ s : JoinInstruction (Fin 3), s.left = i ∧
        (ref (j+1) i = ref j i → s.fraction.val = 0) ∧
        dist (ref (j+1) i) (g.interp (ref j s.left) (ref j s.right) s.fraction) ≤
          C * splitCost (ref j s.left) (ref j s.right) s.fraction := by
    by_cases heq : ref (j+1) i = ref j i
    · refine ⟨⟨i,i,⟨0,by norm_num,by norm_num⟩⟩,rfl,fun _ => rfl, ?_⟩
      simp [heq,Interpolation.interp,g.left,splitCost]
    · obtain ⟨b,t,_,_,hp⟩ := hmatch j i heq
      exact ⟨⟨i,b,t⟩,rfl,fun hh => (heq hh).elim,hp⟩
  choose step hleft hzero hprice using hchoice
  exact ⟨step, fun j i => ⟨hleft j i,hzero j i⟩,hprice,
    exists_replay_of_reference_variance hc hs ref step m a hC hsmall hball hprice⟩

/-- Endpoint proximity is sufficient for the same variance price test.
Choose the exact endpoint of the intended branch at the replay fraction,
then compare both joins from the common retained point. -/
theorem affordable_replacement_of_close_endpoint {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) {b y y' q : X}
    (t : I) {C : ℝ} (hq : g.interp b y' t = q)
    (hclose : dist y' y ≤ C * (1-(t : ℝ)) * dist b y^2) :
    dist q (g.interp b y t) ≤ C * splitCost b y t := by
  have h := paired_dist_le_of_lower hc hs b y' b y t
  rw [hq, dist_self, mul_zero, zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hclose t.2.1).trans_eq ?_)
  unfold splitCost
  ring

/-- A donor which passes the variance price test must lie close to some
endpoint whose join lands exactly at the desired reference. The bound
divides out the small interpolation fraction. -/
theorem endpoint_of_affordable_replacement {g : Interpolation X} {U : Set X}
    {K : ℝ} (hlift : KKM.NestedHullsEndpoint.RadialLifts g U K)
    {b y q : X} (t : I) (ht : 0 < (t : ℝ)) {L η C : ℝ}
    (hb : b ∈ U) (hball : closedBall y η ⊆ U)
    (hcap : dist b y + dist q (g.interp b y t)/(t : ℝ) ≤ L)
    (hroom : dist q (g.interp b y t) < KKM.NestedHullsEndpoint.endpointFactor K L t * η)
    (hprice : dist q (g.interp b y t) ≤ C * splitCost b y t) :
    ∃ y', g.interp b y' t = q ∧
      dist y' y ≤ C * (1-(t : ℝ)) * dist b y^2 *
        Real.exp (K*L^2*(1-(t : ℝ)^2)/6) := by
  obtain ⟨y',hjoin,hd⟩ := hlift b y q t L η ht hb hball hcap hroom
  let A := K*L^2*(1-(t : ℝ)^2)/6
  have hF : 0 < KKM.NestedHullsEndpoint.endpointFactor K L t := by
    exact mul_pos ht (Real.exp_pos _)
  refine ⟨y',hjoin,hd.trans (((div_le_div_iff_of_pos_right hF).2 hprice).trans_eq ?_)⟩
  apply (div_eq_iff hF.ne').2
  have hf : KKM.NestedHullsEndpoint.endpointFactor K L t = (t : ℝ) * (Real.exp A)⁻¹ := by
    unfold KKM.NestedHullsEndpoint.endpointFactor
    rw [← Real.exp_neg]
    congr 2
    dsimp [A]
    ring
  rw [hf, show K*L^2*(1-(t : ℝ)^2)/6 = A from rfl]
  unfold splitCost
  field_simp [(Real.exp_pos A).ne']
  ring

end

end KKM.InterpolationTreeClipping.Oracle.ThreeLive

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

noncomputable section

open Tree

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
private theorem tree_weights_three (x : Fin 3 → X) (T : Tree X) (hT : T.LeavesIn (range x)) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ f : X → ℝ, T.average f = ∑ i, w i * f (x i) := by
  classical
  induction T with
  | leaf p =>
    obtain ⟨i,rfl⟩ := hT
    refine ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h],
      by simp,fun f => ?_⟩
    simp [Tree.average, ite_mul]
  | join t l r ihl ihr =>
    obtain ⟨u,hu,hut,hua⟩ := ihl hT.1
    obtain ⟨v,hv,hvt,hva⟩ := ihr hT.2
    let w (i : Fin 3) := (1-(t : ℝ))*u i+(t : ℝ)*v i
    refine ⟨w,fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (hu i))
      (mul_nonneg t.2.1 (hv i)), ?_, ?_⟩
    · simp [w, Finset.sum_add_distrib, ← Finset.mul_sum, hut,hvt]
    · intro f
      simp only [Tree.average, hua, hva, w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For a prescribed tree target from three slots, collapse all leaf
occurrences to their three weights. A join of slots 0 and 1, followed by
a join to slot 2, preserves the entire leaf law. Its error is paid by the
original tree's weighted split variance. -/
theorem exists_three_slot_curved_replacement {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : Interpolation X}
    {H B : Set X} (logs : RadialLogarithms g H E) {K R : ℝ} (hc : SquareComparisonOn g K B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hR : 0 < R) (x : Fin 3 → X)
    (T : Tree X) (hT : T.LeavesIn (range x)) (hp : T.value g ∈ H)
    (hB : closedBall (T.value g) R ⊆ B)
    (hx : ∀ i, x i ∈ closedBall (T.value g) R) :
    ∃ s t : I, let U := Tree.join t (Tree.join s (.leaf (x 0)) (.leaf (x 1))) (.leaf (x 2))
      T.SameLeafLaw U ∧
        dist (U.value g) (T.value g) ≤ (5*K*R/3)*(1+K*R^2/3)*T.cost g := by
  obtain ⟨w,hw,hwt,hmean⟩ := tree_weights_three x T hT
  let b := w 0 + w 1
  have hb : 0 ≤ b := add_nonneg (hw 0) (hw 1)
  have hsum : b + w 2 = 1 := by simpa [b, Fin.sum_univ_succ, add_assoc] using hwt
  let t : I := ⟨w 2,hw 2,by linarith⟩
  let s : I := ⟨w 1 / b, div_nonneg (hw 1) hb, by
    by_cases hz : b = 0
    · simp [hz]
    · exact (div_le_one (lt_of_le_of_ne hb (Ne.symm hz))).2
        (le_add_of_nonneg_left (hw 0))⟩
  let U := Tree.join t (Tree.join s (.leaf (x 0)) (.leaf (x 1))) (.leaf (x 2))
  have hLaw : T.SameLeafLaw U := by
    intro f
    rw [hmean]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change w 0 * f (x 0) + (w 1 * f (x 1) + w 2 * f (x 2)) =
      (1-w 2)*((1-w 1/b)*f (x 0)+(w 1/b)*f (x 1))+w 2*f (x 2)
    rw [show 1-w 2 = b by linarith]
    by_cases hz : b = 0
    · have h₀ : w 0 = 0 := by dsimp [b] at hz; linarith only [hz,hw 0,hw 1]
      have h₁ : w 1 = 0 := by dsimp [b] at hz; linarith only [hz,hw 0,hw 1]
      simp [hz,h₀,h₁]
    · rw [mul_add, ← mul_assoc b, ← mul_assoc b, mul_sub, mul_one,
      show b*(w 1/b) = w 1 by field_simp [hz], show b-w 1 = w 0 by dsimp [b]; ring]
      ring
  let p := T.value g
  have hTball : T.LeavesIn (closedBall p R) := leaves_mono hT (by rintro _ ⟨i,rfl⟩; exact hx i)
  have hUball : U.LeavesIn (closedBall p R) := ⟨⟨hx 0,hx 1⟩,hx 2⟩
  have hvec : U.vectorAverage (logs.log p) = T.vectorAverage (logs.log p) := by
    apply ext_inner_left ℝ
    intro v
    rw [inner_vectorAverage, inner_vectorAverage, hLaw]
  have hq := Tree.replay_distance_of_matching_log_mean logs hc hs hK hR T U id hp hB hTball hUball hvec
  have hq' : dist (U.value g) p ≤ (5*K*R/3)*T.average (fun z => dist z p^2) := by
    have hrep : U.replace id = U := rfl
    rw [hrep] at hq
    simp only [id_eq, dist_self, zero_add, average_mul] at hq
    rw [← hLaw (fun v => dist v (T.value g) ^ 2)] at hq
    exact hq.trans_eq (by dsimp [p]; ring)
  have hnodes : T.NodesIn g (closedBall p R ∩ B) :=
    nodesIn_mono (nodes_of_leaves_ball g hTball) (fun _ h => ⟨h,hB h⟩)
  have hcost := average_dist_sq_upper_on hc (hB (mem_closedBall_self hR.le)) hnodes
  change _ - dist p p^2 ≤ _ at hcost
  simp only [dist_self, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hcost
  refine ⟨s,t,hLaw,hq'.trans ?_⟩
  calc
    _ ≤ (5*K*R/3) * ((1+K*R^2/3)*T.cost g) :=
      mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 5*K*R/3)
    _ = _ := by ring

end

end KKM.InterpolationTreeClipping.Oracle.ThreeLive

namespace KKM.InterpolationSharpness

open HullStageDescent

open ManifoldLength CartanHadamardNormalAtlas
open InterpolationTreeClipping InterpolationTreeClipping.Oracle.ThreeLive

/-- On the actual pinched atlas, any tree target on the three generators
admits a two-join replacement with cubic error. -/
theorem two_join_curved_error_upper {M ι : Type} [MetricSpace M]
    (A : HadamardThreeAtlas ι M) {K D : ℝ} (hK : 0 ≤ K) (hpin : A.pinched K) (hD : 0 < D)
    (x : Fin 3 → M) (hdiam : ∀ i j, dist (x i) (x j) ≤ D)
    (T : InterpolationTreeClipping.Tree M) (hT : T.LeavesIn (range x)) :
    ∃ s t : I, dist (A.interpolation.interp (A.interpolation.interp (x 0) (x 1) s) (x 2) t)
      (T.value A.interpolation) ≤ (5/3 : ℝ)*(1+K*D^2/3)*K*D^3 := by
  letI := A.complete
  letI := A.simplyConnected
  obtain ⟨hc,hs⟩ : SquareComparison A.interpolation K ∧ EndpointSpeed A.interpolation :=
    InterpolationManifoldExactQueries.constructed_comparison A.atlas A.transitions
      A.metricRegular A.christoffelRegular A.nonpositive A.distance_eq hK (A.sectionalBoundsOn hpin univ)
  let G := constructedExponentialChart A.atlas A.transitions A.christoffelRegular
    A.nonpositive A.distance_eq
  let B := extend A.transitions (fun p => (G p).chart)
  have hs₂ (i z) (hz : z ∈ (A.atlas.chart i).target) :
      ContDiffAt ℝ 2 (A.atlas.metric i).Γ z :=
    (A.christoffelRegular i z hz).of_le (WithTop.coe_le_coe.mpr le_top)
  let logs := radialLogarithms_of_normalAtlas B hc hs Sum.inr
    (normalAtlasData A.transitions G A.metricRegular hs₂ A.distance_eq)
    (fun p => (G p).center) univ
  let p := T.value A.interpolation
  have hX (i : Fin 3) : x i ∈ closedBall p D := by
    have hball : T.LeavesIn (closedBall (x i) D) :=
      leaves_mono hT (by rintro _ ⟨j,rfl⟩; exact hdiam j i)
    have hp := Tree.value_mem_of_nodesIn (nodes_of_leaves_ball A.interpolation hball)
    exact (dist_comm (x i) p).trans_le hp
  obtain ⟨s,t,_,hh⟩ := exists_three_slot_curved_replacement logs (hc.on univ) hs hK hD x T hT
    (mem_univ _) (subset_univ _) hX
  have hcost := Tree.average_dist_sq_of_lower hc.lower T p
  have hV : T.average (fun y => dist y p^2) ≤ D^2 := by
    rw [← Tree.average_const T (D^2)]
    apply Tree.average_mono_on_leaves hT
    rintro _ ⟨i,rfl⟩
    exact pow_le_pow_left₀ dist_nonneg (hX i) 2
  have hTD : T.cost A.interpolation ≤ D^2 := by
    change _ ≤ _ - dist p p^2 at hcost
    simpa only [dist_self, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] using hcost.trans
      (sub_le_sub_right hV (dist p p ^ 2))
  refine ⟨s,t, hh.trans ?_⟩
  calc
    _ ≤ (5*K*D/3)*(1+K*D^2/3)*D^2 :=
      mul_le_mul_of_nonneg_left hTD (by positivity)
    _ = _ := by ring

/-- The cubic scale of a single two-join replacement cannot be improved
uniformly, even with adaptive ordering and arbitrary join fractions. -/
theorem two_join_curved_error_lower :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, ∀ s t : I,
              c*K*D^3 ≤ dist z (H.interpolation.interp (H.interpolation.interp x y s) w t) := by
  obtain ⟨c,hc,hw⟩ := hadamard_depth_sharpness
  refine ⟨c/Real.sqrt 3,by positivity,?_⟩
  intro K D hK hD hKD
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,hlower,_⟩ := hw K D hK hD hKD 2
  letI : MetricSpace M := d
  refine ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,?_⟩
  intro x hx y hy w hw s t
  have hxy : H.interpolation.interp x y s ∈ stage H.interpolation.interp S 1 :=
    Or.inr ⟨x,hx,y,hy,s,rfl⟩
  have hw₁ : w ∈ stage H.interpolation.interp S 1 := Or.inl hw
  have hmem : H.interpolation.interp (H.interpolation.interp x y s) w t ∈
      stage H.interpolation.interp S 2 := Or.inr ⟨_,hxy,_,hw₁,t,rfl⟩
  have h₃ : ((2 : ℕ) : ℝ)+1 = 3 := by norm_num
  rw [h₃] at hlower
  have h := hlower.trans (infDist_le_dist_of_mem (x := z) hmem)
  convert h using 1
  ring

end KKM.InterpolationSharpness
