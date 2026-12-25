import InterpolationPowerStability
import InterpolationTriangleComparison

/-! Midpoint replay for power defects of compact sets. -/

open Filter Set Metric
open scoped unitInterval Topology

namespace KKM.InterpolationTreeClipping
open HullStageDescent

noncomputable section
variable {X : Type*} [MetricSpace X]

private def mid (g : Interpolation X) (x y : X) : X :=
  g.interp x y FiniteSampling.half

private theorem mid_dist {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (x y u v : X) :
    dist (mid g x y) (mid g u v) ≤ (dist x u + dist y v)/2 := by
  have h := paired_dist_le_of_lower hc hs x y u v FiniteSampling.half
  change _ ≤ (1-(1/2:ℝ))*dist x u+(1/2:ℝ)*dist y v at h
  unfold mid
  linarith

/-- Finite trees whose fractions are all one half. -/
inductive MidTree (X : Type*) where
  | leaf (x : X)
  | join (l r : MidTree X)

namespace MidTree

def value (g : Interpolation X) : MidTree X → X
  | .leaf x => x
  | .join l r => mid g (value g l) (value g r)

def leavesIn (A : Set X) : MidTree X → Prop
  | .leaf x => x ∈ A
  | .join l r => leavesIn A l ∧ leavesIn A r

def cost : MidTree X → ℝ
  | .leaf _ => 0
  | .join l r => 1+(cost l+cost r)/2

private theorem mem_hull {g : Interpolation X} {A : Set X} {T : MidTree X}
    (hT : T.leavesIn A) : T.value g ∈ hull g.interp A := by
  induction T with
  | leaf x => exact mem_iUnion.mpr ⟨0,hT⟩
  | join l r hl hr =>
    exact hull_segmentClosed g.interp A _ (hl hT.1) _ (hr hT.2) FiniteSampling.half

/-- Truncate the binary expansion after at most n midpoints. -/
def connect (l r : MidTree X) : ℕ → ℝ → MidTree X
  | 0, _ => l
  | n+1, t =>
    if t ≤ 1/2 then .join l (connect l r n (2*t))
    else .join (connect l r n (2*t-1)) r

omit [MetricSpace X] in
private theorem connect_leaves {A : Set X} {l r : MidTree X}
    (hl : l.leavesIn A) (hr : r.leavesIn A) (n : ℕ) (t : ℝ) :
    (l.connect r n t).leavesIn A := by
  induction n generalizing t with
  | zero => exact hl
  | succ n ih =>
    rw [connect]
    split
    · exact ⟨hl, ih _⟩
    · exact ⟨ih _, hr⟩

omit [MetricSpace X] in
private theorem connect_cost (l r : MidTree X) (n : ℕ) (t : ℝ) :
    (l.connect r n t).cost ≤ max l.cost r.cost+2 := by
  induction n generalizing t with
  | zero =>
    simp only [connect]
    linarith [le_max_left l.cost r.cost]
  | succ n ih =>
    rw [connect]
    split
    · simp only [cost]; linarith [le_max_left l.cost r.cost, ih (2*t)]
    · simp only [cost]; linarith [le_max_right l.cost r.cost, ih (2*t-1)]

private theorem connect_error {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (l r : MidTree X) (n : ℕ) (t : I) :
    dist ((l.connect r n t).value g) (g.interp (l.value g) (r.value g) t) ≤
      dist (l.value g) (r.value g)/(2:ℝ)^n := by
  let x := l.value g
  let y := r.value g
  induction n generalizing t with
  | zero =>
    change dist x (g.interp x y t) ≤ dist x y / (2:ℝ)^0
    rw [dist_comm, (hs x y t).1, pow_zero, div_one]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  | succ n ih =>
    rw [connect, pow_succ, ← div_div]
    split
    · rename_i ht
      let u : I := ⟨2*(t:ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
      have he : mid g x (g.interp x y u) = g.interp x y t := by
        unfold mid Interpolation.interp
        have h := g.subsegment x y (a := 0) (b := u) (u := (1/2:ℝ))
          ⟨le_rfl,zero_le_one⟩ u.2 u.2.1 (by constructor <;> norm_num)
        rw [g.left] at h
        convert h using 2
        simp only [u]
        ring
      rw [← he]
      apply (mid_dist hc hs _ _ _ _).trans
      simpa only [x,y,dist_self,zero_add] using div_le_div_of_nonneg_right (ih u) (by norm_num : (0:ℝ) ≤ 2)
    · rename_i ht
      let u : I := ⟨2*(t:ℝ)-1, by constructor <;> linarith [t.2.1, t.2.2, lt_of_not_ge ht]⟩
      have he : mid g (g.interp x y u) y = g.interp x y t := by
        have h := g.subsegment x y (a := u) (b := 1) (u := (1/2:ℝ))
          u.2 ⟨zero_le_one,le_rfl⟩ u.2.2 (by constructor <;> norm_num)
        rw [g.right] at h
        unfold mid Interpolation.interp
        convert h using 2
        simp only [u]
        ring
      rw [← he]
      apply (mid_dist hc hs _ _ _ _).trans
      simpa only [x,y,dist_self,add_zero] using div_le_div_of_nonneg_right (ih u) (by norm_num : (0:ℝ) ≤ 2)

end MidTree

/-- Every stage point admits midpoint approximations whose expected depth
is at most twice the original stage index. -/
private theorem stage_midpoints {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) {A : Set X}
    {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ hull g.interp A, ∀ y ∈ hull g.interp A, dist x y ≤ D)
    {m : ℕ} {x : X} (hx : x ∈ stage g.interp A m) (n : ℕ) :
    ∃ T : MidTree X, T.leavesIn A ∧ T.cost ≤ 2*(m:ℝ) ∧
      dist (T.value g) x ≤ (m:ℝ)* (D/(2:ℝ)^n) := by
  induction m generalizing x with
  | zero =>
    exact ⟨.leaf x,hx,by simp [MidTree.cost],by simp [MidTree.value]⟩
  | succ m ih =>
    rcases hx with hx | ⟨a,ha,b,hb,t,rfl⟩
    · obtain ⟨T,hT,hW,herr⟩ := ih hx
      exact ⟨T,hT,hW.trans (by push_cast; linarith),
        herr.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))⟩
    obtain ⟨L,hL,hWL,hdL⟩ := ih ha
    obtain ⟨R,hR,hWR,hdR⟩ := ih hb
    refine ⟨L.connect R n t, MidTree.connect_leaves hL hR n t, ?_, ?_⟩
    · exact (MidTree.connect_cost L R n t).trans (by
        have h := max_le hWL hWR
        push_cast
        linarith)
    · have hδ : dist (L.value g) (R.value g) ≤ D :=
        hdiam _ (MidTree.mem_hull hL) _ (MidTree.mem_hull hR)
      have h₁ := (MidTree.connect_error hc hs L R n t).trans
        (div_le_div_of_nonneg_right hδ (by positivity))
      have h₂ := (paired_dist_le_of_lower hc hs _ _ a b t).trans
        (add_le_add (mul_le_mul_of_nonneg_left hdL (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left hdR t.2.1))
      have h := (dist_triangle ((L.connect R n t).value g)
        (g.interp (L.value g) (R.value g) t) (g.interp a b t))
      push_cast
      calc
        _ ≤ _ := h
        _ ≤ _ := by linarith only [h₁,h₂]


private theorem sq_dist_change {x y o : X} {D : ℝ} (hx : dist x o ≤ D)
    (hy : dist y o ≤ D) : dist y o^2-dist x o^2 ≤ 2*D*dist x y := by
  have h := dist_triangle y x o
  rw [dist_comm y x] at h
  calc
    _ = (dist y o-dist x o)*(dist y o+dist x o) := by ring
    _ ≤ dist x y*(dist y o+dist x o) :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)
    _ ≤ 2*D*dist x y := by
      rw [mul_comm (2*D)]
      exact mul_le_mul_of_nonneg_left (by linarith) dist_nonneg

/-- The midpoint errors add with the node weights. The squared chord
lengths telescope against the replayed squared distances to o. -/
private theorem MidTree.replay {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    {A : Set X} (hA : IsCompact A) {o : X} (ho : o ∈ A)
    {D a b : ℝ} (hb : 0 ≤ b)
    (hdiam : ∀ x ∈ hull g.interp A, ∀ y ∈ hull g.interp A, dist x y ≤ D)
    (hdef : ∀ x ∈ A, ∀ y ∈ A, infDist (mid g x y) A ≤ a+b*dist x y^2)
    {T : MidTree X} (hT : T.leavesIn A) :
    ∃ y ∈ A, ∃ E : ℝ, 0 ≤ E ∧ dist (T.value g) y ≤ E ∧
      E ≤ a*T.cost+4*b*(D^2-dist y o^2+2*D*E) := by
  have hAo (x : X) (hx : x ∈ A) : dist x o ≤ D :=
    hdiam x (mem_iUnion.mpr ⟨0,hx⟩) o (mem_iUnion.mpr ⟨0,ho⟩)
  induction T with
  | leaf x =>
    refine ⟨x,hT,0,le_rfl,by simp [value],?_⟩
    simp only [cost,mul_zero,add_zero,zero_add]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hAo x hT) 2))
  | join L R il ir =>
    obtain ⟨x,hx,El,hel,hdl,hl⟩ := il hT.1
    obtain ⟨y,hy,Er,her,hdr,hr⟩ := ir hT.2
    let m := mid g x y
    obtain ⟨z,hz,hzmin⟩ := hA.exists_infDist_eq_dist ⟨o,ho⟩ m
    let e := dist m z
    have he : e ≤ a+b*dist x y^2 := by dsimp only [e]; rw [← hzmin]; exact hdef x hx y hy
    let E := e+(El+Er)/2
    refine ⟨z,hz,E,by dsimp [E,e]; positivity,?_ ,?_⟩
    · exact (dist_triangle _ m z).trans (by
        have h := (mid_dist hc hs _ _ x y).trans
          (div_le_div_of_nonneg_right (add_le_add hdl hdr) (by norm_num : (0:ℝ) ≤ 2))
        change dist (mid g (L.value g) (R.value g)) m ≤ _ at h
        change dist (mid g (L.value g) (R.value g)) m + e ≤ E
        dsimp [E]
        linarith only [h])
    · have hmo : dist m o ≤ D := hdiam m
        (hull_segmentClosed g.interp A x (mem_iUnion.mpr ⟨0,hx⟩)
          y (mem_iUnion.mpr ⟨0,hy⟩) FiniteSampling.half)
        o (mem_iUnion.mpr ⟨0,ho⟩)
      have hmove : dist z o^2-dist m o^2 ≤ 2*D*e := sq_dist_change hmo (hAo z hz)
      have hcat' := hcat o x y FiniteSampling.half
      change dist m o^2 ≤ (1-(1/2:ℝ))*dist x o^2+(1/2:ℝ)*dist y o^2 -
        (1-(1/2:ℝ))*(1/2:ℝ)*dist x y^2 at hcat'
      have henergy : dist z o^2+dist x y^2/4 ≤ (dist x o^2+dist y o^2)/2+2*D*e := by
        linarith only [hmove,hcat']
      have hscaled := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 4*b by positivity)
      simp only [cost]
      dsimp [E]
      linarith only [hscaled,he,hl,hr]

private theorem rpow_le_one_add {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    x^p ≤ 1+x := by
  by_cases h : x ≤ 1
  · have := Real.rpow_le_rpow hx h hp
    rw [Real.one_rpow] at this
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp₁
    rw [Real.rpow_one] at this
    linarith

/-- The cost bound uses a linear majorant for the power of the squared
chord length. A single scale works at every node of the tree. -/
private theorem MidTree.infDist_le {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    {A : Set X} (hA : IsCompact A) {o : X} (ho : o ∈ A)
    {D ε q M : ℝ} (hD : 0 < D) (hε : 0 ≤ ε) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hM : 0 < M) (hdiam : ∀ x ∈ hull g.interp A, ∀ y ∈ hull g.interp A, dist x y ≤ D)
    (hdef : ∀ x ∈ A, ∀ y ∈ A, infDist (mid g x y) A ≤ ε*(dist x y)^q)
    {T : MidTree X} (hT : T.leavesIn A) (hcost : T.cost ≤ M) :
    infDist (T.value g) A ≤ 16*(ε*D^q*M^((2-q)/2)) := by
  let p := q/2
  let B := ε*D^q*M^((2-q)/2)
  let a := B/M
  let b := B/D^2
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : 0 ≤ a := div_nonneg hB hM.le
  have hb : 0 ≤ b := div_nonneg hB (sq_nonneg _)
  have haM : a*M = B := div_mul_cancel₀ _ hM.ne'
  have hbD : b*D^2 = B := div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')
  by_cases hsmall : 16*B ≤ D
  · have hbound (l : ℝ) (hl : 0 ≤ l) : ε*l^q ≤ a+b*l^2 := by
      have hmajor := mul_le_mul_of_nonneg_left
        (rpow_le_one_add (x := M*l^2/D^2) (by positivity) hp hp₁) ha
      have hlhs : a*(M*l^2/D^2)^p = ε*l^q := by
        have hdq : (D^2)^p = D^q := by
          rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le]
          congr 1
          dsimp [p]
          ring
        have hlq : (l^2)^p = l^q := by
          rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl]
          congr 1
          dsimp [p]
          ring
        have hm : M^((2-q)/2)*M^p = M := by
          rw [← Real.rpow_add hM, show (2-q)/2+p = 1 by dsimp [p]; ring, Real.rpow_one]
        rw [Real.div_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hM.le (sq_nonneg _),
          hdq,hlq]
        dsimp [a,B]
        field_simp [hM.ne', (Real.rpow_pos_of_pos hD q).ne']
        linear_combination ε*D^q*l^q*hm
      have hrhs : a*(1+M*l^2/D^2) = a+b*l^2 := by
        rw [mul_add,mul_one,← mul_div_assoc,← mul_assoc,haM]
        dsimp [b]
        ring
      rw [hlhs,hrhs] at hmajor
      exact hmajor
    obtain ⟨y,hy,E,hE,hd,hbudget⟩ :=
      MidTree.replay hc hs hcat hA ho hb hdiam
        (fun x hx y hy => (hdef x hx y hy).trans (hbound _ dist_nonneg)) hT
    have hW := (mul_le_mul_of_nonneg_left hcost ha).trans_eq haM
    have h₁ : E ≤ 5*B+8*(b*D)*E := by
      have hnon := mul_nonneg hb (sq_nonneg (dist y o))
      linear_combination hbudget + hW + 4*hnon + 4*hbD
    have h₂ : 8*(b*D) ≤ (1/2:ℝ) := by
      have heq : 8*(b*D) = (8*B)/D := by dsimp [b]; field_simp [hD.ne']; ring
      rw [heq, div_le_iff₀ hD]
      linarith only [hsmall]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hE
    exact (infDist_le_dist_of_mem hy).trans (hd.trans (show E ≤ 16*B by linarith only [h₁,h₃,hB]))
  · exact (infDist_le_dist_of_mem ho).trans ((hdiam _ (MidTree.mem_hull hT) _
      (mem_iUnion.mpr ⟨0,ho⟩)).trans (le_of_not_ge hsmall))


/-- The distance to the generators at stage m is controlled by the midpoint
defect and the expected depth bound for the binary approximations. -/
theorem midpoint_replay_stage_bound_of_lower {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    {A : Set X} (hA : IsCompact A) (hne : A.Nonempty)
    {D ε q : ℝ} (hD : 0 < D) (hε : 0 ≤ ε) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hdiam : ∀ x ∈ hull g.interp A, ∀ y ∈ hull g.interp A, dist x y ≤ D)
    (hdef : ∀ x ∈ A, ∀ y ∈ A,
      infDist (g.interp x y FiniteSampling.half) A ≤ ε*(dist x y)^q)
    {m : ℕ} (hm : 1 ≤ m) {x : X} (hx : x ∈ stage g.interp A m) :
    infDist x A ≤ 32*(ε*D^q*(m:ℝ)^((2-q)/2)) := by
  obtain ⟨o,ho⟩ := hne
  let M := 2*(m:ℝ)
  let B := 16*(ε*D^q*M^((2-q)/2))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM : 0 < M := by dsimp [M]; positivity
  have hseq : Tendsto (fun n : ℕ => B+(m:ℝ)*(D/(2:ℝ)^n)) atTop (𝓝 B) := by
    have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := (tendsto_const_nhds (x := B) (f := atTop)).add
      (hpow.const_mul ((m:ℝ)*D))
    convert h using 2
    · simp [div_pow]; ring
    · ring
  have hxB : infDist x A ≤ B := by
    apply ge_of_tendsto hseq
    apply Eventually.of_forall
    intro n
    obtain ⟨T,hT,hW,hd⟩ := stage_midpoints hc hs hD.le hdiam hx n
    have hr := T.infDist_le hc hs hcat hA ho hD hε hq hq₂ hM hdiam hdef hT hW
    have ht := infDist_le_infDist_add_dist (x := x) (y := T.value g) (s := A)
    rw [dist_comm x] at ht
    exact ht.trans (add_le_add hr hd)
  have he : (2:ℝ)^((2-q)/2) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show (2-q)/2 ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  apply hxB.trans
  dsimp only [B,M]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hm'.le]
  have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hm'.le ((2-q)/2))
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 16*(ε*D^q) by positivity)
  linarith only [hh]

theorem midpoint_replay_stage_bound {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    {A : Set X} (hA : IsCompact A) (hne : A.Nonempty)
    {D ε q : ℝ} (hD : 0 < D) (hε : 0 ≤ ε) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hdiam : ∀ x ∈ hull g.interp A, ∀ y ∈ hull g.interp A, dist x y ≤ D)
    (hdef : ∀ x ∈ A, ∀ y ∈ A,
      infDist (g.interp x y FiniteSampling.half) A ≤ ε*(dist x y)^q)
    {m : ℕ} (hm : 1 ≤ m) {x : X} (hx : x ∈ stage g.interp A m) :
    infDist x A ≤ 32*(ε*D^q*(m:ℝ)^((2-q)/2)) :=
  midpoint_replay_stage_bound_of_lower hc.lower hs hcat hA hne hD hε hq hq₂ hdiam hdef hm hx

open InterpolationPowerStability

/-- Euclidean vertex comparison supplies the lower split inequality. -/
theorem CatZeroVertexComparison.lowerSquareComparison {g : Interpolation X}
    (hcat : CatZeroVertexComparison g) : LowerSquareComparison g := by
  intro b x y t
  have h := hcat b x y t
  unfold euclideanModelSq at h
  unfold splitCost
  linarith only [h]

/-- Combine midpoint replay with a curvature-dependent approximation of the
closed hull by the stages of depth 3k. The depth estimate is an explicit input. -/
theorem hausdorff_power_stability_upper_of_lower {g : Interpolation X} {A : Set X}
    {K D ε q C₀ : ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hD : 0 < D) (hdiamA : diam A ≤ D) (hK : 0 < K) (hC₀ : 0 ≤ C₀)
    (hc : LowerSquareComparison g) (hcat : CatZeroVertexComparison g)
    (hs : EndpointSpeed g) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ A, ∀ y ∈ A, infDist (g.interp x y FiniteSampling.half) A ≤ ε*(dist x y)^q)
    (hdepth : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closure (hull g.interp A),
      infDist x (stage g.interp A (3*k)) ≤ C₀*K*D^3/Real.sqrt (k:ℝ)) :
    hausdorffDist A (closure (hull g.interp A)) ≤
      3*(96+C₀)*stabilityGapScale q K D ε := by
  classical
  let sigma := ε*D^(q-1)
  let kappa := K*D^2
  let v := (2-q)/2
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hkappa : 0 < kappa := by dsimp [kappa]; positivity
  have hDP : D^(3-q)*D^(q-1) = D^2 := by
    rw [← Real.rpow_add hD, show 3-q+(q-1) = 2 by ring, Real.rpow_two]
  have hsigmakappa : sigma ≤ kappa := by
    dsimp only [sigma,kappa]
    rw [← hDP,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεD (Real.rpow_nonneg hD.le (q-1))
  obtain ⟨k,hk,hopt⟩ := optimize_stability_depth hsigma hkappa hsigmakappa hq hq₂
  let P := stage g.interp A (3*k)
  let Q := closure (hull g.interp A)
  have hP : P.Nonempty := hne.mono (stage_mono _ _ (Nat.zero_le _))
  have hdiam := closure_hull_dist_le (g := g)
    (fun _ hx _ hy => (dist_le_diam_of_mem hA.isBounded hx hy).trans hdiamA)
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsigmaD : D*sigma = ε*D^q := by
    dsimp only [sigma]
    calc
      _ = ε*(D^(1:ℝ)*D^(q-1)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hD, show 1+(q-1) = q by ring]
  have hRP (x : X) (hx : x ∈ P) : infDist x A ≤ 96*(D*sigma*(k:ℝ)^v) := by
    have h := midpoint_replay_stage_bound_of_lower hc hs hcat hA hne hD hε.le hq hq₂
      (fun x hx y hy => hdiam x (subset_closure hx) y (subset_closure hy))
      hdef (show 1 ≤ 3*k by omega) hx
    refine h.trans ?_
    have h₃ : (3:ℝ)^v ≤ 3 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 3 by norm_num)
        (show v ≤ 1 by dsimp [v]; linarith)
      rwa [Real.rpow_one] at hh
    change 32*(ε*D^q*((3*k:ℕ):ℝ)^v) ≤ _
    rw [Nat.cast_mul,Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hkpos.le, hsigmaD]
    have hh := mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ ε*D^q*(k:ℝ)^v by positivity)
    linarith only [hh]
  have hRQ (x : X) (hx : x ∈ Q) :
      infDist x A ≤ 96*(D*sigma*(k:ℝ)^v) + C₀*D*(kappa/Real.sqrt (k:ℝ)) := by
    let B := 96*(D*sigma*(k:ℝ)^v)
    have hnear : infDist x A ≤ infDist x P + B := by
      by_contra! h
      obtain ⟨y,hy,hyx⟩ := (infDist_lt_iff hP).1
        (show infDist x P < infDist x A-B by linarith only [h])
      have hh := (infDist_le_infDist_add_dist (x := x) (y := y) (s := A)).trans
        (add_le_add_right (hRP y hy) (dist x y))
      change infDist x A ≤ B+dist x y at hh
      linarith only [hyx,hh]
    have hh := hdepth k hk x hx
    dsimp only [B] at hnear
    change infDist x P ≤ _ at hh
    have heq : C₀*K*D^3/Real.sqrt (k:ℝ) = C₀*D*(kappa/Real.sqrt (k:ℝ)) := by
      dsimp only [kappa]
      rw [← mul_div_assoc]
      ring
    rw [heq] at hh
    linarith only [hnear,hh]
  have hratio : sigma/kappa = ε/(K*D^(3-q)) := by
    have hden : 0 < K*D^(3-q) := by positivity
    apply (div_eq_div_iff hkappa.ne' hden.ne').2
    dsimp only [sigma,kappa]
    calc
      _ = ε*K*(D^(3-q)*D^(q-1)) := by ring
      _ = _ := by rw [hDP]; ring
  have hscale : D*(kappa^(1-stabilityExponent q)*sigma^(stabilityExponent q)) =
      stabilityGapScale q K D ε := by
    obtain ⟨_,_,_,hphys⟩ := stability_power_parameter hq₂ hK hD hε hεD
    obtain ⟨_,_,_,hunit⟩ := stability_power_parameter (D := 1) hq₂ hkappa zero_lt_one hsigma
      (by simpa only [Real.one_rpow,mul_one] using hsigmakappa)
    have hunit' : kappa*(sigma/kappa)^(stabilityExponent q) =
        kappa^(1-stabilityExponent q)*sigma^(stabilityExponent q) := by
      simpa only [Real.one_rpow,one_pow,mul_one,stabilityGapScale] using hunit
    rw [← hunit', hratio, ← mul_assoc]
    change D*(K*D^2)*(ε/(K*D^(3-q)))^(stabilityExponent q) = _
    rw [show D*(K*D^2) = K*D^3 by ring]
    exact hphys
  have hmul : 0 ≤ (96+C₀)*D := by positivity
  have hopt' := mul_le_mul_of_nonneg_left hopt hmul
  have hbound :
      96*(D*sigma*(k:ℝ)^v) + C₀*D*(kappa/Real.sqrt (k:ℝ)) ≤
        3*(96+C₀)*stabilityGapScale q K D ε := by
    rw [← hscale]
    have hx : 0 ≤ C₀*D*(sigma*(k:ℝ)^v) := by positivity
    have hy : 0 ≤ 96*D*(kappa/Real.sqrt (k:ℝ)) := by positivity
    dsimp only [v] at hx ⊢
    linarith only [hopt',hx,hy]
  have hnon : 0 ≤ 3*(96+C₀)*stabilityGapScale q K D ε := by
    unfold stabilityGapScale
    positivity
  apply hausdorffDist_le_of_infDist hnon
  · intro x hx
    rw [infDist_zero_of_mem (show x ∈ Q from subset_closure (mem_iUnion.mpr ⟨0,hx⟩))]
    exact hnon
  · intro x hx
    exact (hRQ x hx).trans hbound

theorem hausdorff_power_stability_upper {g : Interpolation X} {A : Set X}
    {K D ε q C₀ : ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hD : 0 < D) (hdiamA : diam A ≤ D) (hK : 0 < K) (hC₀ : 0 ≤ C₀)
    (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ A, ∀ y ∈ A, infDist (g.interp x y FiniteSampling.half) A ≤ ε*(dist x y)^q)
    (hdepth : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closure (hull g.interp A),
      infDist x (stage g.interp A (3*k)) ≤ C₀*K*D^3/Real.sqrt (k:ℝ)) :
    hausdorffDist A (closure (hull g.interp A)) ≤
      3*(96+C₀)*stabilityGapScale q K D ε :=
  hausdorff_power_stability_upper_of_lower hA hne hD hdiamA hK hC₀
    (squareComparison_of_triangleComparison hK.le hcat hcbb).lower
    hcat hs hq hq₂ hε hεD hdef hdepth


end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.midpoint_replay_stage_bound
#print axioms KKM.InterpolationTreeClipping.hausdorff_power_stability_upper
