import InterpolationGramPositivity

/-! The fourth moment of the leaves after grafting trees at a clipped root. -/

open Set Metric
open scoped InnerProductSpace unitInterval

namespace KKM.InterpolationTreeClipping

namespace Tree

variable {X : Type*}

/-- Attach a tree at every leaf. All leaf occurrences are retained. -/
def graft (T : Tree X) (U : X → Tree X) : Tree X :=
  match T with
  | .leaf x => U x
  | .join t l r => .join t (l.graft U) (r.graft U)

theorem graft_average (T : Tree X) (U : X → Tree X) (f : X → ℝ) :
    (T.graft U).average f = T.average (fun x => (U x).average f) := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [graft,average,il,ir]

variable [MetricSpace X]

theorem graft_value (g : Interpolation X) (T : Tree X) (U : X → Tree X) :
    (T.graft U).value g = (T.replace (fun x => (U x).value g)).value g := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [graft,replace,value,il,ir]

omit [MetricSpace X] in
theorem average_sub (T : Tree X) (f h : X → ℝ) :
    T.average (fun x => f x-h x) = T.average f-T.average h := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [average,il,ir]; ring

omit [MetricSpace X] in
private theorem replace_leaves {T : Tree X} {S A : Set X} (hT : T.LeavesIn S)
    (f : X → X) (hf : ∀ x ∈ S, f x ∈ A) : (T.replace f).LeavesIn A := by
  induction T with
  | leaf x => exact hf x hT
  | join t l r il ir => exact ⟨il hT.1,ir hT.2⟩

private theorem nodesIn_ball_of_leaves {g : Interpolation X} {T : Tree X} {p : X} {R : ℝ}
    (hT : T.LeavesIn (closedBall p R)) : T.NodesIn g (closedBall p R) := by
  induction T with
  | leaf _ => exact hT
  | join t l r il ir =>
    exact ⟨g.mem_closedBall (value_mem_of_nodesIn (il hT.1))
      (value_mem_of_nodesIn (ir hT.2)) t,il hT.1,ir hT.2⟩

theorem nodesIn_inter {g : Interpolation X} {T : Tree X} {A B : Set X}
    (hA : T.NodesIn g A) (hB : T.NodesIn g B) : T.NodesIn g (A ∩ B) := by
  induction T with
  | leaf _ => exact ⟨hA,hB⟩
  | join t l r il ir => exact ⟨⟨hA.1,hB.1⟩,il hA.2.1 hB.2.1,ir hA.2.2 hB.2.2⟩

theorem finite_nodes (g : Interpolation X) (T : Tree X) :
    ∃ A : Set X, A.Finite ∧ T.NodesIn g A := by
  induction T with
  | leaf x => exact ⟨{x},finite_singleton x,by simp [NodesIn]⟩
  | join t l r il ir =>
    obtain ⟨A,hA,hl⟩ := il
    obtain ⟨B,hB,hr⟩ := ir
    exact ⟨insert ((join t l r).value g) (A ∪ B),(hA.union hB).insert _,
      ⟨mem_insert _ _,nodesIn_mono hl (subset_union_left.trans (subset_insert _ _)),
        nodesIn_mono hr (subset_union_right.trans (subset_insert _ _))⟩⟩

omit [MetricSpace X] in
private theorem vectorAverage_replace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Tree X) (f : X → X) (v : X → E) :
    (T.replace f).vectorAverage v = T.vectorAverage (v ∘ f) := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [replace,vectorAverage,il,ir]

theorem potential_bounds {o x : X} (hx : dist x o ≤ 1) :
    1 ≤ Depth.potential 1 o x ∧ Depth.potential 1 o x ≤ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg hx 2
  simp only [Depth.potential,one_pow,mul_one] at *
  exact ⟨by linarith only [h],by linarith only [sq_nonneg (dist x o)]⟩

private theorem potential_diff {p o z : X} {δ : ℝ}
    (hp : dist p o ≤ 1) (hz : dist z o ≤ 1) (hd : dist z p ≤ δ) :
    |Depth.potential 1 o z-Depth.potential 1 o p| ≤ 2*δ := by
  have h := abs_dist_sub_le z p o
  have h' : 0 ≤ dist z o+dist p o := add_nonneg dist_nonneg dist_nonneg
  have h'' : dist z o+dist p o ≤ 2 := by linarith
  calc
    _ = |dist z o-dist p o| *(dist z o+dist p o) := by
      rw [← abs_of_nonneg h',← abs_mul,← abs_neg (Depth.potential 1 o z-Depth.potential 1 o p)]
      congr 1
      unfold Depth.potential
      ring
    _ ≤ δ*2 := mul_le_mul (h.trans hd) h'' h' (dist_nonneg.trans hd)
    _ = _ := by ring

private theorem potential_square_average {g : Interpolation X} {K δ : ℝ}
    (hc : SquareComparison g K) (o : X) (T : Tree X)
    (hp : dist (T.value g) o ≤ 1)
    (hT : T.LeavesIn {z | dist z (T.value g) ≤ δ ∧ dist z o ≤ 1}) :
    T.average (Depth.potential 1 o) ≤ Depth.potential 1 o (T.value g) ∧
      T.average (fun z => (Depth.potential 1 o z)^2) ≤ (Depth.potential 1 o (T.value g))^2+4*δ^2 := by
  let W := Depth.potential 1 o
  let P := W (T.value g)
  have hP : 0 ≤ P := zero_le_one.trans (potential_bounds hp).1
  have hcost := T.average_dist_sq_lower hc o
  have hmean : T.average W ≤ P := by
    change T.average (fun z => 2*1^2-dist z o^2) ≤ _
    rw [average_sub,average_const]
    dsimp [P,W,Depth.potential]
    linarith only [hcost,T.cost_nonneg g]
  refine ⟨hmean,?_⟩
  have h := average_mono_on_leaves hT (f := fun z => (W z)^2)
    (g := fun z => (4*δ^2+2*P*W z)-P^2) (by
      intro z hz
      have hd := potential_diff hp hz.2 hz.1
      have hsq := pow_le_pow_left₀ (abs_nonneg (W z-P)) hd 2
      rw [sq_abs] at hsq
      change (W z)^2 ≤ (4*δ^2+2*P*W z)-P^2
      nlinarith only [hsq])
  rw [average_sub,average_add,average_const,average_const,average_mul] at h
  have hmul := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2*P by positivity)
  change _ ≤ P^2+4*δ^2
  linarith only [h,hmul]

omit [MetricSpace X] in
private theorem leavesIn_mono' {T : Tree X} {A B : Set X} (hT : T.LeavesIn A) (hAB : A ⊆ B) :
    T.LeavesIn B := by
  induction T with
  | leaf x => exact hAB hT
  | join t l r il ir => exact ⟨il hT.1,ir hT.2⟩

/-- An explicit pre-asymptotic version of (F) for actual grafted trees.
The displacement budget is b W(p), with W(x)=2-d(x,o)². -/
theorem graft_fourth_moment_bound {g : Interpolation X} {K b δ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (o : X) (T : Tree X) (U : X → Tree X)
    (hp : dist (T.value g) o ≤ 1)
    (hT : T.LeavesIn {z | dist z (T.value g) ≤ δ ∧ dist z o ≤ 1 ∧
        dist z ((U z).value g) ≤ b*Depth.potential 1 o z ∧
        (U z).LeavesIn (closedBall ((U z).value g) δ)}) :
    let p := T.value g
    let q := (T.graft U).value g
    let e := b*Depth.potential 1 o p
    let slack := e-dist p q
    let R := δ+2*b
    let errorSq := (4*K/3)*R^4
    (T.graft U).average (fun y => dist y q^4) ≤
      108*δ^4+864*e^3*slack+
        432*e^2*(4*b^2*δ^2+(10*K/3)*R^4)+12*errorSq^2 := by
  dsimp only
  let p := T.value g
  let f := fun z => (U z).value g
  let T' := T.replace f
  let q := T'.value g
  let W := Depth.potential 1 o
  let e := b*W p
  let d := dist p q
  let slack := e-d
  let R := δ+2*b
  let errorSq := (4*K/3)*R^4
  let S := {z | dist z p ≤ δ ∧ dist z o ≤ 1 ∧
    dist z (f z) ≤ b*W z ∧ (U z).LeavesIn (closedBall (f z) δ)}
  have hS : T.LeavesIn S := hT
  have hq : (T.graft U).value g = q := graft_value g T U
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he₁ : b ≤ e := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (potential_bounds hp).1 hb
  have he₀ : 0 ≤ e := hb.trans he₁
  have hpot := potential_square_average hc o T hp (leavesIn_mono' hS
    (fun _ hz => ⟨hz.1,hz.2.1⟩))
  have hmove (z) (hz : z ∈ S) : dist z (f z) ≤ 2*b :=
    hz.2.2.1.trans (by simpa only [mul_comm b 2] using
      mul_le_mul_of_nonneg_left (potential_bounds hz.2.1).2 hb)
  have hd : d ≤ e := by
    have h := average_mono_on_leaves hS (fun z hz => hz.2.2.1)
    rw [average_mul] at h
    exact (replacement_distance_le hc hs T f).trans
      (h.trans (mul_le_mul_of_nonneg_left hpot.1 hb))
  have hball : T.NodesIn g (closedBall p R) := nodesIn_ball_of_leaves
    (leavesIn_mono' hS (fun z hz => hz.1.trans (by dsimp [R]; linarith)))
  have hball' : T'.NodesIn g (closedBall p R) := nodesIn_ball_of_leaves
    (replace_leaves hS f (fun z hz => by
      apply mem_closedBall.2
      have h := dist_triangle (f z) z p
      rw [dist_comm (f z) z] at h
      dsimp [R]
      linarith only [h,hmove z hz,hz.1]))
  have hqR : dist q p ≤ R := value_mem_of_nodesIn hball'
  obtain ⟨A,hA,hNA⟩ := finite_nodes g T
  obtain ⟨A',hA',hNA'⟩ := finite_nodes g T'
  let C := A ∪ A'
  obtain ⟨log,hnorm,hshort,hfirst⟩ :=
    finiteLogComparison_of_squareComparison hc hs hK p C (hA.union hA')
  have hNC : T.NodesIn g C := nodesIn_mono hNA subset_union_left
  have hNC' : T'.NodesIn g C := nodesIn_mono hNA' subset_union_right
  have hpC : p ∈ C := value_mem_of_nodesIn hNC
  have hqC : q ∈ C := value_mem_of_nodesIn hNC'
  let S' := {z | z ∈ S ∧ z ∈ C ∧ f z ∈ C}
  have hS' : T.LeavesIn S' := by
    have hPair {L : Tree X} (hL : L.LeavesIn S) (h₀ : L.LeavesIn C)
        (h₁ : (L.replace f).LeavesIn C) : L.LeavesIn S' := by
      induction L with
      | leaf z => exact ⟨hL,h₀,h₁⟩
      | join t l r il ir => exact ⟨il hL.1 h₀.1 h₁.1,ir hL.2 h₀.2 h₁.2⟩
    exact hPair hS (leavesIn_of_nodesIn hNC) (leavesIn_of_nodesIn hNC')
  have hdir (L : Tree X) (hL : L.NodesIn g (closedBall p R)) (hC : L.NodesIn g C) :
      |⟪log q,L.vectorAverage log-log (L.value g)⟫_ℝ| ≤ (5*K/6)*R^4 := by
    have hN := nodesIn_mono (nodesIn_inter hL hC) (B := {x | x ∈ closedBall p R ∧
      FirstVariation g p q log x}) (fun x hx => ⟨hx.1,hfirst q hqC x hx.2⟩)
    have h := tree_directional_inner_bound hc hK hR hqR hN
    have hV : L.average (fun x => dist x p^2) ≤ R^2 := by
      rw [← average_const L (R^2)]
      exact average_mono_on_leaves (leavesIn_of_nodesIn hL)
        (fun x hx => pow_le_pow_left₀ dist_nonneg hx 2)
    exact h.trans ((mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring))
  have hp₀ : log p = 0 := norm_eq_zero.mp ((hnorm p hpC).trans (dist_self p))
  have hqn : ‖log q‖ = d := (hnorm q hqC).trans (dist_comm q p)
  have hD₀ := abs_le.mp (hdir T hball hNC)
  have hD₁ := abs_le.mp (hdir T' hball' hNC')
  change _ ≤ ⟪log q,T.vectorAverage log-log p⟫_ℝ ∧ _ at hD₀
  rw [hp₀,sub_zero] at hD₀
  rw [inner_sub_right,vectorAverage_replace,real_inner_self_eq_norm_sq,hqn] at hD₁
  let Dv := fun z => log (f z)-log z
  let Z := fun z => Dv z-log q
  have hinner : d^2-(5*K/3)*R^4 ≤ T.average (fun z => ⟪log q,Dv z⟫_ℝ) := by
    simp only [Dv,inner_sub_right,average_sub,← inner_vectorAverage]
    rw [Function.comp_def] at hD₁
    nlinarith only [hD₀.2,hD₁.1]
  have hDv (z) (hz : z ∈ S') : ‖Dv z‖ ≤ b*W z :=
    (hshort (f z) hz.2.2 z hz.2.1).trans (by rw [dist_comm]; exact hz.1.2.2.1)
  have hDv₂ : T.average (fun z => ‖Dv z‖^2) ≤ e^2+4*b^2*δ^2 := by
    have h := average_mono_on_leaves hS' (f := fun z => ‖Dv z‖^2)
      (g := fun z => b^2*(W z)^2) (by
        intro z hz
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hDv z hz) 2)
    rw [average_mul] at h
    have h' := mul_le_mul_of_nonneg_left hpot.2 (sq_nonneg b)
    change _ ≤ (b*W p)^2+4*b^2*δ^2
    linarith only [h,h']
  have hsigma : e^2-d^2 ≤ 2*e*slack := by
    dsimp [slack]
    nlinarith only [sq_nonneg (e-d)]
  have hZ₂ : T.average (fun z => ‖Z z‖^2) ≤ 2*e*slack+4*b^2*δ^2+(10*K/3)*R^4 := by
    have heq (z : X) : ‖Z z‖^2 = ‖Dv z‖^2-(2:ℝ)*⟪log q,Dv z⟫_ℝ+d^2 := by
      simp only [Z,norm_sub_sq_real,real_inner_comm (log q),hqn]
    rw [show (fun z => ‖Z z‖^2) = _ from funext heq,
      average_add,average_sub,average_mul,average_const]
    calc
      _ ≤ (e^2+4*b^2*δ^2)-2*(d^2-(5*K/3)*R^4)+d^2 :=
        add_le_add_right (sub_le_sub hDv₂ (mul_le_mul_of_nonneg_left hinner (by norm_num))) _
      _ = (e^2-d^2)+4*b^2*δ^2+(10*K/3)*R^4 := by ring
      _ ≤ _ := add_le_add_right (add_le_add_right hsigma _) _
  have hZ (z) (hz : z ∈ S') : ‖Z z‖ ≤ 3*e := by
    have h := (norm_sub_le (Dv z) (log q)).trans
      (add_le_add ((hDv z hz).trans (by
        simpa only [mul_comm b 2] using
          mul_le_mul_of_nonneg_left (potential_bounds hz.1.2.1).2 hb))
        (hqn.trans_le hd))
    linarith only [h,he₁]
  have hZ₄ : T.average (fun z => ‖Z z‖^4) ≤
      18*e^3*slack+9*e^2*(4*b^2*δ^2+(10*K/3)*R^4) := by
    have h := average_mono_on_leaves hS' (f := fun z => ‖Z z‖^4)
      (g := fun z => (9*e^2)*‖Z z‖^2) (by
        intro z hz
        have h := pow_le_pow_left₀ (norm_nonneg _) (hZ z hz) 2
        have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖Z z‖)
        change ‖Z z‖^4 ≤ (9*e^2)*‖Z z‖^2
        nlinarith only [h'])
    rw [average_mul] at h
    have h' := mul_le_mul_of_nonneg_left hZ₂ (show 0 ≤ 9*e^2 by positivity)
    linarith only [h,h']
  have hpoint (z) (hz : z ∈ S') (y) (hy : y ∈ closedBall (f z) δ) :
      dist y q^4 ≤ 108*δ^4+48*‖Z z‖^4+12*errorSq^2 := by
    have hRz : dist (f z) p ≤ R := by
      have h := dist_triangle (f z) z p
      rw [dist_comm (f z) z] at h
      dsimp [R]
      linarith only [h,hmove z hz.1,hz.1.1]
    have he' := (directionalError_bounds_of_le hc hR hqR
      (by rw [dist_comm]; exact hRz) (hfirst q hqC (f z) hz.2.2)).2
    have hlogerr : dist (f z) q^2 ≤ ‖log q-log (f z)‖^2+errorSq := by
      rw [norm_sub_sq_real,hqn,hnorm (f z) hz.2.2]
      unfold directionalError at he'
      rw [dist_comm q (f z),dist_comm q p,dist_comm p (f z)] at he'
      change _ ≤ _ at he'
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hRz 2)
        (show 0 ≤ 4*(K*R^2/3) by positivity)
      dsimp [errorSq]
      linarith only [he',h]
    have hzNorm : ‖log z‖ ≤ δ := (hnorm z hz.2.1).trans_le hz.1.1
    have hVec : ‖log q-log (f z)‖ ≤ δ+‖Z z‖ := by
      rw [show log q-log (f z) = -Z z-log z by dsimp [Z,Dv]; abel]
      have h := norm_sub_le (-Z z) (log z)
      rw [norm_neg] at h
      linarith only [h,hzNorm]
    have hqDist : dist y q ≤ δ+dist (f z) q := by
      linarith only [dist_triangle y (f z) q,(show dist y (f z) ≤ δ from hy)]
    have hSq₁ := pow_le_pow_left₀ dist_nonneg hqDist 2
    have hSq₂ := pow_le_pow_left₀ (norm_nonneg _) hVec 2
    have hSq : dist y q^2 ≤ 6*δ^2+4*‖Z z‖^2+2*errorSq := by
      nlinarith only [hSq₁,hSq₂,hlogerr,sq_nonneg (δ-dist (f z) q),sq_nonneg (δ-‖Z z‖)]
    have h := pow_le_pow_left₀ (sq_nonneg (dist y q)) hSq 2
    nlinarith only [h,sq_nonneg (6*δ^2-4*‖Z z‖^2),sq_nonneg (6*δ^2-2*errorSq),
      sq_nonneg (4*‖Z z‖^2-2*errorSq)]
  rw [hq,graft_average]
  change T.average (fun z => (U z).average (fun y => dist y q^4)) ≤
    108*δ^4+864*e^3*slack+432*e^2*(4*b^2*δ^2+(10*K/3)*R^4)+12*errorSq^2
  have h := average_mono_on_leaves hS'
    (f := fun z => (U z).average (fun y => dist y q^4))
    (g := fun z => (108*δ^4+48*‖Z z‖^4)+12*errorSq^2) (by
      intro z hz
      change (U z).average (fun y => dist y q^4) ≤ (108*δ^4+48*‖Z z‖^4)+12*errorSq^2
      rw [← average_const (U z) ((108*δ^4+48*‖Z z‖^4)+12*errorSq^2)]
      exact average_mono_on_leaves hz.1.2.2.2 (hpoint z hz))
  rw [average_add,average_add,average_const,average_mul,average_const] at h
  linarith only [h,hZ₄]

/-- Equation (F) at the induction scale. Only the explicit k⁻³ remainder
depends on B and K. The estimate holds for all real k ≥ 1. -/
theorem graft_fourth_moment_F {g : Interpolation X} {K B k : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hk : 1 ≤ k) (o : X) (T : Tree X) (U : X → Tree X)
    (hp : dist (T.value g) o ≤ 1) :
    let b := B/Real.sqrt k
    let δ := 4/Real.sqrt k
    let e := b*Depth.potential 1 o (T.value g)
    let q := (T.graft U).value g
    let slack := e-dist (T.value g) q
    T.LeavesIn {z | dist z (T.value g) ≤ δ ∧ dist z o ≤ 1 ∧
      dist z ((U z).value g) ≤ b*Depth.potential 1 o z ∧
      (U z).LeavesIn (closedBall ((U z).value g) δ)} →
    (T.graft U).average (fun y => dist y q^4) ≤ 108*δ^4+864*e^3*slack+
      (1728*B^2*(64*B^2+(10*K/3)*(4+2*B)^4)+12*((4*K/3)*(4+2*B)^4)^2)/k^3 := by
  dsimp only
  intro hT
  let b := B/Real.sqrt k
  let δ : ℝ := 4/Real.sqrt k
  let e := b*Depth.potential 1 o (T.value g)
  let q := (T.graft U).value g
  let slack := e-dist (T.value g) q
  let R := δ+2*b
  let C₁ := 1728*B^2*(64*B^2+(10*K/3)*(4+2*B)^4)
  let C₂ := 12*((4*K/3)*(4+2*B)^4)^2
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hroot : 0 < Real.sqrt k := Real.sqrt_pos.2 hk₀
  have hb : 0 ≤ b := div_nonneg hB hroot.le
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have h := graft_fourth_moment_bound hc hs hK hb hδ o T U hp hT
  dsimp only at h
  change (T.graft U).average (fun y => dist y q^4) ≤ _ at h
  have he₀ : 0 ≤ e := mul_nonneg hb (zero_le_one.trans (potential_bounds hp).1)
  have he₂ : e ≤ 2*b := by
    simpa only [mul_comm b 2] using mul_le_mul_of_nonneg_left (potential_bounds hp).2 hb
  have hrem : 432*e^2*(4*b^2*δ^2+(10*K/3)*R^4) ≤ 1728*b^2*(4*b^2*δ^2+(10*K/3)*R^4) := by
    have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he₀ he₂ 2)
      (show 0 ≤ 4*b^2*δ^2+(10*K/3)*R^4 by positivity)
    linarith only [h']
  have hb₂ : b^2 = B^2/k := by simp only [b,div_pow,Real.sq_sqrt hk₀.le]
  have hδ₂ : δ^2 = 16/k := by
    norm_num only [δ,div_pow,Real.sq_sqrt hk₀.le]
  have hR₄ : R^4 = (4+2*B)^4/k^2 := by
    rw [show R = (4+2*B)/Real.sqrt k by dsimp [R,δ,b]; ring,div_pow,
      show Real.sqrt k^4 = (Real.sqrt k^2)^2 by ring,Real.sq_sqrt hk₀.le]
  have h₁ : 1728*b^2*(4*b^2*δ^2+(10*K/3)*R^4) = C₁/k^3 := by
    rw [hb₂,hδ₂,hR₄]
    dsimp only [C₁]
    ring
  have h₂ : 12*((4*K/3)*R^4)^2 = C₂/k^4 := by
    rw [hR₄]
    dsimp only [C₂]
    ring
  have h₂' : C₂/k^4 ≤ C₂/k^3 := by
    apply div_le_div_of_nonneg_left (by dsimp [C₂]; positivity) (by positivity)
    have h' := mul_le_mul_of_nonneg_right hk (show 0 ≤ k^3 by positivity)
    simpa only [one_mul,pow_succ,mul_comm k] using h'
  rw [h₁] at hrem
  change (T.graft U).average (fun y => dist y q^4) ≤
    108*δ^4+864*e^3*slack+432*e^2*(4*b^2*δ^2+(10*K/3)*R^4)+12*((4*K/3)*R^4)^2 at h
  rw [h₂] at h
  change _ ≤ 108*δ^4+864*e^3*slack+(C₁+C₂)/k^3
  rw [add_div]
  linarith only [h,hrem,h₂']

end Tree

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.Tree.graft_fourth_moment_bound
#print axioms KKM.InterpolationTreeClipping.Tree.graft_fourth_moment_F
