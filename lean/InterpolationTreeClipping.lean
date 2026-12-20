import HullStageDescent
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-! Exact clipping of finite geodesic interpolation trees within a ball. -/

open Set Metric
open scoped unitInterval RealInnerProductSpace

namespace KKM.InterpolationTreeClipping

noncomputable section

private abbrev J := Icc (0 : ℝ) 1

/-- The segment laws used in clipping. The distance inequality is convexity
of distance to a fixed point along a segment. -/
structure Interpolation (X : Type*) [MetricSpace X] where
  point : X → X → ℝ → X
  left : ∀ x y, point x y 0 = x
  right : ∀ x y, point x y 1 = y
  continuousOn : ∀ x y, ContinuousOn (point x y) J
  subsegment : ∀ x y {a b u : ℝ}, a ∈ J → b ∈ J → a ≤ b → u ∈ J →
    point (point x y a) (point x y b) u = point x y ((1-u)*a+u*b)
  dist_le : ∀ x y p {t : ℝ}, t ∈ J →
    dist (point x y t) p ≤ (1-t)*dist x p+t*dist y p

variable {X : Type*} [MetricSpace X]

def Interpolation.interp (g : Interpolation X) (x y : X) (t : I) : X := g.point x y t

theorem Interpolation.same (g : Interpolation X) (x : X) {t : ℝ} (ht : t ∈ J) :
    g.point x x t = x := by
  apply dist_le_zero.mp
  simpa using g.dist_le x x x ht

theorem Interpolation.mem_closedBall (g : Interpolation X) {p x y : X} {r : ℝ}
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) (t : I) :
    g.interp x y t ∈ closedBall p r := by
  change dist (g.point x y t) p ≤ r
  refine (g.dist_le x y p t.property).trans ?_
  have h := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left hy t.property.1)
  linarith only [h]

/-- Constant-speed segments satisfying the CAT(0) squared-distance
inequality supply all the laws needed for clipping. -/
def Interpolation.ofCatZero (point : X → X → ℝ → X)
    (left : ∀ x y, point x y 0 = x) (right : ∀ x y, point x y 1 = y)
    (speed : ∀ x y {a b : ℝ}, a ∈ J → b ∈ J →
      dist (point x y a) (point x y b) = |a-b| * dist x y)
    (comparison : ∀ x y p {t : ℝ}, t ∈ J →
      dist (point x y t) p^2 ≤ (1-t)*dist x p^2+t*dist y p^2-(1-t)*t*dist x y^2) :
    Interpolation X where
  point := point
  left := left
  right := right
  continuousOn x y := by
    apply LipschitzOnWith.continuousOn (K := (dist x y).toNNReal)
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [speed x y ha hb,Real.dist_eq,Real.coe_toNNReal _ dist_nonneg,mul_comm]
  subsegment x y a b u ha hb hab hu := by
    let c := (1-u)*a+u*b
    have hc : c ∈ Icc a b := by
      have ha' : 0 ≤ u*(b-a) := mul_nonneg hu.1 (sub_nonneg.mpr hab)
      have hb' : 0 ≤ (1-u)*(b-a) := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hab)
      constructor <;> dsimp [c] <;> linarith only [ha',hb']
    have hc' : c ∈ J := ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩
    have hAc : dist (point x y a) (point x y c) = u*dist (point x y a) (point x y b) := by
      rw [speed x y ha hc',speed x y ha hb,abs_of_nonpos (sub_nonpos.mpr hc.1),
        abs_of_nonpos (sub_nonpos.mpr hab)]
      dsimp [c]
      ring
    have hBc : dist (point x y b) (point x y c) = (1-u)*dist (point x y a) (point x y b) := by
      rw [speed x y hb hc',speed x y ha hb,abs_of_nonneg (sub_nonneg.mpr hc.2),
        abs_of_nonpos (sub_nonpos.mpr hab)]
      dsimp [c]
      ring
    have h := comparison (point x y a) (point x y b) (point x y c) hu
    rw [hAc,hBc] at h
    apply dist_le_zero.mp
    change dist (point (point x y a) (point x y b) u) (point x y c) ≤ 0
    nlinarith only [h]
  dist_le x y p t ht := by
    have hx : 0 ≤ dist x p := dist_nonneg
    have hy : 0 ≤ dist y p := dist_nonneg
    have hxy : |dist x p-dist y p| ≤ dist x y := by
      rw [abs_le]
      constructor
      · have h := dist_triangle y x p
        rw [dist_comm y x] at h
        linarith only [h]
      · linarith only [dist_triangle x y p]
    have hab : (dist x p-dist y p)^2 ≤ dist x y^2 := sq_le_sq.mpr (by
      simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)] using hxy)
    have h := mul_le_mul_of_nonneg_left hab (mul_nonneg (sub_nonneg.mpr ht.2) ht.1)
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy))
    nlinarith only [comparison x y p ht,h]

private theorem affine_parameter {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    (t-a)/(b-a) ∈ J ∧ (1-(t-a)/(b-a))*a+((t-a)/(b-a))*b = t := by
  have hd := sub_pos.mpr hab
  refine ⟨⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right ht.2 _)⟩,?_⟩
  field_simp [hd.ne']; ring

/-- An original child inside the ball is kept. An outside child is
replaced by a sphere point on its side of the same split. -/
def CutSide (p : X) (r : ℝ) (original cut : X) : Prop :=
  (original ∈ closedBall p r ∧ cut = original) ∨
    (r < dist original p ∧ cut ∈ sphere p r)

private theorem mem_ball_of_cutSide {p original cut : X} {r : ℝ} (h : CutSide p r original cut) :
    cut ∈ closedBall p r := by
  rcases h with ⟨hin,rfl⟩ | ⟨_,hs⟩
  · exact hin
  · exact sphere_subset_closedBall hs

/-- Clip both sides of a strictly interior split and keep its exact value.
The new parameter is defined only after proving `a < t < b`. -/
theorem clip_split (g : Interpolation X) (p x y : X) (r : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hp : dist (g.point x y t) p < r) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      CutSide p r x (g.point x y a) ∧ CutSide p r y (g.point x y b) ∧
      (x ∈ closedBall p r → a = 0) ∧ (y ∈ closedBall p r → b = 1) ∧
      (t-a)/(b-a) ∈ J ∧
      g.point (g.point x y a) (g.point x y b) ((t-a)/(b-a)) = g.point x y t := by
  let f := fun u => dist (g.point x y u) p
  have hc : Continuous (fun z : X => dist z p) := continuous_id.dist continuous_const
  have hf : ContinuousOn f J := hc.comp_continuousOn (g.continuousOn x y)
  have h0 : f 0 = dist x p := by simp [f,g.left]
  have h1 : f 1 = dist y p := by simp [f,g.right]
  have hleft : ∃ a, 0 ≤ a ∧ a < t ∧ CutSide p r x (g.point x y a) ∧
      (x ∈ closedBall p r → a = 0) := by
    by_cases hin : x ∈ closedBall p r
    · exact ⟨0,le_rfl,ht.1,Or.inl ⟨hin,g.left x y⟩,fun _ => rfl⟩
    · have hout : r < dist x p := lt_of_not_ge hin
      have h := intermediate_value_Icc' ht.1.le
        (hf.mono (Icc_subset_Icc_right ht.2.le)) (show r ∈ Icc (f t) (f 0) from ⟨hp.le,h0 ▸ hout.le⟩)
      obtain ⟨a,ha,he⟩ := h
      have hat : a < t := ha.2.lt_of_ne (fun hh => hp.ne (hh ▸ he))
      exact ⟨a,ha.1,hat,Or.inr ⟨hout,he⟩,fun h => (hin h).elim⟩
  have hright : ∃ b, t < b ∧ b ≤ 1 ∧ CutSide p r y (g.point x y b) ∧
      (y ∈ closedBall p r → b = 1) := by
    by_cases hin : y ∈ closedBall p r
    · exact ⟨1,ht.2,le_rfl,Or.inl ⟨hin,g.right x y⟩,fun _ => rfl⟩
    · have hout : r < dist y p := lt_of_not_ge hin
      have h := intermediate_value_Icc ht.2.le
        (hf.mono (Icc_subset_Icc_left ht.1.le)) (show r ∈ Icc (f t) (f 1) from ⟨hp.le,h1 ▸ hout.le⟩)
      obtain ⟨b,hb,he⟩ := h
      have htb : t < b := hb.1.lt_of_ne (fun hh => hp.ne (hh.symm ▸ he))
      exact ⟨b,htb,hb.2,Or.inr ⟨hout,he⟩,fun h => (hin h).elim⟩
  obtain ⟨a,ha,hat,hx,hzero⟩ := hleft
  obtain ⟨b,htb,hb,hy,hone⟩ := hright
  have hab := hat.trans htb
  obtain ⟨hu,he⟩ := affine_parameter hab ⟨hat.le,htb.le⟩
  refine ⟨a,b,ha,hat,htb,hb,hx,hy,hzero,hone,hu,?_⟩
  rw [g.subsegment x y ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab.le,hb⟩ hab.le hu,he]

/-- The two clipped parameters describe exactly the part of the original
segment in the closed ball. This identifies the first sphere crossings. -/
theorem cut_interval (g : Interpolation X) (p x y : X) (r : ℝ) {a b t : ℝ}
    (ha : 0 ≤ a) (hat : a < t) (htb : t < b) (hb : b ≤ 1)
    (hleft : CutSide p r x (g.point x y a)) (hright : CutSide p r y (g.point x y b))
    (hzero : x ∈ closedBall p r → a = 0) (hone : y ∈ closedBall p r → b = 1)
    (hp : dist (g.point x y t) p < r) :
    {u ∈ J | g.point x y u ∈ closedBall p r} = Icc a b := by
  have hab := hat.trans htb
  have ha' : a ∈ J := ⟨ha,hab.le.trans hb⟩
  have hb' : b ∈ J := ⟨ha.trans hab.le,hb⟩
  have ht : t ∈ J := ⟨ha.trans hat.le,htb.le.trans hb⟩
  have hdist (A B u : ℝ) (hA : A ∈ J) (hB : B ∈ J) (hAB : A < B) (hu : u ∈ Icc A B) :
      dist (g.point x y u) p ≤
        (1-(u-A)/(B-A))*dist (g.point x y A) p+((u-A)/(B-A))*dist (g.point x y B) p := by
    obtain ⟨hv,he⟩ := affine_parameter hAB hu
    have hm := g.dist_le (g.point x y A) (g.point x y B) p hv
    rwa [g.subsegment x y hA hB hAB.le hv,he] at hm
  ext u
  constructor
  · rintro ⟨hu,hmem⟩
    have hum : dist (g.point x y u) p ≤ r := hmem
    constructor
    · by_contra! h
      have hd := hdist u t a hu ht (h.trans hat) ⟨h.le,hat.le⟩
      have hh : 0 < (a-u)/(t-u) := div_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hat))
      have hh' : 0 ≤ 1-(a-u)/(t-u) := sub_nonneg.mpr
        ((div_le_one (sub_pos.mpr (h.trans hat))).mpr (sub_le_sub_right hat.le _))
      have hlt : dist (g.point x y a) p < r := hd.trans_lt (by
        have h₁ := mul_le_mul_of_nonneg_left hum hh'
        have h₂ := mul_lt_mul_of_pos_left hp hh
        linarith only [h₁,h₂])
      rcases hleft with ⟨hin,_⟩ | ⟨_,he⟩
      · exact (not_lt_of_ge hu.1) (hzero hin ▸ h)
      · exact hlt.ne he
    · by_contra! h
      have hd := hdist t u b ht hu (htb.trans h) ⟨htb.le,h.le⟩
      have hh : (b-t)/(u-t) < 1 :=
        (div_lt_one (sub_pos.mpr (htb.trans h))).mpr (sub_lt_sub_right h _)
      have hh' : 0 ≤ (b-t)/(u-t) := div_nonneg (sub_nonneg.mpr htb.le) (sub_nonneg.mpr (htb.trans h).le)
      have hlt : dist (g.point x y b) p < r := hd.trans_lt (by
        have h₁ := mul_lt_mul_of_pos_left hp (sub_pos.mpr hh)
        have h₂ := mul_le_mul_of_nonneg_left hum hh'
        linarith only [h₁,h₂])
      rcases hright with ⟨hin,_⟩ | ⟨_,he⟩
      · exact (not_lt_of_ge hu.2) (hone hin ▸ h)
      · exact hlt.ne he
  · intro hu
    have h := hdist a b u ha' hb' hab hu
    have hl : dist (g.point x y a) p ≤ r := mem_ball_of_cutSide hleft
    have hr : dist (g.point x y b) p ≤ r := mem_ball_of_cutSide hright
    obtain ⟨hv,_⟩ := affine_parameter hab hu
    have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hv.2)
    have h₂ := mul_le_mul_of_nonneg_left hr hv.1
    exact ⟨⟨ha.trans hu.1,hu.2.trans hb⟩,h.trans (by linarith only [h₁,h₂])⟩

/-- A finite representation has points at leaves and interpolation fractions
at binary splits. -/
inductive Tree (X : Type*) where
  | leaf (x : X)
  | join (t : I) (left right : Tree X)

namespace Tree

def value (g : Interpolation X) : Tree X → X
  | leaf x => x
  | join t l r => g.interp (l.value g) (r.value g) t

def LeavesIn (S : Set X) : Tree X → Prop
  | leaf x => x ∈ S
  | join _ l r => l.LeavesIn S ∧ r.LeavesIn S

def NodesIn (g : Interpolation X) (S : Set X) : Tree X → Prop
  | leaf x => x ∈ S
  | join t l r => (join t l r).value g ∈ S ∧ l.NodesIn g S ∧ r.NodesIn g S

theorem value_mem_of_nodesIn {g : Interpolation X} {S : Set X} {T : Tree X}
    (h : T.NodesIn g S) : T.value g ∈ S := by
  cases T with
  | leaf x => exact h
  | join t l r => exact h.1

theorem value_mem_hull (g : Interpolation X) {S : Set X} {T : Tree X} (h : T.LeavesIn S) :
    T.value g ∈ HullStageDescent.hull g.interp S := by
  induction T with
  | leaf x => exact mem_iUnion.mpr ⟨0,h⟩
  | join t l r ihl ihr =>
    exact HullStageDescent.hull_segmentClosed g.interp S _ (ihl h.1) _ (ihr h.2) t

/-- The finite-stage hull is exactly the set of values of finite trees. -/
theorem mem_hull_iff (g : Interpolation X) (S : Set X) (p : X) :
    p ∈ HullStageDescent.hull g.interp S ↔ ∃ T : Tree X, T.LeavesIn S ∧ T.value g = p := by
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    clear hp
    induction n generalizing p with
    | zero => exact ⟨leaf p,hn,rfl⟩
    | succ n ih =>
      rcases hn with hn | ⟨x,hx,y,hy,t,rfl⟩
      · exact ih _ hn
      · obtain ⟨L,hL,hLv⟩ := ih _ hx
        obtain ⟨R,hR,hRv⟩ := ih _ hy
        exact ⟨join t L R,⟨hL,hR⟩,by simp only [value,hLv,hRv]⟩
  · rintro ⟨T,hT,rfl⟩
    exact value_mem_hull g hT

/-- The clipped tree keeps its root, every node lies in the closed ball,
and each leaf is an original generator or an ordinary-hull point on the sphere. -/
theorem exists_clipped (g : Interpolation X) {S : Set X} (p : X) (r : ℝ)
    {T : Tree X} (hT : T.LeavesIn S) (hp : T.value g ∈ closedBall p r) :
    ∃ U : Tree X, U.value g = T.value g ∧ U.NodesIn g (closedBall p r) ∧
      U.LeavesIn (S ∪ sphere p r) ∧ U.LeavesIn (HullStageDescent.hull g.interp S) := by
  classical
  induction T with
  | leaf x =>
    exact ⟨leaf x,rfl,hp,Or.inl hT,value_mem_hull g hT⟩
  | join t l R ihl ihr =>
    let v := (join t l R).value g
    have hv : v ∈ HullStageDescent.hull g.interp S := value_mem_hull g hT
    by_cases hstop : v ∈ S ∪ sphere p r
    · exact ⟨leaf v,rfl,hp,hstop,hv⟩
    have hv' : dist v p < r := lt_of_le_of_ne hp (fun he => hstop (Or.inr he))
    have hl : l.LeavesIn S := hT.1
    have hr : R.LeavesIn S := hT.2
    by_cases ht₀ : (t:ℝ) = 0
    · have hx : v = l.value g := by simp [v,value,Interpolation.interp,ht₀,g.left]
      rw [← hx] at ihl
      exact ihl hl hp
    by_cases ht₁ : (t:ℝ) = 1
    · have hy : v = R.value g := by simp [v,value,Interpolation.interp,ht₁,g.right]
      rw [← hy] at ihr
      exact ihr hr hp
    by_cases hsame : l.value g = R.value g
    · have hx : v = l.value g := by
        change g.point (l.value g) (R.value g) t = _
        rw [← hsame,g.same _ t.property]
      rw [← hx] at ihl
      exact ihl hl hp
    have ht : (t:ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht₀),lt_of_le_of_ne t.property.2 ht₁⟩
    let x := l.value g
    let y := R.value g
    obtain ⟨a,b,ha,hat,htb,hb,hx,hy,_,_,hu,he⟩ := clip_split g p x y r ht hv'
    have hab := hat.trans htb
    let a' : I := ⟨a,ha,hab.le.trans hb⟩
    let b' : I := ⟨b,ha.trans hab.le,hb⟩
    let u : I := ⟨_,hu⟩
    have hnew (c : I) :
        g.interp x y c ∈ HullStageDescent.hull g.interp S :=
      HullStageDescent.hull_segmentClosed g.interp S _ (value_mem_hull g hl)
        _ (value_mem_hull g hr) c
    have child {L : Tree X} (c : I)
        (hcut : CutSide p r (L.value g) (g.interp x y c))
        (ih : L.value g ∈ closedBall p r →
          ∃ U : Tree X, U.value g = L.value g ∧ U.NodesIn g (closedBall p r) ∧
            U.LeavesIn (S ∪ sphere p r) ∧ U.LeavesIn (HullStageDescent.hull g.interp S)) :
        ∃ U : Tree X, U.value g = g.interp x y c ∧ U.NodesIn g (closedBall p r) ∧
          U.LeavesIn (S ∪ sphere p r) ∧ U.LeavesIn (HullStageDescent.hull g.interp S) := by
      have hm := mem_ball_of_cutSide hcut
      rcases hcut with ⟨hin,heq⟩ | ⟨_,hs⟩
      · rw [heq]
        exact ih hin
      · exact ⟨leaf _,rfl,hm,Or.inr hs,hnew c⟩
    obtain ⟨L,hL,hLn,hLl,hLh⟩ := child a' hx (ihl hl)
    obtain ⟨B,hB,hBn,hBl,hBh⟩ := child b' hy (ihr hr)
    have hvnew : (join u L B).value g = v := by
      change g.interp (L.value g) (B.value g) u = v
      rw [hL,hB]
      exact he
    exact ⟨join u L B,hvnew,⟨hvnew.symm ▸ hp,hLn,hBn⟩,⟨hLl,hBl⟩,⟨hLh,hBh⟩⟩

theorem exists_clipped_of_mem_hull (g : Interpolation X) {S : Set X} {p : X}
    (hp : p ∈ HullStageDescent.hull g.interp S) {r : ℝ} (hr : 0 ≤ r) :
    ∃ U : Tree X, U.value g = p ∧ U.NodesIn g (closedBall p r) ∧
      U.LeavesIn (S ∪ sphere p r) ∧ U.LeavesIn (HullStageDescent.hull g.interp S) := by
  obtain ⟨T,hT,he⟩ := (mem_hull_iff g S p).mp hp
  have hm : T.value g ∈ closedBall p r := by simpa [he] using hr
  obtain ⟨U,hU,hN,hL,hH⟩ := exists_clipped g p r hT hm
  exact ⟨U,hU.trans he,hN,hL,hH⟩

/-- Leaf expectation with the product of its branch weights. Repeated leaf
values contribute separately with their own weights. -/
def average (f : X → ℝ) : Tree X → ℝ
  | leaf x => f x
  | join t l r => (1-(t:ℝ))*l.average f+(t:ℝ)*r.average f

omit [MetricSpace X] in
private theorem average_const_sub (T : Tree X) (C : ℝ) (f : X → ℝ) :
    T.average (fun x => C-f x) = C-T.average f := by
  induction T with
  | leaf x => rfl
  | join t l r ihl ihr => simp only [average,ihl,ihr]; ring

omit [MetricSpace X] in
theorem average_mono_on_leaves {T : Tree X} {S : Set X}
    (hT : T.LeavesIn S) {f g : X → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    T.average f ≤ T.average g := by
  induction T with
  | leaf x => exact h x hT
  | join t l r ihl ihr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ihl hT.1) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (ihr hT.2) t.property.1)

/-- If the generator mass is λ, the clipped leaf second moment is at least
the nongenerator mass times the squared radius. -/
theorem sphere_leaf_second_moment {T : Tree X} {S : Set X} {p : X} {r : ℝ}
    (h : T.LeavesIn (S ∪ sphere p r)) :
    let mass := T.average (S.indicator (fun _ => (1:ℝ)))
    (1-mass)*r^2 ≤ T.average (fun x => dist x p^2) := by
  classical
  let f := S.indicator (fun _ => (1:ℝ))
  have hle : T.average (fun x => (1-f x)*r^2) ≤ T.average (fun x => dist x p^2) := by
    apply average_mono_on_leaves h
    intro x hx
    by_cases hs : x ∈ S
    · simpa [f,hs] using sq_nonneg (dist x p)
    · have hx' : dist x p = r := hx.resolve_left hs
      simp [f,hs,hx']
  have hscale (U : Tree X) :
      U.average (fun x => (1-f x)*r^2) = U.average (fun x => 1-f x)*r^2 := by
    induction U with
    | leaf x => rfl
    | join t l R ihl ihr => simp only [average,ihl,ihr]; ring
  rw [hscale,average_const_sub] at hle
  exact hle

/-- Exact quadratic interpolation is the flat form of the squared-distance
comparison. The corrected square has the same split defect at every center. -/
def FlatSquare (g : Interpolation X) : Prop :=
  ∀ x y p (t : I), dist (g.interp x y t) p ^ 2 =
    (1-(t:ℝ))*dist x p^2+(t:ℝ)*dist y p^2-(1-(t:ℝ))*(t:ℝ)*dist x y^2

private theorem average_squared_dist_difference (g : Interpolation X) (hg : FlatSquare g)
    (T : Tree X) (o p : X) :
    T.average (fun x => dist x o^2) - T.average (fun x => dist x p^2) =
      dist (T.value g) o^2 - dist (T.value g) p^2 := by
  induction T with
  | leaf x => rfl
  | join t l r ihl ihr =>
    simp only [average,value,hg (l.value g) (r.value g)]
    linear_combination (1-(t:ℝ))*ihl + (t:ℝ)*ihr

/-- Flat potential identity for any tree, in particular the clipped
tree evaluated at its unchanged root. -/
theorem flat_potential (g : Interpolation X) (hg : FlatSquare g) (T : Tree X)
    (o : X) (C : ℝ) :
    T.average (fun x => C-dist x o^2) =
      (C-dist (T.value g) o^2)-T.average (fun x => dist x (T.value g)^2) := by
  rw [average_const_sub]
  have h := average_squared_dist_difference g hg T o (T.value g)
  rw [dist_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at h
  linarith only [h]

/-- Full clipping result with the flat potential written at the original root. -/
theorem exists_clipped_flat (g : Interpolation X) (hg : FlatSquare g)
    {S : Set X} {T : Tree X} (hT : T.LeavesIn S) {r : ℝ} (hr : 0 ≤ r) (o : X) (C : ℝ) :
    ∃ U : Tree X, U.value g = T.value g ∧ U.NodesIn g (closedBall (T.value g) r) ∧
      U.LeavesIn (S ∪ sphere (T.value g) r) ∧ U.LeavesIn (HullStageDescent.hull g.interp S) ∧
      U.average (fun x => C-dist x o^2) =
        (C-dist (T.value g) o^2)-U.average (fun x => dist x (T.value g)^2) := by
  have hm : T.value g ∈ closedBall (T.value g) r := by simpa only [mem_closedBall,dist_self]
  obtain ⟨U,hU,hN,hL,hH⟩ := exists_clipped g (T.value g) r hT hm
  exact ⟨U,hU,hN,hL,hH,by simpa only [hU] using flat_potential g hg U o C⟩

end Tree

section Euclidean

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def mix (x y : E) (t : ℝ) : E := (1-t) • x+t • y

/-- The segment laws hold for the usual interpolation in any real inner
product space. -/
def euclidean : Interpolation E where
  point := mix E
  left := by intro x y; simp [mix]
  right := by intro x y; simp [mix]
  continuousOn := by
    intro x y
    exact ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).continuousOn
  subsegment := by
    intro x y a b u ha hb hab hu
    unfold mix
    module
  dist_le := by
    intro x y p t ht
    have he : mix E x y t-p = (1-t) • (x-p)+t • (y-p) := by unfold mix; module
    simp only [dist_eq_norm,he]
    calc
      _ ≤ ‖(1-t) • (x-p)‖+‖t • (y-p)‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
                     abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]

theorem euclidean_flat : Tree.FlatSquare (euclidean E) := by
  intro x y p t
  let u : ℝ := t
  have he : mix E x y u-p = (1-u) • (x-p)+u • (y-p) := by unfold mix; module
  have hab : x-y = (x-p)-(y-p) := by abel
  change dist (mix E x y u) p ^ 2 =
    (1-u)*dist x p^2+u*dist y p^2-(1-u)*u*dist x y^2
  have hu : 0 ≤ u := t.property.1
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr t.property.2
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,he,hab,norm_add_sq_real,
    norm_sub_sq_real (x-p) (y-p),norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hu',abs_of_nonneg hu,real_inner_smul_left,real_inner_smul_right]
  ring

end Euclidean

section Regressions

private def half : I := ⟨1/2,by norm_num,by norm_num⟩
private def twoFifths : I := ⟨2/5,by norm_num,by norm_num⟩

/-- Both children are clipped. The retained parameters are (1/5) and
(3/5), and the new fraction is exactly (1/2). -/
theorem real_two_sided_clip :
    {u ∈ J | (euclidean ℝ).point (-2) 3 u ∈ closedBall 0 1} = Icc (1/5) (3/5) ∧
    ((2/5:ℝ)-1/5)/(3/5-1/5)=1/2 ∧
    (euclidean ℝ).point ((euclidean ℝ).point (-2) 3 (1/5))
      ((euclidean ℝ).point (-2) 3 (3/5)) (1/2) = 0 := by
  refine ⟨?_,by norm_num,by norm_num [euclidean,mix,smul_eq_mul]⟩
  apply cut_interval (euclidean ℝ) 0 (-2) 3 1 (t := 2/5)
  all_goals norm_num [CutSide,euclidean,mix,smul_eq_mul,Real.dist_eq,abs_of_nonneg,abs_of_nonpos]

/-- The right child lies in the ball and is retained. -/
theorem real_one_sided_clip :
    {u ∈ J | (euclidean ℝ).point (-2) (1/2) u ∈ closedBall 0 1} = Icc (2/5) 1 ∧
    ((4/5:ℝ)-2/5)/(1-2/5)=2/3 := by
  refine ⟨?_,by norm_num⟩
  apply cut_interval (euclidean ℝ) 0 (-2) (1/2) 1 (t := 4/5)
  all_goals norm_num [CutSide,euclidean,mix,smul_eq_mul,Real.dist_eq,abs_of_nonneg,abs_of_nonpos]

/-- A two-sided clip of an unbalanced tree with redundant splits at both
fractions zero and one. The clipped variance is 1 and the potential drops
from 14 at the root to leaf average 13. -/
theorem real_comb_flat :
    let g := euclidean ℝ
    let T := Tree.join twoFifths
      (.join 0 (.join half (.leaf (-6)) (.leaf 2)) (.leaf 8))
      (.join 1 (.leaf 7) (.leaf 3))
    let U := Tree.join half (.leaf (-1)) (.leaf 1)
    T.value g = 0 ∧ U.value g = T.value g ∧
      U.LeavesIn (sphere (T.value g) 1) ∧
      U.average (fun x => dist x (T.value g)^2) = 1 ∧
      U.average (fun x => (18:ℝ)-dist x 2^2) = (18:ℝ)-dist (T.value g) 2^2-1 := by
  norm_num [Tree.value,Tree.LeavesIn,Tree.average,Interpolation.interp,euclidean,mix,smul_eq_mul,
    half,twoFifths,Real.dist_eq,abs_of_nonneg,abs_of_nonpos]

/-- At radius zero a constant split is already
on the sphere, so its output can be a single leaf. -/
theorem real_zero_radius_constant :
    let g := euclidean ℝ
    let T : Tree ℝ := .join half (.leaf 0) (.leaf 0)
    (Tree.leaf (0:ℝ)).value g = T.value g ∧
      (Tree.leaf (0:ℝ)).NodesIn g (closedBall (T.value g) 0) ∧
      (Tree.leaf (0:ℝ)).LeavesIn (sphere (T.value g) 0) := by
  norm_num [Tree.value,Tree.NodesIn,Tree.LeavesIn,Interpolation.interp,euclidean,mix,smul_eq_mul,half]

/-- The entire retained parameter interval can collapse to a singleton.
The root is on the sphere in this case, so the reweighting formula is not used. -/
theorem real_zero_radius_singleton :
    {u ∈ J | (euclidean ℝ).point (-1) 1 u ∈ closedBall 0 0} = {1/2} := by
  ext u
  simp only [mem_setOf_eq,mem_closedBall,dist_le_zero,mem_singleton_iff]
  constructor
  · rintro ⟨_,hu⟩
    change (1-u)*(-1)+u*1 = 0 at hu
    linarith only [hu]
  · rintro rfl
    norm_num [euclidean,mix,smul_eq_mul]

end Regressions

end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.clip_split
#print axioms KKM.InterpolationTreeClipping.Tree.exists_clipped
#print axioms KKM.InterpolationTreeClipping.Tree.exists_clipped_flat
#print axioms KKM.InterpolationTreeClipping.euclidean_flat

#print axioms KKM.InterpolationTreeClipping.Interpolation.ofCatZero
#print axioms KKM.InterpolationTreeClipping.cut_interval
#print axioms KKM.InterpolationTreeClipping.Tree.sphere_leaf_second_moment

#print axioms KKM.InterpolationTreeClipping.Tree.exists_clipped_of_mem_hull
