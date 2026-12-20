import InterpolationEnergyFan
import ClippedChordHeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform height bounds for finite interpolation trees. -/

open Set
open scoped unitInterval

namespace KKM.InterpolationTreeClipping

open HullStageDescent

noncomputable section

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- The permitted excess at a split is proportional to the chord length
and to both interpolation weights. -/
def LinearChordDefect (g : Interpolation X) (U : Set X) (f : X → ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ t : I, f (g.interp x y t) ≤
    (1-(t : ℝ))*f x+(t : ℝ)*f y+B*((t : ℝ)*(1-(t : ℝ))*dist x y)

namespace Tree

/-- The sum of the node masses times the product of the two split fractions. -/
def splitVariance {X : Type*} : Tree X → ℝ
  | .leaf _ => 0
  | .join t l r => (1-(t:ℝ))*(t:ℝ)+(1-(t:ℝ))*l.splitVariance+(t:ℝ)*r.splitVariance

theorem splitVariance_le_depth {X : Type*} (T : Tree X) :
    T.splitVariance ≤ (T.interpolationDepth : ℝ)/4 := by
  induction T with
  | leaf x => simp [splitVariance,interpolationDepth]
  | join t l r il ir =>
    let u : ℝ := t
    have hu : 0 ≤ u := t.2.1
    have hv : 0 ≤ 1-u := sub_nonneg.mpr t.2.2
    let n := max l.interpolationDepth r.interpolationDepth
    have hl : (l.interpolationDepth : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left _ _
    have hr : (r.interpolationDepth : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
    have H₁ := mul_le_mul_of_nonneg_left (il.trans (by linarith only [hl] : _ ≤ (n : ℝ)/4)) hv
    have H₂ := mul_le_mul_of_nonneg_left (ir.trans (by linarith only [hr] : _ ≤ (n : ℝ)/4)) hu
    have H₃ : (1-u)*u ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
    simp only [splitVariance,interpolationDepth,Nat.cast_add,Nat.cast_one]
    change (1-u)*u+(1-u)*l.splitVariance+u*r.splitVariance ≤ ((n : ℝ)+1)/4
    linarith only [H₁,H₂,H₃]

/-- A single Young inequality per split bounds the height by the
telescoping cost and the sum of the weighted split variances. -/
theorem scaled_height_le_splitVariance {U : Set X} {f : X → ℝ} {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hf : LinearChordDefect g U f B) (T : Tree X)
    (hT : T.NodesIn g U) :
    2*L*(f (T.value g)-T.average f) ≤ B*(T.cost g+L^2*T.splitVariance) := by
  induction T with
  | leaf x => simp [value,average,cost,splitVariance]
  | join t l r il ir =>
    let u : ℝ := t
    let d := dist (l.value g) (r.value g)
    have hu : 0 ≤ u := t.2.1
    have hv : 0 ≤ 1-u := sub_nonneg.mpr t.2.2
    have hy : 2*L*d ≤ d^2+L^2 := by nlinarith only [sq_nonneg (d-L)]
    have hyw := mul_le_mul_of_nonneg_left hy (mul_nonneg hv hu)
    have hlocal := mul_le_mul_of_nonneg_left hyw hB
    have hsplit := mul_le_mul_of_nonneg_left (hf (l.value g) (value_mem_of_nodesIn hT.2.1)
      (r.value g) (value_mem_of_nodesIn hT.2.2) t) (show 0 ≤ 2*L by positivity)
    change 2*L*f (g.interp (l.value g) (r.value g) t) ≤
      2*L*((1-u)*f (l.value g)+u*f (r.value g)+B*(u*(1-u)*d)) at hsplit
    have hl := mul_le_mul_of_nonneg_left (il hT.2.1) hv
    have hr := mul_le_mul_of_nonneg_left (ir hT.2.2) hu
    simp only [value,average,cost,splitVariance,splitCost]
    change 2*L*(f (g.interp (l.value g) (r.value g) t)-((1-u)*l.average f+u*r.average f)) ≤
      B*((1-u)*u*d^2+(1-u)*l.cost g+u*r.cost g+
        L^2*((1-u)*u+(1-u)*l.splitVariance+u*r.splitVariance))
    linarith only [hl,hr,hsplit,hlocal]

/-- The depth controls the sum of the weighted split variances. -/
theorem scaled_height_le {U : Set X} {f : X → ℝ} {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : LinearChordDefect g U f B) (T : Tree X) (hT : T.NodesIn g U) :
    2*L*(f (T.value g)-T.average f) ≤ B*(T.cost g+L^2*(T.interpolationDepth : ℝ)/4) := by
  refine (scaled_height_le_splitVariance hB hL hf T hT).trans ?_
  have H := mul_le_mul_of_nonneg_left T.splitVariance_le_depth (sq_nonneg L)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (H.trans_eq (by ring)) _) hB

private theorem value_mem_ball {T : Tree X} {p : X} {R : ℝ}
    (hT : T.LeavesIn (Metric.closedBall p R)) : T.value g ∈ Metric.closedBall p R := by
  induction T with
  | leaf x => exact hT
  | join t l r il ir => exact g.mem_closedBall (il hT.1) (ir hT.2) t

/-- A variance budget bounds the height through the CAT(0) energy estimate. -/
theorem height_le_of_splitVariance {K B D : ℝ} (hc : SquareComparison g K)
    (hB : 0 ≤ B) (hD : 0 ≤ D) {U : Set X} {f : X → ℝ}
    (hf : LinearChordDefect g U f B) {S : Set X} {T : Tree X} {m : ℝ}
    (hU : T.NodesIn g U) (hT : T.LeavesIn S)
    (hm₀ : 0 < m) (hm : T.splitVariance ≤ m/4) {p : X}
    (hrad : ∀ x ∈ S, dist x p ≤ D) (hzero : ∀ x ∈ S, f x ≤ 0) :
    f (T.value g) ≤ B*D*Real.sqrt m/2 := by
  have hmean : T.average f ≤ 0 := by
    rw [← average_const T 0]
    exact average_mono_on_leaves hT hzero
  by_cases hD₀ : D = 0
  · subst D
    have hleaves : T.LeavesIn (Metric.closedBall p 0) := by
      clear hm hmean hU
      induction T with
      | leaf x => exact hrad x hT
      | join t l r il ir => exact ⟨il hT.1,ir hT.2⟩
    have hroot : T.value g = p := dist_le_zero.mp (value_mem_ball (g := g) hleaves)
    have hconst : T.average f = f p := by
      rw [← average_const T (f p)]
      apply le_antisymm <;> apply average_mono_on_leaves hT <;> intro x hx <;>
        rw [dist_le_zero.mp (hrad x hx)]
    simpa only [hroot,mul_zero,zero_mul,zero_div,hconst] using hmean
  have hDin : 0 < D := lt_of_le_of_ne hD (Ne.symm hD₀)
  let r := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.2 hm₀
  have hrsq : r^2 = m := Real.sq_sqrt hm₀.le
  let L := 2*D/r
  have hL : 0 < L := by dsimp [L]; positivity
  have hcost : T.cost g ≤ D^2 := by
    have havg : T.average (fun x => dist x p^2) ≤ D^2 := by
      rw [← average_const T (D^2)]
      exact average_mono_on_leaves hT fun x hx => pow_le_pow_left₀ dist_nonneg (hrad x hx) 2
    linarith only [T.average_dist_sq_lower hc p,havg,sq_nonneg (dist (T.value g) p)]
  have hscaled := scaled_height_le_splitVariance hB hL.le hf T hU
  have hterm := (mul_le_mul_of_nonneg_left hm (sq_nonneg L)).trans_eq
    (show L^2*(m/4) = L^2*m/4 by ring)
  have hid : L^2*(m : ℝ)/4 = D^2 := by
    rw [← hrsq]
    dsimp only [L]
    field_simp [hr.ne']
    ring
  have hfin := hscaled.trans (mul_le_mul_of_nonneg_left (add_le_add hcost hterm) hB)
  rw [hid] at hfin
  have hleft : 2*L*f (T.value g) ≤ 2*L*(f (T.value g)-T.average f) :=
    mul_le_mul_of_nonneg_left (by linarith only [hmean]) (by positivity)
  have heq : (2*L)*(B*D*r/2) = B*(D^2+D^2) := by
    dsimp only [L]
    field_simp [hr.ne']
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 2*L by positivity)
  change 2*L*f (T.value g) ≤ 2*L*(B*D*r/2)
  rw [heq]
  exact hleft.trans hfin


/-- Every tree of depth at most m with zero leaf height has height at
most B D √m / 2. Zero depth and zero radius are included. -/
theorem shallow_height_le {K B D : ℝ} (hc : SquareComparison g K)
    (hB : 0 ≤ B) (hD : 0 ≤ D) {U : Set X} {f : X → ℝ}
    (hf : LinearChordDefect g U f B) {S : Set X} {T : Tree X} {m : ℕ}
    (hU : T.NodesIn g U) (hT : T.LeavesIn S)
    (hm : T.interpolationDepth ≤ m) {p : X}
    (hrad : ∀ x ∈ S, dist x p ≤ D) (hzero : ∀ x ∈ S, f x ≤ 0) :
    f (T.value g) ≤ B*D*Real.sqrt m/2 := by
  by_cases hm₀ : m = 0
  · subst m
    cases T with
    | leaf x => simpa only [value,Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_div] using hzero x hT
    | join t l r => simp [interpolationDepth] at hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm₀
  have hmono : (T.interpolationDepth : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact height_le_of_splitVariance hc hB hD hf hU hT hmpos
    (T.splitVariance_le_depth.trans (div_le_div_of_nonneg_right hmono (by norm_num))) hrad hzero

end Tree

/-- Stage membership supplies a representation of depth at most that stage. -/
theorem exists_tree_of_mem_stage {S : Set X} {m : ℕ} {z : X}
    (hz : z ∈ stage g.interp S m) :
    ∃ T : Tree X, T.LeavesIn S ∧ T.value g = z ∧ T.interpolationDepth ≤ m := by
  induction m generalizing z with
  | zero => exact ⟨.leaf z,hz,rfl,le_rfl⟩
  | succ m ih =>
    rcases hz with hz | ⟨x,hx,y,hy,t,rfl⟩
    · obtain ⟨T,hT,he,hd⟩ := ih hz
      exact ⟨T,hT,he,hd.trans (Nat.le_succ m)⟩
    · obtain ⟨L,hL,hLv,hLd⟩ := ih hx
      obtain ⟨R,hR,hRv,hRd⟩ := ih hy
      exact ⟨.join t L R, ⟨hL,hR⟩, by simp only [Tree.value,hLv,hRv],
        Nat.succ_le_succ (max_le hLd hRd)⟩

/-- The tree bound is uniform over all points of the same finite stage. -/
theorem stage_shallow_height_le {K B D : ℝ} (hc : SquareComparison g K)
    (hB : 0 ≤ B) (hD : 0 ≤ D) {U : Set X} {f : X → ℝ}
    (hf : LinearChordDefect g U f B) {S : Set X} (hSU : S ⊆ U)
    (hclosed : SegmentClosed g.interp U) {m : ℕ} {z p : X} (hz : z ∈ stage g.interp S m)
    (hrad : ∀ x ∈ S, dist x p ≤ D) (hzero : ∀ x ∈ S, f x ≤ 0) :
    f z ≤ B*D*Real.sqrt m/2 := by
  obtain ⟨T,hT,rfl,hm⟩ := exists_tree_of_mem_stage hz
  have hU : T.NodesIn g U := by
    clear hm hz
    induction T with
    | leaf x => exact hSU hT
    | join t l r il ir =>
      have hl := il hT.1
      have hr := ir hT.2
      exact ⟨hclosed _ (Tree.value_mem_of_nodesIn hl) _ (Tree.value_mem_of_nodesIn hr) t,hl,hr⟩
  exact Tree.shallow_height_le hc hB hD hf hU hT hm hrad hzero

/-- Transfer the checked scalar height comparison to each actual chord of
the interpolation, in the region on which the coordinate data hold. -/
theorem oscillatory_linear_chord_defect {a δ : ℝ} (ha : 0 ≤ a)
    {U : Set X} {f : X → ℝ}
    (coords : ∀ x ∈ U, ∀ y ∈ U,
      ClippedChordHeight.MomentumChord ((3/2)*a*δ^2*dist x y))
    (hcoord : ∀ x (hx : x ∈ U) y (hy : y ∈ U) (t : I),
      f (g.interp x y t) = (coords x hx y hy).height t) :
    LinearChordDefect g U f ((15/4)*a*δ^2) := by
  intro x hx y hy t
  have hx' := hcoord x hx y hy 0
  have hy' := hcoord x hx y hy 1
  change f (g.point x y 0) = (coords x hx y hy).height 0 at hx'
  change f (g.point x y 1) = (coords x hx y hy).height 1 at hy'
  rw [g.left] at hx'
  rw [g.right] at hy'
  have h := (coords x hx y hy).defect (by positivity) t.prop
  rw [← hcoord x hx y hy t, ← hx', ← hy'] at h
  exact h.trans_eq (by ring)

/-- For the oscillatory heights, the bound has coefficient (15/8)
times the chosen upper bound (D₀) on the generator radius divided by (R). -/
theorem oscillatory_stage_height_le {K a δ R D₀ : ℝ} (hc : SquareComparison g K)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hD : 0 ≤ D₀)
    {U : Set X} {f : X → ℝ}
    (coords : ∀ x ∈ U, ∀ y ∈ U,
      ClippedChordHeight.MomentumChord ((3/2)*a*δ^2*dist x y))
    (hcoord : ∀ x (hx : x ∈ U) y (hy : y ∈ U) (t : I),
      f (g.interp x y t) = (coords x hx y hy).height t)
    {S : Set X} (hSU : S ⊆ U) (hclosed : SegmentClosed g.interp U)
    {m : ℕ} {z p : X} (hz : z ∈ stage g.interp S m)
    (hrad : ∀ x ∈ S, dist x p ≤ D₀*R) (hzero : ∀ x ∈ S, f x ≤ 0) :
    f z ≤ (15/8)*D₀*a*δ^2*R*Real.sqrt m := by
  have hf := oscillatory_linear_chord_defect (g := g) ha coords hcoord
  have h := stage_shallow_height_le hc (by positivity) (mul_nonneg hD hR)
    hf hSU hclosed hz hrad hzero
  exact h.trans_eq (by ring)

end

end KKM.InterpolationTreeClipping
