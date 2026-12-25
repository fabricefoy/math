import InterpolationTreeClipping
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Pointwise directional control for the output of a leaf replacement.
The metric comparison and first-variation inputs are explicit. -/

open Set Filter Metric
open scoped unitInterval InnerProductSpace Topology

namespace KKM.InterpolationTreeClipping

noncomputable section

private abbrev J := Icc (0 : ℝ) 1

variable {X : Type*} [MetricSpace X]

/-- The cost of one binary interpolation. -/
def splitCost (x y : X) (t : I) : ℝ := (1-(t:ℝ))*(t:ℝ)*dist x y^2

/-- The two inequalities of the local squared-distance comparison. -/
structure SquareComparison (g : Interpolation X) (K : ℝ) : Prop where
  lower : ∀ b x y (t : I),
    splitCost x y t ≤ (1-(t:ℝ))*dist x b^2+(t:ℝ)*dist y b^2-dist (g.interp x y t) b^2
  upper : ∀ b x y (t : I) (R : ℝ), dist x b ≤ R → dist y b ≤ R →
    (1-(t:ℝ))*dist x b^2+(t:ℝ)*dist y b^2-dist (g.interp x y t) b^2 ≤
      (1+K*R^2/3)*splitCost x y t

/-- The lower squared-distance inequality used for CAT(0) interpolation. -/
def LowerSquareComparison (g : Interpolation X) : Prop :=
  ∀ b x y (t : I),
    splitCost x y t ≤ (1-(t:ℝ))*dist x b^2+(t:ℝ)*dist y b^2-dist (g.interp x y t) b^2

/-- Only the upper comparison is restricted to the region U. -/
structure SquareComparisonOn (g : Interpolation X) (K : ℝ) (U : Set X) : Prop where
  lower : LowerSquareComparison g
  upper : ∀ b ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ (t : I) (R : ℝ), dist x b ≤ R → dist y b ≤ R →
    (1-(t:ℝ))*dist x b^2+(t:ℝ)*dist y b^2-dist (g.interp x y t) b^2 ≤
      (1+K*R^2/3)*splitCost x y t

theorem SquareComparison.on {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (U : Set X) : SquareComparisonOn g K U :=
  ⟨hc.lower,fun b _ x _ y _ => hc.upper b x y⟩

namespace Tree

theorem nodesIn_mono {g : Interpolation X} {A B : Set X} {T : Tree X}
    (hT : T.NodesIn g A) (hAB : A ⊆ B) : T.NodesIn g B := by
  induction T with
  | leaf x => exact hAB hT
  | join t l r il ir => exact ⟨hAB hT.1,il hT.2.1,ir hT.2.2⟩

theorem leavesIn_of_nodesIn {g : Interpolation X} {A : Set X} {T : Tree X}
    (hT : T.NodesIn g A) : T.LeavesIn A := by
  induction T with
  | leaf x => exact hT
  | join t l r il ir => exact ⟨il hT.2.1,ir hT.2.2⟩

def cost (g : Interpolation X) : Tree X → ℝ
  | leaf _ => 0
  | join t l r => splitCost (l.value g) (r.value g) t+(1-(t:ℝ))*l.cost g+(t:ℝ)*r.cost g

theorem cost_nonneg (g : Interpolation X) (T : Tree X) : 0 ≤ T.cost g := by
  induction T with
  | leaf x => exact le_rfl
  | join t l r il ir =>
    have h₀ : 0 ≤ (t:ℝ) := t.property.1
    have h₁ : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.property.2
    simp only [cost,splitCost]
    positivity

theorem average_dist_sq_of_lower {g : Interpolation X} (hc : LowerSquareComparison g)
    (T : Tree X) (b : X) :
    T.cost g ≤ T.average (fun x => dist x b^2)-dist (T.value g) b^2 := by
  induction T with
  | leaf x => simp [cost,average,value]
  | join t l r il ir =>
    have h₁ := mul_le_mul_of_nonneg_left il (sub_nonneg.mpr t.property.2)
    have h₂ := mul_le_mul_of_nonneg_left ir t.property.1
    have h₃ := hc b (l.value g) (r.value g) t
    simp only [average,value,cost]
    linarith only [h₁,h₂,h₃]

theorem average_dist_sq_lower {g : Interpolation X} {K : ℝ} (hc : SquareComparison g K)
    (T : Tree X) (b : X) :
    T.cost g ≤ T.average (fun x => dist x b^2)-dist (T.value g) b^2 :=
  average_dist_sq_of_lower hc.lower T b

theorem average_dist_sq_upper_on {g : Interpolation X} {K : ℝ} {U : Set X} (hc : SquareComparisonOn g K U)
    {T : Tree X} {b : X} {R : ℝ} (hb : b ∈ U) (hT : T.NodesIn g (closedBall b R ∩ U)) :
    T.average (fun x => dist x b^2)-dist (T.value g) b^2 ≤ (1+K*R^2/3)*T.cost g := by
  induction T with
  | leaf x => simp [cost,average,value]
  | join t l r il ir =>
    have h₁ := mul_le_mul_of_nonneg_left (il hT.2.1) (sub_nonneg.mpr t.property.2)
    have h₂ := mul_le_mul_of_nonneg_left (ir hT.2.2) t.property.1
    have hl := value_mem_of_nodesIn hT.2.1
    have hr := value_mem_of_nodesIn hT.2.2
    have h₃ := hc.upper b hb (l.value g) hl.2 (r.value g) hr.2 t R hl.1 hr.1
    simp only [average,value,cost]
    linarith only [h₁,h₂,h₃]

theorem average_dist_sq_upper {g : Interpolation X} {K : ℝ} (hc : SquareComparison g K)
    {T : Tree X} {b : X} {R : ℝ} (hT : T.NodesIn g (closedBall b R)) :
    T.average (fun x => dist x b^2)-dist (T.value g) b^2 ≤ (1+K*R^2/3)*T.cost g :=
  average_dist_sq_upper_on (hc.on univ) (mem_univ b) (nodesIn_mono hT fun x hx => ⟨hx,mem_univ x⟩)

omit [MetricSpace X] in
theorem average_const (T : Tree X) (c : ℝ) : T.average (fun _ => c) = c := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [average,il,ir]; ring

omit [MetricSpace X] in
theorem average_add (T : Tree X) (f h : X → ℝ) :
    T.average (fun x => f x+h x) = T.average f+T.average h := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [average,il,ir]; ring

omit [MetricSpace X] in
theorem average_mul (T : Tree X) (f : X → ℝ) (c : ℝ) :
    T.average (fun x => c*f x) = c*T.average f := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [average,il,ir]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector leaf average with the same deterministic weights as the tree. -/
def vectorAverage (f : X → E) : Tree X → E
  | leaf x => f x
  | join t l r => (1-(t:ℝ)) • l.vectorAverage f+(t:ℝ) • r.vectorAverage f

omit [MetricSpace X] in
theorem inner_vectorAverage (T : Tree X) (f : X → E) (u : E) :
    ⟪u,T.vectorAverage f⟫_ℝ = T.average (fun x => ⟪u,f x⟫_ℝ) := by
  induction T with
  | leaf _ => rfl
  | join t l r il ir => simp only [vectorAverage,average,inner_add_right,real_inner_smul_right,il,ir]

end Tree

/-- The normal-coordinate squared-distance error, in the sign convention
of the depth manuscript. -/
def directionalError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p b : X) (log : X → E) (x : X) : ℝ :=
  dist b x^2-dist b p^2+2*⟪log b,log x⟫_ℝ-dist p x^2

/-- Dividing the split defect by its parameter and passing to the
one-sided first variation gives the local squared-distance error bound. -/
theorem directionalError_bounds_on {g : Interpolation X} {K δ : ℝ} {U : Set X} (hc : SquareComparisonOn g K U)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p b x : X} {log : X → E} (hpU : p ∈ U) (hbU : b ∈ U) (hxU : x ∈ U)
    (hδ : 0 ≤ δ) (hb : dist b p ≤ δ) (hx : dist p x ≤ δ)
    (hfirst : HasDerivWithinAt (fun t => dist b (g.point p x t)^2)
      (-2*⟪log b,log x⟫_ℝ) (Ioi (0:ℝ)) 0) :
    0 ≤ directionalError p b log x ∧ directionalError p b log x ≤ 4*(K*δ^2/3)*dist p x^2 := by
  let f := fun t => dist b (g.point p x t)^2
  let d := dist p x
  have hbx : dist x b ≤ 2*δ := by
    have h := dist_triangle x p b
    rw [dist_comm x p,dist_comm p b] at h
    linarith only [h,hx,hb]
  have hbp : dist p b ≤ 2*δ := by rw [dist_comm p b]; linarith only [hδ,hb]
  have hf : f 0 = dist b p^2 := by simp [f,g.left]
  have he := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hfirst
  let err := fun t : ℝ => dist b x^2-dist b p^2-slope f 0 t-(1-t)*d^2
  have hlim : Tendsto err (𝓝[>] (0:ℝ)) (𝓝 (directionalError p b log x)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    convert ((tendsto_const_nhds (x := dist b x^2-dist b p^2)).sub he).sub
      (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (d^2)) using 2
    simp [directionalError,d]
  have herr (t : ℝ) (ht : t ≠ 0) :
      err t*t = (1-t)*dist b p^2+t*dist b x^2-f t-(1-t)*t*d^2 := by
    dsimp [err]
    rw [slope_def_field,sub_zero,hf]
    field_simp [ht]; ring
  have hlow : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ err t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht h₁
    have ht' : 0 < t := ht
    have h := hc.lower b p x ⟨t,ht'.le,h₁.le⟩
    simp only [splitCost,Interpolation.interp,Subtype.coe_mk] at h
    rw [dist_comm p b,dist_comm x b,dist_comm (g.point p x t) b] at h
    change (1-t)*t*d^2 ≤ (1-t)*dist b p^2+t*dist b x^2-f t at h
    apply (mul_le_mul_right ht').mp
    rw [zero_mul,herr t ht'.ne']
    linarith only [h]
  have hhigh : ∀ᶠ t in 𝓝[>] (0:ℝ), err t ≤ 4*(K*δ^2/3)*(1-t)*d^2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht h₁
    have ht' : 0 < t := ht
    have h := hc.upper b hbU p hpU x hxU ⟨t,ht'.le,h₁.le⟩ (2*δ) hbp hbx
    simp only [splitCost,Interpolation.interp,Subtype.coe_mk] at h
    rw [dist_comm p b,dist_comm x b,dist_comm (g.point p x t) b] at h
    change (1-t)*dist b p^2+t*dist b x^2-f t ≤ (1+K*(2*δ)^2/3)*((1-t)*t*d^2) at h
    apply (mul_le_mul_right ht').mp
    rw [herr t ht'.ne']
    linarith only [h]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlim' : Tendsto (fun t : ℝ => 4*(K*δ^2/3)*(1-t)*d^2) (𝓝[>] (0:ℝ))
      (𝓝 (4*(K*δ^2/3)*dist p x^2)) := by
    simpa [d] using (((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul (4*(K*δ^2/3))).mul_const (d^2)
  exact ⟨ge_of_tendsto hlim hlow,le_of_tendsto_of_tendsto hlim hlim' hhigh⟩

theorem directionalError_bounds_of_le {g : Interpolation X} {K δ : ℝ} (hc : SquareComparison g K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p b x : X} {log : X → E} (hδ : 0 ≤ δ) (hb : dist b p ≤ δ) (hx : dist p x ≤ δ)
    (hfirst : HasDerivWithinAt (fun t => dist b (g.point p x t)^2)
      (-2*⟪log b,log x⟫_ℝ) (Ioi (0:ℝ)) 0) :
    0 ≤ directionalError p b log x ∧ directionalError p b log x ≤ 4*(K*δ^2/3)*dist p x^2 :=
  directionalError_bounds_on (hc.on univ) (mem_univ p) (mem_univ b) (mem_univ x) hδ hb hx hfirst

/-- The radial error bound when the testing ray reaches the ball's radius. -/
theorem directionalError_bounds {g : Interpolation X} {K δ : ℝ} (hc : SquareComparison g K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p b x : X} {log : X → E} (hδ : 0 ≤ δ) (hb : dist b p = δ) (hx : dist p x ≤ δ)
    (hfirst : HasDerivWithinAt (fun t => dist b (g.point p x t)^2)
      (-2*⟪log b,log x⟫_ℝ) (Ioi (0:ℝ)) 0) :
    0 ≤ directionalError p b log x ∧ directionalError p b log x ≤ 4*(K*δ^2/3)*dist p x^2 :=
  directionalError_bounds_of_le hc hδ hb.le hx hfirst

section DirectionalTree

open Tree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First variation for the testing rays, stated only at the selected nodes. -/
def FirstVariation (g : Interpolation X) (p b : X) (log : X → E) (x : X) : Prop :=
  HasDerivWithinAt (fun t => dist b (g.point p x t)^2)
    (-2*⟪log b,log x⟫_ℝ) (Ioi (0:ℝ)) 0

/-- Unnormalized directional bound with the test point anywhere in the ball. -/
theorem tree_directional_inner_bound_on {g : Interpolation X} {K δ : ℝ} {U : Set X} (hc : SquareComparisonOn g K U)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) {p b : X} (hb : dist b p ≤ δ) (hpU : p ∈ U) (hbU : b ∈ U) {log : X → E}
    {T : Tree X} (hT : T.NodesIn g {x | x ∈ closedBall p δ ∧ x ∈ U ∧ FirstVariation g p b log x}) :
    |⟪log b,T.vectorAverage log-log (T.value g)⟫_ℝ| ≤
      (5*K*δ^2/6)*T.average (fun x => dist x p^2) := by
  let q := T.value g
  let V := T.average (fun x => dist x p^2)
  let C := T.cost g
  let a := K*δ^2/3
  let e := directionalError p b log
  let B := T.average (fun x => dist x b^2)-dist q b^2
  let rp := V-dist q p^2-C
  let rb := B-C
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hC : 0 ≤ C := T.cost_nonneg g
  have hBall : T.NodesIn g (closedBall p δ ∩ U) := nodesIn_mono hT fun _ hx => ⟨hx.1,hx.2.1⟩
  have hBall' : T.NodesIn g (closedBall b (2*δ) ∩ U) := nodesIn_mono hBall fun x hx => by
    refine ⟨mem_closedBall.mpr ?_,hx.2⟩
    have h := dist_triangle x p b
    rw [dist_comm p b] at h
    exact h.trans (by linarith only [mem_closedBall.mp hx.1,hb])
  have hp₀ : 0 ≤ rp := sub_nonneg.mpr (T.average_dist_sq_of_lower hc.lower p)
  have hp₁ : rp ≤ a*C := by
    dsimp [rp,V,q,a,C]
    linarith only [average_dist_sq_upper_on hc hpU hBall]
  have hb₀ : 0 ≤ rb := sub_nonneg.mpr (T.average_dist_sq_of_lower hc.lower b)
  have hb₁ : rb ≤ 4*a*C := by
    dsimp [rb,B,a,q,C]
    linarith only [average_dist_sq_upper_on hc hbU hBall']
  have hx (x : X) (hx : x ∈ {x | x ∈ closedBall p δ ∧ x ∈ U ∧ FirstVariation g p b log x}) :
      0 ≤ e x ∧ e x ≤ 4*a*dist x p^2 := by
    simpa only [e,a,dist_comm p x] using
      directionalError_bounds_on hc hpU hbU hx.2.1 hδ hb (by rw [dist_comm p x]; exact hx.1) hx.2.2
  have hq := hx q (value_mem_of_nodesIn hT)
  have he₀ : 0 ≤ T.average e := by
    rw [← average_const T 0]
    exact average_mono_on_leaves (leavesIn_of_nodesIn hT) fun x h => (hx x h).1
  have he₁ : T.average e ≤ 4*a*V := by
    rw [← average_mul]
    exact average_mono_on_leaves (leavesIn_of_nodesIn hT) fun x h => (hx x h).2
  have he (x : X) : dist x b^2 =
      dist b p^2+(-2)*⟪log b,log x⟫_ℝ+dist x p^2+e x := by
    simp only [e,directionalError,dist_comm b x,dist_comm p x]
    ring
  have h_avg : T.average (fun x => dist x b^2) =
      dist b p^2+(-2)*⟪log b,T.vectorAverage log⟫_ℝ+V+T.average e := by
    rw [show (fun x => dist x b^2) = _ from funext he]
    simp only [average_add,average_const,average_mul,inner_vectorAverage,V]
  have hid : 2*⟪log b,T.vectorAverage log-log q⟫_ℝ = rp-rb+T.average e-e q := by
    rw [inner_sub_right]
    dsimp [rb,rp,B]
    linarith only [h_avg,he q]
  have hCV : C+dist q p^2 ≤ V := by dsimp [rp] at hp₀; linarith only [hp₀]
  have hV : 0 ≤ V := by linarith only [hCV,hC,sq_nonneg (dist q p)]
  have hlo : -(5*a*V) ≤ 2*⟪log b,T.vectorAverage log-log q⟫_ℝ := by
    rw [hid]
    have h₁ := mul_le_mul_of_nonneg_left hCV (show 0 ≤ 4*a by positivity)
    have h₂ := mul_nonneg ha hV
    linarith only [h₁,h₂,hp₀,hb₁,he₀,hq.2]
  have hup : 2*⟪log b,T.vectorAverage log-log q⟫_ℝ ≤ 5*a*V := by
    rw [hid]
    have h₁ : C ≤ V := by linarith only [hCV,sq_nonneg (dist q p)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ ha
    linarith only [h₂,hp₁,hb₀,he₁,hq.1]
  have h := abs_le.mpr ⟨hlo,hup⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  dsimp [a,V] at h
  linarith only [h]

theorem tree_directional_inner_bound {g : Interpolation X} {K δ : ℝ} (hc : SquareComparison g K)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) {p b : X} (hb : dist b p ≤ δ) {log : X → E}
    {T : Tree X} (hT : T.NodesIn g {x | x ∈ closedBall p δ ∧ FirstVariation g p b log x}) :
    |⟪log b,T.vectorAverage log-log (T.value g)⟫_ℝ| ≤
      (5*K*δ^2/6)*T.average (fun x => dist x p^2) :=
  tree_directional_inner_bound_on (hc.on univ) hK hδ hb (mem_univ p) (mem_univ b)
    (nodesIn_mono hT fun x hx => ⟨hx.1,mem_univ x,hx.2⟩)

/-- Equation (3) for a finite tree, with the testing direction normalized. -/
theorem tree_directional_bound {g : Interpolation X} {K δ : ℝ} (hc : SquareComparison g K)
    (hK : 0 ≤ K) (hδ : 0 < δ) {p b : X} (hb : dist b p = δ) {log : X → E}
    {T : Tree X} (hT : T.NodesIn g {x | x ∈ closedBall p δ ∧ FirstVariation g p b log x}) :
    |⟪δ⁻¹ • log b,T.vectorAverage log-log (T.value g)⟫_ℝ| ≤
      (5*K*δ/6)*T.average (fun x => dist x p^2) := by
  rw [real_inner_smul_left,← div_eq_inv_mul,abs_div,abs_of_pos hδ,div_le_iff₀ hδ]
  have h := tree_directional_inner_bound hc hK hδ.le hb.le hT
  linarith only [h]

end DirectionalTree

/-- Distances from the interpolant to the two endpoints of a constant-speed
segment. -/
def EndpointSpeed (g : Interpolation X) : Prop :=
  ∀ x y (t : I), dist (g.interp x y t) x = (t:ℝ)*dist x y ∧
    dist (g.interp x y t) y = (1-(t:ℝ))*dist x y

/-- The CAT(0) split comparison yields convexity of distance between
corresponding points of two segments. -/
theorem paired_dist_le_of_lower {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (x y x' y' : X) (t : I) :
    dist (g.interp x y t) (g.interp x' y' t) ≤
      (1-(t:ℝ))*dist x x'+(t:ℝ)*dist y y' := by
  let T : ℝ := t
  have ht : 0 ≤ T := t.2.1
  have ht' : 0 ≤ 1-T := sub_nonneg.mpr t.2.2
  have hleft (a b c : X) :
      dist (g.interp a b t) (g.interp a c t) ≤ T*dist b c := by
    let v := g.interp a c t
    apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
    have h₁ := hc v a b t
    have h₂ := hc b a c t
    rw [dist_comm a v,(hs a c t).1,dist_comm b v] at h₁
    have h₃ := mul_le_mul_of_nonneg_left h₂ ht
    simp only [splitCost,T,v,dist_comm c b] at h₁ h₃ ⊢
    nlinarith only [h₁,h₃]
  have hright (a b c : X) :
      dist (g.interp a c t) (g.interp b c t) ≤ (1-T)*dist a b := by
    let v := g.interp b c t
    apply le_of_sq_le_sq _ (mul_nonneg ht' dist_nonneg)
    have h₁ := hc v a c t
    have h₂ := hc a b c t
    rw [dist_comm c v,(hs b c t).2,dist_comm a v] at h₁
    rw [dist_comm b a] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ ht'
    simp only [splitCost,T,v,dist_comm c a] at h₁ h₃ ⊢
    nlinarith only [h₁,h₃]
  calc
    _ ≤ dist (g.interp x y t) (g.interp x y' t) +
        dist (g.interp x y' t) (g.interp x' y' t) := dist_triangle _ _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add (hleft x y y') (hright x x' y')

theorem paired_dist_le {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (x y x' y' : X) (t : I) :
    dist (g.interp x y t) (g.interp x' y' t) ≤
      (1-(t:ℝ))*dist x x'+(t:ℝ)*dist y y' :=
  paired_dist_le_of_lower hc.lower hs x y x' y' t

namespace Tree

/-- Replace the leaves while retaining the sampled tree's fractions and shape. -/
def replace (f : X → X) : Tree X → Tree X
  | leaf x => leaf (f x)
  | join t l r => join t (l.replace f) (r.replace f)

theorem replacement_distance_le_of_lower {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (T : Tree X) (f : X → X) :
    dist (T.value g) ((T.replace f).value g) ≤ T.average (fun x => dist x (f x)) := by
  induction T with
  | leaf x => exact le_rfl
  | join t l r il ir =>
    exact (paired_dist_le_of_lower hc hs _ _ _ _ t).trans
      (add_le_add (mul_le_mul_of_nonneg_left il (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left ir t.2.1))

theorem replacement_distance_le {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (T : Tree X) (f : X → X) :
    dist (T.value g) ((T.replace f).value g) ≤ T.average (fun x => dist x (f x)) :=
  replacement_distance_le_of_lower hc.lower hs T f

end Tree

section ActualOutput

open Tree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Select the test point on the ray to the actual output, using only the
portion of the segment up to that output. -/
def outputTest (g : Interpolation X) (p y : X) (δ : ℝ) : X :=
  g.point p y (δ/dist y p)

theorem outputTest_distances {g : Interpolation X} (hs : EndpointSpeed g)
    {p y : X} {δ : ℝ} (hδ : 0 < δ) (hy : δ ≤ dist y p) :
    dist (outputTest g p y δ) p = δ ∧ dist (outputTest g p y δ) y = dist y p-δ := by
  have hd := hδ.trans_le hy
  let t : I := ⟨δ/dist y p,div_nonneg hδ.le hd.le,(div_le_one hd).mpr hy⟩
  obtain ⟨h₁,h₂⟩ := hs p y t
  change dist (outputTest g p y δ) p = δ ∧ _
  change dist (outputTest g p y δ) p = (δ/dist y p)*dist p y at h₁
  change dist (outputTest g p y δ) y = (1-δ/dist y p)*dist p y at h₂
  rw [dist_comm p y,div_mul_cancel₀ _ hd.ne'] at h₁
  rw [dist_comm p y,sub_mul,one_mul,div_mul_cancel₀ _ hd.ne'] at h₂
  exact ⟨h₁,h₂⟩

/-- Finite angle comparison on the three points needed for this output.
The equality of radial distances forces the two vectors on the output ray
to be positively proportional. -/
theorem output_direction_lower {p y b q : X} {δ : ℝ} {log : X → E}
    (hδ : 0 < δ) (hb : dist b p = δ) (hby : dist b y = dist y p-δ)
    (hyNorm : ‖log y‖ = dist y p) (hbNorm : ‖log b‖ = dist b p)
    (hbyLog : ‖log y-log b‖ ≤ dist b y) (hyqLog : ‖log y-log q‖ ≤ dist y q) :
    dist y p-⟪δ⁻¹ • log b,log q⟫_ℝ ≤ dist y q := by
  let d := dist y p
  let u := δ⁻¹ • log b
  have hu : ‖u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hδ.le),hbNorm,hb,inv_mul_cancel₀ hδ.ne']
  have hsq : ‖log y-log b‖^2 ≤ (d-δ)^2 := by
    rw [hby] at hbyLog
    exact pow_le_pow_left₀ (norm_nonneg _) hbyLog _
  have hinner : d*δ ≤ ⟪log y,log b⟫_ℝ := by
    rw [norm_sub_sq_real,hyNorm,hbNorm,hb] at hsq
    change d^2-2*⟪log y,log b⟫_ℝ+δ^2 ≤ (d-δ)^2 at hsq
    nlinarith only [hsq]
  have hinner' : d ≤ ⟪log y,u⟫_ℝ := by
    rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hδ]
    exact hinner
  have hD : 0 ≤ d := dist_nonneg
  have hray : log y = d • u := by
    have h : ‖log y-d • u‖^2 ≤ 0 := by
      rw [norm_sub_sq_real,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg hD,mul_one,
        real_inner_smul_right,hyNorm]
      have h := mul_le_mul_of_nonneg_left hinner' hD
      change d^2-2*(d*⟪log y,u⟫_ℝ)+d^2 ≤ 0
      linarith only [h]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero (le_antisymm h (sq_nonneg _))))
  have hi : ⟪u,log y⟫_ℝ = d := by
    rw [hray,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  calc
    _ = ⟪u,log y-log q⟫_ℝ := by rw [inner_sub_right,hi]
    _ ≤ ‖log y-log q‖ := by simpa only [hu,one_mul] using real_inner_le_norm u (log y-log q)
    _ ≤ _ := hyqLog

/-- The estimate holds for each actual replacement output. All log and
first-variation assumptions can be restricted to a single finite set of
points containing the two trees' nodes, the output, and its test point. -/
theorem pointwise_replacement_bound {g : Interpolation X} {K δ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K) (hδ : 0 < δ)
    (original sampled : Tree X) (replaceLeaf : X → X) (log : X → E) (A : Set X) :
    let p := original.value g
    let y := (sampled.replace replaceLeaf).value g
    let b := outputTest g p y δ
    original.NodesIn g (closedBall p δ ∩ A) →
    sampled.NodesIn g (closedBall p δ ∩ A) →
    y ∈ A → b ∈ A → δ ≤ dist y p →
    (∀ x ∈ A, ‖log x‖ = dist x p) →
    (∀ x ∈ A, ∀ z ∈ A, ‖log x-log z‖ ≤ dist x z) →
    (∀ x ∈ closedBall p δ ∩ A, FirstVariation g p b log x) →
    dist y p ≤ sampled.average (fun x => dist x (replaceLeaf x)) +
      ‖sampled.vectorAverage log-original.vectorAverage log‖ +
      (5*K*δ/6)*(original.average (fun x => dist x p^2)+sampled.average (fun x => dist x p^2)) := by
  dsimp only
  intro hT hS hyA hbA hy hnorm hcompare hfirst
  let p := original.value g
  let q := sampled.value g
  let y := (sampled.replace replaceLeaf).value g
  let b := outputTest g p y δ
  let u := δ⁻¹ • log b
  have hb := outputTest_distances hs (p := p) hδ hy
  have hu : ‖u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hδ.le),
      hnorm b hbA,hb.1,inv_mul_cancel₀ hδ.ne']
  have hpA : p ∈ A := (value_mem_of_nodesIn hT).2
  have hqA : q ∈ A := (value_mem_of_nodesIn hS).2
  have h0 : log p = 0 := norm_eq_zero.mp ((hnorm p hpA).trans (dist_self p))
  have hdir := output_direction_lower hδ hb.1 hb.2 (hnorm y hyA) (hnorm b hbA)
    (by rw [dist_comm b y]; exact hcompare y hyA b hbA) (hcompare y hyA q hqA)
  have hNodes : ∀ x ∈ closedBall p δ ∩ A, x ∈ {x | x ∈ closedBall p δ ∧ FirstVariation g p b log x} :=
    fun x hx => ⟨hx.1,hfirst x hx⟩
  have h₁ := tree_directional_bound hc hK hδ hb.1 (nodesIn_mono hT hNodes)
  have h₂ := tree_directional_bound hc hK hδ hb.1 (nodesIn_mono hS hNodes)
  change |⟪u,original.vectorAverage log-log p⟫_ℝ| ≤ _ at h₁
  change |⟪u,sampled.vectorAverage log-log q⟫_ℝ| ≤ _ at h₂
  rw [h0,sub_zero] at h₁
  have hmid : ⟪u,sampled.vectorAverage log-original.vectorAverage log⟫_ℝ ≤
      ‖sampled.vectorAverage log-original.vectorAverage log‖ := by
    simpa only [hu,one_mul] using real_inner_le_norm u _
  have hdist := replacement_distance_le hc hs sampled replaceLeaf
  rw [dist_comm] at hdist
  have h₁' := le_abs_self _ |>.trans h₁
  have h₂' := neg_le_abs _ |>.trans h₂
  rw [inner_sub_right] at h₂' hmid
  change dist y p-⟪u,log q⟫_ℝ ≤ dist y q at hdir
  change dist y q ≤ _ at hdist
  change dist y p ≤ _
  linarith only [hdir,hdist,h₁',h₂',hmid]

end ActualOutput

section FlatRegression

open Tree

private theorem real_point (x y t : ℝ) : (euclidean ℝ).point x y t = (1-t)*x+t*y := rfl

private theorem real_comparison : SquareComparison (euclidean ℝ) 0 := by
  constructor
  · intro b x y t
    rw [euclidean_flat ℝ x y b t]
    dsimp [splitCost]
    linarith
  · intro b x y t R _ _
    rw [euclidean_flat ℝ x y b t]
    dsimp [splitCost]
    simp only [zero_mul,zero_div,add_zero,one_mul]
    linarith

private theorem real_speed : EndpointSpeed (euclidean ℝ) := by
  intro x y t
  have h₀ : 0 ≤ (t:ℝ) := t.2.1
  have h₁ : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.2.2
  simp only [Interpolation.interp,real_point,Real.dist_eq]
  rw [show (1-(t:ℝ))*x+(t:ℝ)*y-x = (t:ℝ)*(y-x) by ring,
    show (1-(t:ℝ))*x+(t:ℝ)*y-y = (1-(t:ℝ))*(x-y) by ring,
    abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₁,abs_sub_comm y x]
  exact ⟨rfl,rfl⟩

private theorem real_firstVariation (p b x : ℝ) :
    FirstVariation (euclidean ℝ) p b (fun z => z-p) x := by
  have h : HasDerivAt (fun t : ℝ => b-p+(p-x)*t) (p-x) 0 := by
    have hm : HasDerivAt (fun t : ℝ => (p-x)*t) (p-x) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (p-x)
    exact hm.const_add (b-p)
  unfold FirstVariation
  simp only [real_point,Real.dist_eq,sq_abs]
  have he : (fun t : ℝ => b-((1-t)*p+t*x)) = fun t => b-p+(p-x)*t := by
    funext t
    ring
  simp_rw [show ∀ t : ℝ, b-((1-t)*p+t*x) = b-p+(p-x)*t from congrFun he]
  have h' := (h.pow 2).hasDerivWithinAt (s := Ioi (0:ℝ))
  convert h' using 1
  simp [RCLike.inner_apply]
  ring

/-- The same sampled tree can have outputs on opposite sides of the input
ball. Its tests use opposite radial directions. -/
theorem real_opposite_output_tests :
    outputTest (euclidean ℝ) 0 2 1 = 1 ∧ outputTest (euclidean ℝ) 0 (-2) 1 = -1 := by
  norm_num [outputTest,real_point,Real.dist_eq]

/-- The pointwise inequality is sharp in this flat example. The sampled
mean is 1, the replacement output is 2, and the radius is 1. -/
theorem real_sharp_replacement_bound :
    let original : Tree ℝ := .join ⟨1/2,by norm_num,by norm_num⟩ (.leaf (-1)) (.leaf 1)
    let sampled : Tree ℝ := .leaf 1
    let f := fun x : ℝ => x+1
    dist ((sampled.replace f).value (euclidean ℝ)) (original.value (euclidean ℝ)) ≤
      sampled.average (fun x => dist x (f x))+
      ‖sampled.vectorAverage id-original.vectorAverage id‖ := by
  dsimp only
  let original : Tree ℝ := .join ⟨1/2,by norm_num,by norm_num⟩ (.leaf (-1)) (.leaf 1)
  let sampled : Tree ℝ := .leaf 1
  let f := fun x : ℝ => x+1
  have hp : original.value (euclidean ℝ) = 0 := by
    norm_num [original,value,Interpolation.interp,real_point]
  have hy : (sampled.replace f).value (euclidean ℝ) = 2 := by norm_num [sampled,replace,value,f]
  have ht : original.NodesIn (euclidean ℝ) (closedBall (original.value (euclidean ℝ)) 1 ∩ univ) := by
    rw [hp]
    norm_num [original,NodesIn,value,Interpolation.interp,real_point,Real.dist_eq]
  have hs : sampled.NodesIn (euclidean ℝ) (closedBall (original.value (euclidean ℝ)) 1 ∩ univ) := by
    rw [hp]
    norm_num [sampled,NodesIn,Real.dist_eq]
  have hl (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖id x‖ = dist x (original.value (euclidean ℝ)) := by
    simp [hp,Real.dist_eq,Real.norm_eq_abs]
  have hfirst (x : ℝ) (_ : x ∈ closedBall (original.value (euclidean ℝ)) 1 ∩ univ) :
      FirstVariation (euclidean ℝ) (original.value (euclidean ℝ))
        (outputTest (euclidean ℝ) (original.value (euclidean ℝ))
          ((sampled.replace f).value (euclidean ℝ)) 1) id x := by
    rw [hp,hy,real_opposite_output_tests.1]
    simpa only [sub_zero] using real_firstVariation 0 1 x
  have h := pointwise_replacement_bound real_comparison real_speed (by norm_num) (δ := 1) (by norm_num)
    original sampled f id univ ht hs (mem_univ _) (mem_univ _)
    (by rw [hp,hy]; norm_num [Real.dist_eq]) hl
    (fun x _ z _ => by rw [dist_eq_norm]; rfl) hfirst
  simpa only [mul_zero,zero_mul,zero_div,add_zero] using h

end FlatRegression

end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.directionalError_bounds
#print axioms KKM.InterpolationTreeClipping.tree_directional_bound
#print axioms KKM.InterpolationTreeClipping.pointwise_replacement_bound
