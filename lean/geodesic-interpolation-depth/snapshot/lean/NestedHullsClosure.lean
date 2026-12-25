import NestedHullsTree

/-! Compact minimization for finite interpolation trees and nested hulls. -/

open Set Metric
open scoped unitInterval ContDiff

namespace KKM.NestedHullsEndpoint

noncomputable section

open InterpolationTreeClipping HullStageDescent

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Local balls in the image, with a common coefficient at every interior
point, give a fixed ball in the image of the compact closed input ball. -/
theorem ball_subset_image_of_local {g : Interpolation X} (hs : EndpointSpeed g)
    {f : Y → X} (hf : Continuous f) {u₀ : Y} {a C : ℝ}
    (ha : 0 < a) (hcompact : IsCompact (closedBall u₀ a))
    (hlocal : ∀ u ∈ ball u₀ a, ∀ c, 0 < c → c < C →
      CoversSmallBalls (fun r => f '' ball u r) (f u) c) :
    ball (f u₀) (a*C) ⊆ f '' closedBall u₀ a := by
  intro y hy
  have hy' : dist (f u₀) y / a < C := by
    apply (div_lt_iff₀ ha).2
    rw [mul_comm,dist_comm]
    exact hy
  obtain ⟨μ,hμ,hμC⟩ := exists_between hy'
  have hμ₀ := (div_nonneg dist_nonneg ha.le).trans_lt hμ
  obtain ⟨c,hμc,hcC⟩ := exists_between hμC
  have hc₀ := hμ₀.trans hμc
  let G (u : Y) := dist (f u) y + μ*dist u u₀
  have hGc : Continuous G := (hf.dist continuous_const).add
    (continuous_const.mul (continuous_id.dist continuous_const))
  have hu₀ : u₀ ∈ closedBall u₀ a := mem_closedBall_self ha.le
  obtain ⟨u,hu,hmin⟩ := hcompact.exists_isMinOn ⟨u₀,hu₀⟩ hGc.continuousOn
  have hinit : G u ≤ dist (f u₀) y := by
    have h : G u ≤ G u₀ := hmin hu₀
    simpa only [G,dist_self,mul_zero,add_zero] using h
  have hprice : dist (f u₀) y < μ*a := (div_lt_iff₀ ha).1 hμ
  have hu' : u ∈ ball u₀ a := by
    change dist u u₀ < a
    apply lt_of_not_ge
    intro h
    have hbd : μ*a ≤ G u := by
      dsimp only [G]
      exact (mul_le_mul_of_nonneg_left h hμ₀.le).trans
        (le_add_of_nonneg_left dist_nonneg)
    exact (not_lt_of_ge (hbd.trans hinit)) hprice
  refine ⟨u,hu,?_⟩
  apply Classical.byContradiction
  intro hne
  let d := dist (f u) y
  have hd : 0 < d := dist_pos.mpr hne
  obtain ⟨δ,hδ,hball⟩ := hlocal u hu' c hc₀ hcC
  let r := min δ (min (a-dist u u₀) (d/c)) / 2
  have hgap : 0 < a-dist u u₀ := sub_pos.mpr hu'
  have hquot : 0 < d/c := div_pos hd hc₀
  have hr : 0 < r := by dsimp [r]; positivity
  have hrmin : r < min δ (min (a-dist u u₀) (d/c)) := by
    dsimp [r]
    exact half_lt_self (lt_min hδ (lt_min hgap hquot))
  have hrδ := hrmin.trans_le (min_le_left _ _)
  have hra := (hrmin.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrc := (hrmin.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨ν,hμν,hνc⟩ := exists_between hμc
  have hν₀ := hμ₀.trans hμν
  have hmove : ν*r < d := (mul_lt_mul_of_pos_right hνc hr).trans
    (by simpa only [mul_comm] using (lt_div_iff₀ hc₀).1 hrc)
  let t : I := ⟨ν*r/d, div_nonneg (mul_nonneg hν₀.le hr.le) hd.le,
    (div_le_iff₀ hd).2 (by simpa only [one_mul] using hmove.le)⟩
  let z := g.interp (f u) y t
  have htd : (t:ℝ)*d = ν*r := div_mul_cancel₀ _ hd.ne'
  have hz : z ∈ ball (f u) (c*r) := by
    change dist z (f u) < c*r
    rw [(hs (f u) y t).1, htd]
    exact mul_lt_mul_of_pos_right hνc hr
  have hz' : dist z y = d-ν*r := by
    rw [(hs (f u) y t).2]
    change (1-(t:ℝ))*d = _
    rw [sub_mul,one_mul,htd]
  obtain ⟨v,hv,hvz⟩ := hball r ⟨hr,hrδ⟩ hz
  have hv' : v ∈ closedBall u₀ a := by
    have hvu : dist v u < r := hv
    exact (dist_triangle v u u₀).trans (by linarith only [hvu,hra])
  have hm : G u ≤ G v := hmin hv'
  have hg : G v < G u := by
    have hvu : dist v u < r := hv
    have htri := dist_triangle v u u₀
    have hpen := mul_le_mul_of_nonneg_left htri hμ₀.le
    dsimp only [G]
    rw [hvz,hz']
    change d-ν*r+μ*dist v u₀ < d+μ*dist u u₀
    linarith only [hpen,mul_lt_mul_of_pos_left hvu hμ₀,
      mul_lt_mul_of_pos_right hμν hr]
  exact (not_lt_of_ge hm) hg

namespace Tree

local notation "InterpTree" => InterpolationTreeClipping.Tree

/-- Preserve the shape and split weights while replacing the labels at
the individual leaf occurrences. -/
def relabel (T : InterpTree X) : (T.LeafIndex → X) → InterpTree X :=
  match T with
  | .leaf _ => fun f => .leaf (f ())
  | .join p l r => fun f => .join p (relabel l (f ∘ Sum.inl)) (relabel r (f ∘ Sum.inr))

theorem relabel_value (g : Interpolation X) (T : InterpTree X) (f : T.LeafIndex → X) :
    (relabel T f).value g = eval g T f := by
  induction T with
  | leaf => rfl
  | join p l r il ir =>
    change g.interp ((relabel l _).value g) ((relabel r _).value g) p = _
    rw [il,ir]
    rfl

theorem eval_leafLabel (g : Interpolation X) (T : InterpTree X) :
    eval g T T.leafLabel = T.value g := by
  induction T with
  | leaf => rfl
  | join p l r il ir =>
    change g.interp (eval g l l.leafLabel) (eval g r r.leafLabel) p = _
    rw [il,ir]
    rfl

omit [MetricSpace X] in
theorem relabel_leavesIn (T : InterpTree X) (f : T.LeafIndex → X) {S : Set X}
    (h : ∀ i, f i ∈ S) : (relabel T f).LeavesIn S := by
  induction T with
  | leaf => exact h ()
  | join p l r il ir =>
    exact ⟨il _ (fun i => h (.inl i)), ir _ (fun i => h (.inr i))⟩

open private outputs_join from NestedHullsTree in
/-- A change of center in the product of leaf positions keeps the same
interpolation map. -/
theorem outputs_relabel_subset (g : Interpolation X) (T : InterpTree X)
    (f : T.LeafIndex → X) {r : ℝ} (hr : 0 < r) :
    outputs g (relabel T f) r ⊆ eval g T '' ball f r := by
  induction T with
  | leaf =>
    rintro z ⟨v,hv,rfl⟩
    exact ⟨v,(dist_pi_lt_iff hr).2 hv,rfl⟩
  | join p l right il ir =>
    intro z hz
    change z ∈ outputs g (.join p (relabel l (f ∘ Sum.inl))
      (relabel right (f ∘ Sum.inr))) r at hz
    rw [outputs_join] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    obtain ⟨v,hv,rfl⟩ := il _ hx
    obtain ⟨w,hw,rfl⟩ := ir _ hy
    refine ⟨Sum.elim v w,(dist_pi_lt_iff hr).2 ?_,rfl⟩
    intro i
    cases i with
    | inl i => exact (dist_pi_lt_iff hr).1 hv i
    | inr i => exact (dist_pi_lt_iff hr).1 hw i

/-- CAT(0) convexity of distance bounds root displacement by the maximum
leaf displacement and in particular gives continuous evaluation. -/
theorem eval_lipschitz {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (T : InterpTree X) : LipschitzWith 1 (eval g T) := by
  apply LipschitzWith.of_dist_le_mul
  simp only [NNReal.coe_one,one_mul]
  induction T with
  | leaf =>
    intro f h
    exact dist_le_pi_dist f h ()
  | join p l r il ir =>
    intro f h
    let fl := f ∘ Sum.inl
    let hl := h ∘ Sum.inl
    let fr := f ∘ Sum.inr
    let hr := h ∘ Sum.inr
    have hl' : dist fl hl ≤ dist f h :=
      (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist f h (.inl i)
    have hr' : dist fr hr ≤ dist f h :=
      (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist f h (.inr i)
    refine (paired_dist_le_of_lower hc hs (eval g l fl) (eval g r fr)
      (eval g l hl) (eval g r hr) p).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left ((il fl hl).trans hl') (sub_nonneg.mpr p.2.2)
    have h₂ := mul_le_mul_of_nonneg_left ((ir fr hr).trans hr') p.2.1
    linarith only [h₁,h₂]

end Tree


open Tree
local notation "InterpTree" => InterpolationTreeClipping.Tree

/-- Apply compact minimization to the product of closed leaf balls,
recentering the local theorem at each interior tuple. -/
theorem tree_fixed_ball [ProperSpace X] {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    {V : Set X} {C a : ℝ} (ha : 0 < a)
    (hlocal : ∀ (T : InterpTree X), T.LeavesIn V → ∀ c, 0 < c → c < C →
      CoversSmallBalls (outputs g T) (T.value g) c)
    (T : InterpTree X) (hT : ∀ i, closedBall (T.leafLabel i) a ⊆ V) :
    ball (T.value g) (a*C) ⊆ eval g T '' closedBall T.leafLabel a := by
  rw [← eval_leafLabel g T]
  refine ball_subset_image_of_local hs (eval_lipschitz hc hs T).continuous ha
    (isCompact_closedBall _ _) ?_
  intro u hu c hc₀ hcC
  have hu' := (dist_pi_lt_iff ha).1 hu
  have hV := relabel_leavesIn T u fun i => hT i (mem_closedBall.mpr (hu' i).le)
  obtain ⟨δ,hδ,hcover⟩ := hlocal (relabel T u) hV c hc₀ hcC
  refine ⟨δ,hδ,?_⟩
  intro r hr z hz
  apply outputs_relabel_subset g T u hr.1
  apply hcover r hr
  simpa only [relabel_value g T u] using hz

/-- A fixed radius at every ordinary root gives the same open neighborhood
of the hull closure inside the larger ordinary hull. -/
theorem hull_closure_neighborhood_of_tree_balls {g : Interpolation X} {F W : Set X}
    (hF : F.Nonempty) {a C : ℝ} (ha : 0 < a)
    (hW : ∀ x ∈ F, closedBall x a ⊆ W)
    (hball : ∀ (T : InterpTree X), T.LeavesIn F →
      ball (T.value g) (a*C) ⊆ eval g T '' closedBall T.leafLabel a) :
    {y | infDist y (closure (hull g.interp F)) < a*C} ⊆ hull g.interp W := by
  intro y hy
  have hne : (hull g.interp F).Nonempty := by
    obtain ⟨x,hx⟩ := hF
    exact ⟨x, mem_iUnion.mpr ⟨0,hx⟩⟩
  change infDist y (closure (hull g.interp F)) < a*C at hy
  rw [infDist_closure] at hy
  obtain ⟨x,hx,hd⟩ := (infDist_lt_iff hne).1 hy
  obtain ⟨T,hT,rfl⟩ := (InterpolationTreeClipping.Tree.mem_hull_iff g F x).1 hx
  obtain ⟨u,hu,hey⟩ := hball T hT hd
  have hu' := (dist_pi_le_iff ha.le).1 hu
  have hleaves : (relabel T u).LeavesIn W := relabel_leavesIn T u fun i =>
    hW _ (InterpolationTreeClipping.Tree.leafLabel_mem hT i) (mem_closedBall.mpr (hu' i))
  rw [← hey,← relabel_value g T u]
  exact InterpolationTreeClipping.Tree.value_mem_hull g hleaves

open CartanHadamardNormalAtlas ManifoldLength InterpolationRauch

section Constructed

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace X] [SimplyConnectedSpace X]
    (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hnonpos : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "G₀" => (constructedExponentialChart A hs hΓ hnonpos hdist)
local notation "B₀" => (extend hs (fun b => ExponentialChart.chart (G₀ b)))
local notation "g₀" => (constructedInterpolation A hs hg hΓ hnonpos hdist)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace X] [SimplyConnectedSpace X] in
include hΓ in
private theorem symbols_two (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
    ContDiffAt ℝ 2 (A.metric i).Γ x :=
  (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)

omit [CompleteSpace E] in
include A hs hg hΓ hnonpos hdist in
/-- In global normal coordinates a metric closed ball about the anchor
is the continuous image of a Euclidean closed ball. -/
theorem constructed_properSpace : ProperSpace X := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  constructor
  intro b r
  let c := (B₀).chart (Sum.inr b)
  have N := normalAtlasData hs G₀ hg (symbols_two A hΓ) hdist b
  have hsource : c.source = univ := N.source
  have htarget : c.target = univ := N.target
  have hcenter : c.symm 0 = b := (G₀ b).center
  have hnorm (x : X) : ‖c x‖ = dist x b := by
    have h := N.radialDistance x
    change ‖c x‖ = dist (c.symm 0) x at h
    rw [hcenter,dist_comm] at h
    exact h
  have he : c.symm '' closedBall (0 : E) r = closedBall b r := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      have he := hnorm (c.symm v)
      rw [c.right_inv (by simp [htarget])] at he
      rw [mem_closedBall,← he]
      simpa only [mem_closedBall,dist_zero_right] using hv
    · intro hx
      refine ⟨c x,?_,c.left_inv (by simp [hsource])⟩
      rw [mem_closedBall,dist_zero_right,hnorm]
      exact hx
  rw [← he]
  exact (isCompact_closedBall _ _).image
    (continuous_iff_continuousOn_univ.mpr (htarget ▸ c.continuousOn_symm))

/-- Every finite tree has an actual output ball of radius
`a * exp (-K*R^2/2)` under closed radius-`a` leaf perturbations. -/
theorem constructed_tree_fixed_ball {o : X} {K R a : ℝ}
    (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) (closedBall o R) K)
    (ha : 0 < a) (T : InterpTree X) (hT : ∀ i, closedBall (T.leafLabel i) a ⊆ ball o R) :
    ball (T.value g₀) (a*Real.exp (-K*R^2/2)) ⊆ eval g₀ T '' closedBall T.leafLabel a := by
  letI : ProperSpace X := constructed_properSpace A hs hg hΓ hnonpos hdist
  let N := normalAtlasData hs G₀ hg (symbols_two A hΓ) hdist
  let hcenter := fun x => (G₀ x).center
  let hN := normalAtlas_nonpositive hs G₀ hg (symbols_two A hΓ) hnonpos
  have hcat : CatZeroVertexComparison g₀ := global_normal_atlas_cat_zero B₀ Sum.inr N hcenter hN
  have hc : LowerSquareComparison g₀ := by
    intro b x y p
    have hh := hcat b x y p
    unfold euclideanModelSq at hh
    unfold splitCost
    linarith only [hh]
  have hspeed : EndpointSpeed g₀ := global_normal_atlas_endpoint_speed B₀ Sum.inr N hcenter hN
  exact tree_fixed_ball hc hspeed ha
    (constructed_tree_imageBall_uniform A hs hg hΓ hnonpos hdist hK hsec) T hT

/-- Quantitative nesting of ordinary minimizing hulls. The curvature bound
is local to the enclosing ball and the conclusion concerns finite stages. -/
theorem constructed_nested_hulls {F W : Set X} {o : X} {K R a : ℝ}
    (hF : F.Nonempty) (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) (closedBall o R) K)
    (ha : 0 < a) (hW : ∀ x ∈ F, closedBall x a ⊆ W ∩ ball o R) :
    {y | infDist y (closure (hull (g₀).interp F)) < a*Real.exp (-K*R^2/2)} ⊆
      hull (g₀).interp W := by
  refine hull_closure_neighborhood_of_tree_balls hF ha
    (fun x hx z hz => (hW x hx hz).1) ?_
  intro T hT
  exact constructed_tree_fixed_ball A hs hg hΓ hnonpos hdist hK hsec ha T
    (fun i x hx => (hW _ (InterpolationTreeClipping.Tree.leafLabel_mem hT i) hx).2)

/-- The corresponding qualitative inclusion into the interior of the
larger ordinary hull, under the same quantitative hypotheses. -/
theorem constructed_hull_closure_subset_interior {F W : Set X} {o : X} {K R a : ℝ}
    (hF : F.Nonempty) (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) (closedBall o R) K)
    (ha : 0 < a) (hW : ∀ x ∈ F, closedBall x a ⊆ W ∩ ball o R) :
    closure (hull (g₀).interp F) ⊆ interior (hull (g₀).interp W) := by
  let S := {y | infDist y (closure (hull (g₀).interp F)) < a*Real.exp (-K*R^2/2)}
  have hS : IsOpen S := isOpen_lt (continuous_infDist_pt _) continuous_const
  have hsub : S ⊆ hull (g₀).interp W :=
    constructed_nested_hulls A hs hg hΓ hnonpos hdist hF hK hsec ha hW
  intro x hx
  apply interior_mono hsub
  rw [hS.interior_eq]
  have hne : (hull (g₀).interp F).Nonempty := by
    obtain ⟨y,hy⟩ := hF
    exact ⟨y,mem_iUnion.mpr ⟨0,hy⟩⟩
  change infDist x (closure (hull (g₀).interp F)) < a*Real.exp (-K*R^2/2)
  rw [infDist_closure, (mem_closure_iff_infDist_zero hne).1 hx]
  exact mul_pos ha (Real.exp_pos _)

end Constructed

end
end KKM.NestedHullsEndpoint

#print axioms KKM.NestedHullsEndpoint.ball_subset_image_of_local
#print axioms KKM.NestedHullsEndpoint.tree_fixed_ball
#print axioms KKM.NestedHullsEndpoint.hull_closure_neighborhood_of_tree_balls
#print axioms KKM.NestedHullsEndpoint.constructed_properSpace
#print axioms KKM.NestedHullsEndpoint.constructed_tree_fixed_ball
#print axioms KKM.NestedHullsEndpoint.constructed_nested_hulls
#print axioms KKM.NestedHullsEndpoint.constructed_hull_closure_subset_interior
