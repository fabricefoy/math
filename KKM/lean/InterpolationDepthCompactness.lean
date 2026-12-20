import InterpolationTriangleComparison

/-! Compactness of the closed hull from the finite-depth Hausdorff bound. -/

open Set Metric
open scoped unitInterval

namespace KKM.InterpolationTreeClipping

open HullStageDescent

variable {X : Type*} [MetricSpace X]

/-- The CAT(0) paired estimate and continuity along each segment imply joint
continuity in the endpoints and the interpolation parameter. -/
theorem continuous_interp {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) :
    Continuous (fun z : X × X × I => g.interp z.1 z.2.1 z.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  have hcurve : Continuous (fun t : I => g.interp q.1 q.2.1 t) :=
    continuousOn_iff_continuous_restrict.1 (g.continuousOn q.1 q.2.1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hcurve'⟩ := Metric.continuousAt_iff.1 (hcurve.continuousAt (x := q.2.2))
    (ε/2) (by positivity)
  refine ⟨min δ (ε/2),lt_min hδ (by positivity),?_⟩
  intro z hz
  rw [Prod.dist_eq,Prod.dist_eq] at hz
  have h₁ : dist z.1 q.1 ≤ ε/2 := (le_max_left _ _).trans
    (hz.le.trans (min_le_right _ _))
  have h₂ : dist z.2.1 q.2.1 ≤ ε/2 := ((le_max_left _ _).trans (le_max_right _ _)).trans
    (hz.le.trans (min_le_right _ _))
  have h₃ : dist z.2.2 q.2.2 < δ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
    (hz.trans_le (min_le_left _ _))
  have h₄ := paired_dist_le hc hs z.1 z.2.1 q.1 q.2.1 z.2.2
  have h₅ := add_le_add (mul_le_mul_of_nonneg_left h₁
    (sub_nonneg.mpr z.2.2.2.2)) (mul_le_mul_of_nonneg_left h₂ z.2.2.2.1)
  have h₆ := dist_triangle (g.interp z.1 z.2.1 z.2.2) (g.interp q.1 q.2.1 z.2.2)
    (g.interp q.1 q.2.1 q.2.2)
  have hpair : dist (g.interp z.1 z.2.1 z.2.2) (g.interp q.1 q.2.1 z.2.2) ≤ ε/2 :=
    h₄.trans (h₅.trans_eq (by ring))
  have hparam := hcurve' h₃
  change dist (g.interp q.1 q.2.1 z.2.2) (g.interp q.1 q.2.1 q.2.2) < ε/2 at hparam
  linarith only [hpair,hparam,h₆]

/-- Every finite interpolation stage on a compact set is compact. -/
theorem isCompact_interpolation_stage {g : Interpolation X} {S : Set X}
    (hcont : Continuous (fun z : X × X × I => g.interp z.1 z.2.1 z.2.2))
    (hS : IsCompact S) (n : ℕ) : IsCompact (stage g.interp S n) := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    let H := stage g.interp S n
    let F := fun z : X × X × I => g.interp z.1 z.2.1 z.2.2
    have he : stage g.interp S (n+1) = F '' (H ×ˢ (H ×ˢ (univ : Set I))) := by
      ext x
      constructor
      · rintro (hx | ⟨a,ha,b,hb,t,rfl⟩)
        · exact ⟨(x,x,0),⟨hx,hx,mem_univ _⟩,g.left x x⟩
        · exact ⟨(a,b,t),⟨ha,hb,mem_univ _⟩,rfl⟩
      · rintro ⟨⟨a,b,t⟩,⟨ha,hb,_⟩,rfl⟩
        exact Or.inr ⟨a,ha,b,hb,t,rfl⟩
    rw [he]
    exact (ih.prod (ih.prod isCompact_univ)).image hcont

/-- The diameter bound of the generators passes to the closed hull. Apply
invariance of a ball first about a generator, then about a closed-hull point. -/
theorem closure_hull_dist_le {g : Interpolation X} {S : Set X} {D : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ x ∈ closure (hull g.interp S), ∀ y ∈ closure (hull g.interp S), dist x y ≤ D := by
  have hball {p : X} (hS : S ⊆ closedBall p D) :
      closure (hull g.interp S) ⊆ closedBall p D :=
    closure_minimal (hull_minimal g.interp S hS
      (fun _ hx _ hy t => g.mem_closedBall hx hy t)) isClosed_closedBall
  intro x hx y hy
  apply hball _ hx
  intro z hz
  change dist z y ≤ D
  rw [dist_comm]
  exact hball (fun p hp => hD p hp z hz) hy

private theorem subset_stage {g : Interpolation X} {S : Set X} (n : ℕ) :
    S ⊆ stage g.interp S n :=
  stage_mono g.interp S (Nat.zero_le n)

private theorem stage_subset_closedHull {g : Interpolation X} {S : Set X} (n : ℕ) :
    stage g.interp S n ⊆ closure (hull g.interp S) :=
  (subset_iUnion _ n).trans subset_closure

/-- For a bounded generator set, the closed hull has the same diameter. -/
theorem diam_closed_interpolation_hull {g : Interpolation X} {S : Set X}
    (hS : Bornology.IsBounded S) :
    diam (closure (hull g.interp S)) = diam S := by
  have hD := closure_hull_dist_le (g := g) (fun _ hx _ hy => dist_le_diam_of_mem hS hx hy)
  exact le_antisymm (diam_le_of_forall_dist_le diam_nonneg hD)
    (diam_mono (stage_subset_closedHull (g := g) (S := S) 0) (isBounded_iff.2 ⟨diam S,hD⟩))

/-- The depth estimate with the diameter of the generators, including
diameter zero. The closed-hull compactness proof can use this bound uniformly. -/
theorem hausdorff_depth_bound_diam {g : Interpolation X} {K : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hS : Bornology.IsBounded S) {k : ℕ} (hk : 1 ≤ k) :
    hausdorffDist (stage g.interp S (Depth.schedule k)) (closure (hull g.interp S)) ≤
      min (diam S) (2*Depth.constant K (diam S)*diam S/Real.sqrt (k:ℝ)) := by
  have hD := closure_hull_dist_le (g := g) (fun _ hx _ hy => dist_le_diam_of_mem hS hx hy)
  by_cases hzero : diam S = 0
  · have he : stage g.interp S (Depth.schedule k) = closure (hull g.interp S) := by
      apply Subset.antisymm (stage_subset_closedHull _)
      rcases S.eq_empty_or_nonempty with rfl | ⟨o,ho⟩
      · have hempty : hull g.interp (∅ : Set X) ⊆ ∅ :=
          hull_minimal _ _ (Subset.rfl) (by intro _ h; exact h.elim)
        simpa only [Subset.antisymm hempty (empty_subset _),closure_empty] using
          (empty_subset (stage g.interp (∅ : Set X) (Depth.schedule k)))
      have hos := subset_stage (g := g) (Depth.schedule k) ho
      intro x hx
      have hd := hD x hx o (stage_subset_closedHull _ hos)
      rw [hzero] at hd
      exact (dist_le_zero.mp hd).symm ▸ hos
    simp [he,hzero]
  rcases S.eq_empty_or_nonempty with rfl | ⟨o,ho⟩
  · exact (hzero diam_empty).elim
  exact hausdorff_depth_bound_of_triangleComparison hK hcat hcbb hs
    (lt_of_le_of_ne diam_nonneg (Ne.symm hzero)) ⟨o,ho⟩ (mem_iUnion.2 ⟨0,ho⟩)
    (fun _ hx _ hy => hD _ (subset_closure hx) _ (subset_closure hy)) hk

private theorem exists_depth_error_lt (K D ε : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*Depth.constant K D*D/Real.sqrt (k:ℝ) < ε := by
  let B := 2*Depth.constant K D*D
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 16).trans
      (Depth.constant_ge hK))) hD
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((B/ε)^2))
  have hk₁ : (1:ℝ) < k := (le_max_left _ _).trans_lt hk
  refine ⟨k,by exact_mod_cast hk₁.le,?_⟩
  have hs : B/ε < Real.sqrt (k:ℝ) :=
    (Real.lt_sqrt (div_nonneg hB hε.le)).2 ((le_max_right _ _).trans_lt hk)
  apply (div_lt_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans hk₁))).2
  have h := (div_lt_iff₀ hε).1 hs
  simpa only [B,mul_comm ε] using h

/-- Compact generators have a compact closed convex hull in a complete
space satisfying the two vertex-to-side comparisons. -/
theorem isCompact_closed_interpolation_hull [CompleteSpace X]
    {g : Interpolation X} {K : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hS : IsCompact S) :
    IsCompact (closure (hull g.interp S)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨o,ho⟩
  · have hempty : hull g.interp (∅ : Set X) ⊆ ∅ :=
      hull_minimal _ _ (Subset.rfl) (by intro _ h; exact h.elim)
    rw [Subset.antisymm hempty (empty_subset _),closure_empty]
    exact isCompact_empty
  let Q := closure (hull g.interp S)
  have hb := hS.isBounded
  have hQ : Bornology.IsBounded Q :=
    isBounded_iff.2 ⟨diam S,closure_hull_dist_le
      (fun _ hx _ hy => dist_le_diam_of_mem hb hx hy)⟩
  have hcont := continuous_interp (squareComparison_of_triangleComparison hK hcat hcbb) hs
  apply isCompact_of_totallyBounded_isClosed _ isClosed_closure
  refine Metric.totallyBounded_iff.2 (fun ε hε => ?_)
  have hε₂ : 0 < ε/2 := by positivity
  obtain ⟨k,hk,herr⟩ := exists_depth_error_lt K (diam S) (ε/2) hK diam_nonneg hε₂
  let H := stage g.interp S (Depth.schedule k)
  have hH := isCompact_interpolation_stage hcont hS (Depth.schedule k)
  have hdist : hausdorffDist H Q < ε/2 :=
    (hausdorff_depth_bound_diam hK hcat hcbb hs hb hk).trans_lt
      ((min_le_right _ _).trans_lt herr)
  have hoH : o ∈ H := subset_stage _ ho
  have hfin := hausdorffEdist_ne_top_of_nonempty_of_bounded ⟨o,hoH⟩
    ⟨o,stage_subset_closedHull _ hoH⟩ hH.isBounded hQ
  obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.1 hH.totallyBounded (ε/2) hε₂
  refine ⟨T,hT,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hdist hfin
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.1 (hcover hy)
  have hd := dist_triangle z y x
  rw [dist_comm z y] at hd
  exact mem_iUnion₂.2 ⟨z,hz,by
    change dist x z < ε
    rw [dist_comm]
    linarith only [hd,hxy,(show dist y z < ε/2 from hzy)]⟩

/-- Every closed segment-closed set containing the generators contains the
closure of the ordinary hull. -/
theorem closed_interpolation_hull_minimal {g : Interpolation X} {S T : Set X}
    (hST : S ⊆ T) (hT : IsClosed T) (hconv : SegmentClosed g.interp T) :
    closure (hull g.interp S) ⊆ T :=
  closure_minimal (hull_minimal g.interp S hST hconv) hT

/-- The main depth estimate and compactness conclusion for the closed hull. -/
theorem depth_theorem [CompleteSpace X]
    {g : Interpolation X} {K : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hS : IsCompact S) :
    IsCompact (closure (hull g.interp S)) ∧
    SegmentClosed g.interp (closure (hull g.interp S)) ∧
    ∀ k : ℕ, 1 ≤ k →
      hausdorffDist (stage g.interp S (Depth.schedule k)) (closure (hull g.interp S)) ≤
        min (diam S) (2*Depth.constant K (diam S)*diam S/Real.sqrt (k:ℝ)) := by
  refine ⟨isCompact_closed_interpolation_hull hK hcat hcbb hs hS,?_,
    fun _ hk => hausdorff_depth_bound_diam hK hcat hcbb hs hS.isBounded hk⟩
  apply closure_hull_segmentClosed
  intro t
  exact (continuous_interp (squareComparison_of_triangleComparison hK hcat hcbb) hs).comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.isCompact_interpolation_stage
#print axioms KKM.InterpolationTreeClipping.diam_closed_interpolation_hull
#print axioms KKM.InterpolationTreeClipping.isCompact_closed_interpolation_hull
#print axioms KKM.InterpolationTreeClipping.depth_theorem
