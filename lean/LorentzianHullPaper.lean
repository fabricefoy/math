import CubicHullAffinePaper
import EinsteinThreeLightRays

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace KKM.LorentzianHullPaper

open GaussLemma ShortGeodesicChart HullInterpolation AffineHullTrapping ShortHullTrapping
open CovariantJacobi
open CubicHullAffinePaper PseudoRiemannianHullRigidity LorentzianSixPlane
open EinsteinThreeLightRays AffineProjectiveRigidity CoordinateCurvature

variable {ι E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E]
  [TopologicalSpace M] [T2Space M]

/-- Represent the local affine hull in the manifold by its image in the original chart. -/
noncomputable def affineHull (c : PartialHomeomorph M E)
    {Γ : Symbols E} {x : E} (g : ShortExponential (christoffelAcceleration Γ) x)
    (G : Set E) : Set M :=
  c.symm '' shortHull g G

omit [FiniteDimensional ℝ E] [CompleteSpace E] [InnerProductSpace ℝ E] [ProperSpace E] in
theorem chart_image_closure (c : PartialHomeomorph M E) {H : Set E}
    (hdom : closure H ⊆ c.target) (hc : IsCompact (closure H)) :
    closure (c.symm '' H) = c.symm '' closure H := by
  have hcont := c.continuousOn_symm.mono hdom
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn hcont).isClosed
  · rintro _ ⟨x,hx,rfl⟩
    exact ((hcont x hx).mono subset_closure).mem_closure hx (mapsTo_image _ _)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [InnerProductSpace ℝ E] [ProperSpace E] in
theorem chart_image_nonclosed (c : PartialHomeomorph M E) {H : Set E}
    (hdom : closure H ⊆ c.target) (hc : IsCompact (closure H))
    (hn : ¬ IsClosed H) : ¬ IsClosed (c.symm '' H) := by
  intro hclosed
  apply hn
  apply closure_subset_iff_isClosed.mp
  intro x hx
  have hmem : c.symm x ∈ closure (c.symm '' H) := by
    rw [chart_image_closure c hdom hc]
    exact mem_image_of_mem _ hx
  obtain ⟨y,hy,heq⟩ := hclosed.closure_eq ▸ hmem
  exact (c.symm.injOn (hdom (subset_closure hy)) (hdom hx) heq) ▸ hy

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem eventually_confined (c : PartialHomeomorph M E) {Γ : Symbols E} {x : E}
    (g : ShortExponential (christoffelAcceleration Γ) x)
    (hx : x ∈ c.target) (hΓ : ContDiffAt ℝ 1 Γ x) (a b : E)
    {U : Set M} (hU : U ∈ 𝓝 (c.symm x)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g ({x, g.endpoint (x,r • a), g.endpoint (x,r • b)} : Set E)
      closure H ⊆ c.target ∩ c.symm ⁻¹' U := by
  let N : Set E := c.target ∩ c.symm ⁻¹' U
  have hT := c.open_target.mem_nhds hx
  have hN : N ∈ 𝓝 x := inter_mem hT ((c.continuousOn_symm.continuousAt hT).eventually hU)
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨δ,hδ,htrap⟩ := exists_common_trapping_balls e g g hΓ hN
  obtain ⟨hB,hBN,_,hseg,_⟩ := htrap δ hδ le_rfl
  have endpoint_cont (v : E) : ContinuousAt (fun r : ℝ => g.endpoint (x,r • v)) 0 := by
    have h : ContinuousAt (fun r : ℝ => r • v) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have ht := (g.endpoint_velocity_deriv.continuousAt).comp_of_eq h (zero_smul ℝ v)
    exact ht
  have endpoint_near (v : E) :
      ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), g.endpoint (x,r • v) ∈ coordinateBall e x δ := by
    apply (endpoint_cont v).eventually
    simpa only [zero_smul,g.endpoint_at_rest] using hB
  filter_upwards [(nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (endpoint_near a),
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (endpoint_near b)] with r ha hb
  have hG : ({x,g.endpoint (x,r • a),g.endpoint (x,r • b)} : Set E) ⊆ coordinateBall e x δ :=
    insert_subset_iff.mpr ⟨mem_of_mem_nhds hB,insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩⟩
  exact (compact_closed_shortHull e g hG (fun ab h₁ h₂ =>
    ⟨(hseg ab h₁ h₂).1,fun t ht => ((hseg ab h₁ h₂).2.2 t ht).1⟩)).1.trans hBN

omit [FiniteDimensional ℝ E] in
private theorem eventually_manifold_conclusion (c : PartialHomeomorph M E)
    {Γ : Symbols E} {x : E} (g : ShortExponential (christoffelAcceleration Γ) x)
    (hx : x ∈ c.target) (hΓ : ContDiffAt ℝ 1 Γ x) (a b : E)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g ({x,g.endpoint (x,r • a),g.endpoint (x,r • b)} : Set E)
      IsCompact (closure H) ∧ ¬ IsClosed H) :
    ∀ U ∈ 𝓝 (c.symm x), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set E := {x,g.endpoint (x,r • a),g.endpoint (x,r • b)}
      let H := affineHull c g G
      closure H ⊆ U ∧ IsCompact (closure H) ∧ ¬ IsClosed H := by
  intro U hU
  filter_upwards [h,eventually_confined c g hx hΓ a b hU] with r hH hdom
  dsimp only [affineHull]
  have hT := hdom.trans inter_subset_left
  rw [chart_image_closure c hT hH.1]
  exact ⟨image_subset_iff.mpr (hdom.trans inter_subset_right),
    hH.1.image_of_continuousOn (c.continuousOn_symm.mono hT),
    chart_image_nonclosed c hT hH.1 hH.2⟩

/-- The six-plane obstruction for the Levi-Civita connection of a smooth
pseudo-Riemannian atlas at a point with a specified Lorentz frame. -/
theorem six_plane_hull (A : SmoothPseudoRiemannianAtlas ι E M)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, A.metric i (A.chart i p) (f a) (f b) = eta a b)
    (hcurv : ¬ ∃ s, SpaceFormAt (A.toPseudoMetricAtlas.metric i) (A.chart i p) s) :
    let m := A.toPseudoMetricAtlas.metric i
    let x := A.chart i p
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) x) (row : Fin 6),
      ∀ U ∈ 𝓝 p, ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set E := {x,g.endpoint (x,r • f (planeA row)),g.endpoint (x,r • f (planeB row))}
        let H := affineHull (A.chart i) g G
        closure H ⊆ U ∧ IsCompact (closure H) ∧ ¬ IsClosed H := by
  let c := A.chart i
  let x := c p
  let m := A.toPseudoMetricAtlas.metric i
  have hx := c.map_source hp
  have hN : m.domain ∈ 𝓝 x := c.open_target.mem_nhds hx
  have hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ m.Γ y :=
    Filter.eventually_of_mem hN (m.christoffel_smooth_of_nondegenerate c.open_target
      (A.regular i) (A.nondegenerate i))
  obtain ⟨g,j,h⟩ := eventually_nonclosed_hulls m x f hf hN
    ((A.regular i x hx).of_le (by decide)) hΓ hcurv
  refine ⟨g,j,?_⟩
  have hcenter : c.symm x = p := c.left_inv hp
  simpa only [hcenter] using eventually_manifold_conclusion c g hx
    (hΓ.self_of_nhds.of_le (by decide)) (f (planeA j)) (f (planeB j)) h

/-- The same pair of prescribed null representatives gives both the Weyl
witness and the nonclosed manifold hull at every sufficiently small scale. -/
theorem null_ray_hull (A : SmoothPseudoRiemannianAtlas ι E M)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, A.metric i (A.chart i p) (f a) (f b) = eta a b)
    (lam : ℝ)
    (he : ∀ a b, ricci (curvature (A.toPseudoMetricAtlas.metric i).Γ (A.chart i p)) a b =
      lam * A.metric i (A.chart i p) a b)
    (hW : ∃ a b u, einsteinWeyl (A.toPseudoMetricAtlas.metric i) (A.chart i p) lam a b u ≠ 0)
    (k : Fin 3 → V) (hNull : ∀ j, eta (k j) (k j) = 0) (hFuture : ∀ j, 0 < k j 0)
    (hDistinct : ∀ j l, j ≠ l → ∀ s : ℝ, k l ≠ s • k j) :
    let m := A.toPseudoMetricAtlas.metric i
    let x := A.chart i p
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) x) (j l : Fin 3), j < l ∧
      ∃ height : E →L[ℝ] ℝ,
        let a := f (k j)
        let b := f (k l)
        height a = 0 ∧ height b = 0 ∧
        (height (einsteinWeyl m x lam a b a) ≠ 0 ∨ height (einsteinWeyl m x lam a b b) ≠ 0) ∧
        ∀ U ∈ 𝓝 p, ∀ᶠ r : ℝ in 𝓝[>] 0,
          let G : Set E := {x,g.endpoint (x,r • a),g.endpoint (x,r • b)}
          let H := affineHull (A.chart i) g G
          closure H ⊆ U ∧ IsCompact (closure H) ∧ ¬ IsClosed H := by
  let c := A.chart i
  let x := c p
  let m := A.toPseudoMetricAtlas.metric i
  have hx := c.map_source hp
  have hN : m.domain ∈ 𝓝 x := c.open_target.mem_nhds hx
  have hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ m.Γ y :=
    Filter.eventually_of_mem hN (m.christoffel_smooth_of_nondegenerate c.open_target
      (A.regular i) (A.nondegenerate i))
  obtain ⟨g,j,l,hjl,height,ha,hb,hw,h⟩ :=
    eventually_nonclosed_light_ray_hulls_with_weyl m x f hf hN
      ((A.regular i x hx).of_le (by decide)) hΓ lam he hW k hNull hFuture hDistinct
  refine ⟨g,j,l,hjl,height,ha,hb,hw,?_⟩
  have hcenter : c.symm x = p := c.left_inv hp
  simpa only [hcenter] using eventually_manifold_conclusion c g hx
    (hΓ.self_of_nhds.of_le (by decide)) (f (k j)) (f (k l)) h

end KKM.LorentzianHullPaper

#print axioms KKM.LorentzianHullPaper.six_plane_hull
#print axioms KKM.LorentzianHullPaper.null_ray_hull
