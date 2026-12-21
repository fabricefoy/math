import CubicHullLocalTrap
import ProductCoordinateCurvature
import FrameRefinement

/-! Marked normal coordinates for the equal-curvature product contact. -/
open Set Filter
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.EqualProductMarked
open GaussLemma ManifoldLength EinsteinRepeatedAmbientHull
  CovariantJacobi CoordinateCurvature ParallelJacobi CubicHullSchur
  CubicHullCurvatureOverlap CubicHullArbitraryPoint CubicHullTheorem ProductHullContact ShortGeodesicChart
variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

/-- Transport the original factor frame to an already constructed normal
chart. Both the isometry and the Jacobi identity use the derivative of the
actual transition. -/
theorem frame_in_normal_chart (A : MetricAtlas ι E M)
    (i j : ι) (p : M) (hi : p ∈ (A.chart i).source) (hj : NormalAt A j p)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (F₀ : V ≃ₗ[ℝ] E)
    (hF₀ : ∀ x y, (A.metric i).g (A.chart i p) (F₀ x) (F₀ y) = pairing x y)
    {κ : ℝ}
    (hJ₀ : ∀ x y, curvatureOperator (A.metric i).Γ (A.chart i p) (F₀ x) (F₀ y) =
      F₀ (productJacobi κ x y)) :
    ∃ F : V ≃ₗ[ℝ] E,
      (∀ v, F v = fderiv ℝ (A.chart j ∘ (A.chart i).symm) (A.chart i p) (F₀ v)) ∧
      (∀ x y, ⟪F x,F y⟫_ℝ = pairing x y) ∧
      (∀ x y, curvatureOperator (A.metric j).Γ 0 (F x) (F y) = F (productJacobi κ x y)) := by
  let x := A.chart i p
  let q := A.chart j ∘ (A.chart i).symm
  let J := fderiv ℝ q x
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hi
  have hy : (A.chart i).symm x ∈ (A.chart j).source := by
    rw [(A.chart i).left_inv hi]
    exact hj.source
  have hq0 : q x = 0 := by
    change A.chart j ((A.chart i).symm (A.chart i p)) = 0
    rw [(A.chart i).left_inv hi, hj.center]
  have hm (a b : E) : ⟪J a,J b⟫_ℝ = (A.metric i).g x a b := by
    have h := A.overlap i j x hx hy a b
    change (A.metric j).g (q x) (J a) (J b) = _ at h
    rwa [hq0, hj.inner_at_center] at h
  have hJ : Function.Injective J := by
    intro a b hab
    have hz : J (a - b) = 0 := by rw [map_sub,hab,sub_self]
    by_contra hn
    have hp' := A.positive i x hx (a - b) (sub_ne_zero.mpr hn)
    rw [← hm,hz,inner_zero_left] at hp'
    exact (lt_irrefl _) hp'
  let L : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective J.toLinearMap
    ⟨hJ, LinearMap.injective_iff_surjective.mp hJ⟩
  let F := F₀.trans L
  have hF (v : V) : F v = J (F₀ v) := rfl
  refine ⟨F, hF, ?_, ?_⟩
  · intro a b
    rw [hF,hF,hm]
    exact hF₀ _ _
  · intro a b
    have hcurv := riemann_overlap A hx hy (hA i j x hx hy)
      ((hΓ i x hx).differentiableAt (by decide))
      ((hΓ j (q x) ((A.chart j).map_source hy)).differentiableAt (by decide))
      (F₀ b) (F₀ a) (F₀ a)
    change riemann (A.metric j).Γ (q x) (J (F₀ b)) (J (F₀ a)) (J (F₀ a)) =
      J (riemann (A.metric i).Γ x (F₀ b) (F₀ a) (F₀ a)) at hcurv
    rw [hq0,riemann_jacobi,riemann_jacobi,hJ₀] at hcurv
    simpa only [hF] using hcurv

private theorem endpoint_cast {Γ : E → E →L[ℝ] E →L[ℝ] E} {x y : E}
    (h : x = y) (g : ShortExponential (christoffelAcceleration Γ) x) (v : E) :
    (h ▸ g : ShortExponential (christoffelAcceleration Γ) y).endpoint (y,v) =
      g.endpoint (x,v) := by cases h; rfl

/-- The radial coordinate point in the normal chart is the original
chart's actual exponential endpoint. This is an equality of points of the
same manifold, on a neighborhood of zero in the original velocity. -/
theorem normal_point_eq_original_exp (A : MetricAtlas ι E M)
    (i j : ι) (p : M) (hi : p ∈ (A.chart i).source) (hj : NormalAt A j p)
    (hΓ : ContDiffAt ℝ 2 (A.metric j).Γ 0)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (A.chart i p))
    (gn : ShortExponential (christoffelAcceleration (A.metric j).Γ) 0) :
    let J := fderiv ℝ (A.chart j ∘ (A.chart i).symm) (A.chart i p)
    ∀ᶠ v : E in 𝓝 0,
      (A.chart j).symm (J v) =
        (A.chart i).symm (g.endpoint (A.chart i p,v)) := by
  let x := A.chart i p
  let J := fderiv ℝ (A.chart j ∘ (A.chart i).symm) x
  let gn' : ShortExponential (christoffelAcceleration (A.metric j).Γ) (A.chart j p) :=
    hj.center.symm ▸ gn
  have hc (v : E) : gn'.endpoint (A.chart j p,v) = gn.endpoint (0,v) :=
    endpoint_cast hj.center.symm gn v
  have ht := endpoint_chart_change A i j p hi hj.source (hj.center.symm ▸ hΓ) g gn'
  have hJ : Tendsto (fun v : E => J v) (𝓝 0) (𝓝 0) := by
    simpa using J.continuous.continuousAt.tendsto (x := (0:E))
  have hn := eventually_normal_radial_endpoint gn hΓ hj.zero_connection hj.radial
  have hn' : ∀ᶠ v : E in 𝓝 0, gn.endpoint (0,J v) = J v := by
    filter_upwards [hJ.eventually hn] with v hv
    simpa only [ShortExponential.endpoint,one_smul] using congrArg Prod.fst (hv.2 1 (by simp))
  have hg : Tendsto (fun v : E => g.endpoint (x,v)) (𝓝 0) (𝓝 x) := by
    simpa only [g.endpoint_at_rest] using g.endpoint_velocity_deriv.continuousAt.tendsto
  have hf : Tendsto (fun v : E => (A.chart i).symm (g.endpoint (x,v))) (𝓝 0) (𝓝 p) := by
    have h := ((A.chart i).continuousOn_symm.continuousAt
      ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))).tendsto.comp hg
    simpa only [Function.comp_def,x,(A.chart i).left_inv hi] using h
  filter_upwards [ht,hn',hf.eventually ((A.chart j).open_source.mem_nhds hj.source)]
    with v hv hn'v hpv
  change A.chart j ((A.chart i).symm (g.endpoint (x,v))) =
    gn'.endpoint (A.chart j p,J v) at hv
  rw [hc,hn'v] at hv
  change (A.chart j).symm (J v) = _
  rw [← hv,(A.chart j).left_inv hpv]

/-- A marked product frame in a genuine normalized exponential chart of a
refinement of the given smooth metric atlas. The curvature assumption is
at the original marked point and in its original factor frame. -/
theorem exists_marked_product_frame (D : SmoothRiemannianAtlas ι E M)
    (i : ι) (p : M) (hi : p ∈ (D.chart i).source)
    (F₀ : V ≃ₗ[ℝ] E)
    (hF₀ : ∀ x y, (D.toMetricAtlas.metric i).g (D.chart i p) (F₀ x) (F₀ y) = pairing x y)
    {κ : ℝ}
    (hJ₀ : ∀ x y, curvatureOperator (D.toMetricAtlas.metric i).Γ (D.chart i p)
      (F₀ x) (F₀ y) = F₀ (productJacobi κ x y)) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_R : AtlasRefinement D.toMetricAtlas B)
      (j : ι ⊕ M) (F : V ≃ₗ[ℝ] E),
      NormalAt B j p ∧
      (∀ v, F v = fderiv ℝ (B.chart j ∘ (D.chart i).symm) (D.chart i p) (F₀ v)) ∧
      (∀ x y, ⟪F x,F y⟫_ℝ = pairing x y) ∧
      (∀ x y, curvatureOperator (B.metric j).Γ 0 (F x) (F y) = F (productJacobi κ x y)) ∧
      ContDiffAt ℝ 2 (B.metric j).Γ 0 ∧ ContinuousOn (B.metric j).Γ (B.metric j).domain ∧
      (∀ᶠ x in 𝓝 (0 : E), (B.metric j).domain ∈ 𝓝 x ∧ ContDiffAt ℝ 2 (B.metric j).g x) := by
  let A := D.toMetricAtlas
  have hg (i : ι) (x : E) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).g x :=
    (D.g_smooth i x hx).of_le (by decide)
  have hc (i : ι) (x : E) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ ∞ (A.metric i).Γ x :=
    CubicHullLocalTrap.smooth_atlas_connection D i x hx
  have ht (i j : ι) (x : E) (hx : x ∈ (A.chart i).target)
      (hy : (A.chart i).symm x ∈ (A.chart j).source) :
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x :=
    (D.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B,R,hN,hΓ,hgB,hB⟩ := CubicHullSchur.exists_normal_atlas A hg hc ht
  obtain ⟨j,hj⟩ := hN p
  have hi' : p ∈ (B.chart (R.oldIndex i)).source := by rw [R.chart_eq]; exact hi
  have hf' (x y : V) : (B.metric (R.oldIndex i)).g (B.chart (R.oldIndex i) p) (F₀ x) (F₀ y) =
      pairing x y := by rw [R.metric_eq,R.chart_eq]; exact hF₀ x y
  have hj' (x y : V) : curvatureOperator (B.metric (R.oldIndex i)).Γ
      (B.chart (R.oldIndex i) p) (F₀ x) (F₀ y) = F₀ (productJacobi κ x y) := by
    rw [R.metric_eq,R.chart_eq]
    exact hJ₀ x y
  obtain ⟨F,hF,hmet,hcurv⟩ := frame_in_normal_chart B (R.oldIndex i) j p hi' hj hB hΓ F₀ hf' hj'
  have h0 : (0 : E) ∈ (B.chart j).target := hj.center ▸ (B.chart j).map_source hj.source
  refine ⟨B,R,j,F,hj,?_,hmet,hcurv,hΓ j 0 h0,?_,?_⟩
  · simpa only [R.chart_eq] using hF
  · intro x hx
    exact (hΓ j x (B.domain j ▸ hx)).continuousAt.continuousWithinAt
  · filter_upwards [(B.chart j).open_target.mem_nhds h0] with x hx
    exact ⟨by rw [B.domain]; exact (B.chart j).open_target.mem_nhds hx, hgB j x hx⟩

private theorem exists_exp_transport {Γ Λ : E → E →L[ℝ] E →L[ℝ] E} {x y : E}
    (h : Γ = Λ) (hx : x = y)
    (g : ShortExponential (christoffelAcceleration Γ) x) :
    ∃ k : ShortExponential (christoffelAcceleration Λ) y,
      ∀ v, k.endpoint (y,v) = g.endpoint (x,v) := by
  subst Λ
  subst y
  exact ⟨g, fun _ => rfl⟩

/-- The product contact in a normalized chart, expressed using the actual
original-atlas hull and original-atlas exponential endpoints. -/
theorem contact_in_refinement {ι' : Type*} (A : MetricAtlas ι E M)
    (B : MetricAtlas ι' E M) (R : AtlasRefinement A B)
    (i : ι) (j : ι') (p : M) (hi : p ∈ (A.chart i).source) (hj : NormalAt B j p)
    (F₀ F : V ≃ₗ[ℝ] E)
    (hF : ∀ v, F v = fderiv ℝ (B.chart j ∘ (A.chart i).symm) (A.chart i p) (F₀ v))
    (hmet : ∀ x y, ⟪F x,F y⟫_ℝ = pairing x y) {κ : ℝ} (hk : κ ≠ 0)
    (hJ : ∀ x y, curvatureOperator (B.metric j).Γ 0 (F x) (F y) = F (productJacobi κ x y))
    (hΓ : ContDiffAt ℝ 2 (B.metric j).Γ 0)
    (hΓon : ContinuousOn (B.metric j).Γ (B.metric j).domain)
    (hmetric : ∀ᶠ x in 𝓝 (0 : E), (B.metric j).domain ∈ 𝓝 x ∧ ContDiffAt ℝ 2 (B.metric j).g x)
    (g₀ : ShortExponential (christoffelAcceleration (A.metric i).Γ) (A.chart i p))
    (gn : ShortExponential (christoffelAcceleration (B.metric j).Γ) 0) :
    let u := F (plane 1 0)
    let v := F (plane 0 1)
    let n := F (normal 1 1)
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := KKM.MaximizingHullContact.corner gn r u v
      let H := hull A ({p,
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 1 0))),
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 0 1)))} : Set M)
      let Q := closure (KKM.HullInterpolation.shortHull gn S)
      let y := KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor gn r u v)
      (B.chart j).symm '' S = ({p,
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 1 0))),
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 0 1)))} : Set M) ∧
      hull B ((B.chart j).symm '' S) = H ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
      ∀ q ∈ Q, IsMaxOn (KKM.MaximizingHullContact.objective u v (M₀ • n) y r A₀) Q q →
        (B.chart j).symm q ∈ closure H ∧ (B.chart j).symm q ∉ H ∧
        ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d → ∀ C : AffineChord A b d,
          C.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ (B.chart j).symm q := by
  let u := F (plane 1 0)
  let v := F (plane 0 1)
  let n := F (normal 1 1)
  have hi' : p ∈ (B.chart (R.oldIndex i)).source := by rw [R.chart_eq]; exact hi
  have hΓ' : (A.metric i).Γ = (B.metric (R.oldIndex i)).Γ := by rw [R.metric_eq]
  have hx' : A.chart i p = B.chart (R.oldIndex i) p := by rw [R.chart_eq]
  obtain ⟨g₁,hg₁⟩ := exists_exp_transport hΓ' hx' g₀
  have hpoint := normal_point_eq_original_exp B (R.oldIndex i) j p hi' hj hΓ g₁ gn
  have hrad := eventually_normal_radial_endpoint gn hΓ hj.zero_connection hj.radial
  have ht (w : V) : Tendsto (fun r : ℝ => r • F₀ w) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => r • F₀ w) := continuous_id.smul continuous_const
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht' (w : V) : Tendsto (fun r : ℝ => r • F w) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => r • F w) := continuous_id.smul continuous_const
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have he (w : V) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (B.chart j).symm (gn.endpoint (0,r • F w)) =
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ w)) := by
    filter_upwards [(ht w).eventually hpoint, (ht' w).eventually hrad] with r hr hr'
    have hr'' : gn.endpoint (0,r • F w) = r • F w := by
      simpa only [ShortExponential.endpoint,one_smul] using congrArg Prod.fst (hr'.2 1 (by simp))
    have hfr : fderiv ℝ (B.chart j ∘ (B.chart (R.oldIndex i)).symm)
        (B.chart (R.oldIndex i) p) (r • F₀ w) = r • F w := by
      have hf' : F w = (fderiv ℝ (B.chart j ∘ (B.chart (R.oldIndex i)).symm)
          (B.chart (R.oldIndex i) p)) (F₀ w) := by rw [R.chart_eq]; exact hF w
      rw [map_smul, ← hf']
    change (B.chart j).symm
      (fderiv ℝ (B.chart j ∘ (B.chart (R.oldIndex i)).symm)
        (B.chart (R.oldIndex i) p) (r • F₀ w)) =
        (B.chart (R.oldIndex i)).symm
          (g₁.endpoint (B.chart (R.oldIndex i) p,r • F₀ w)) at hr
    rw [hfr,hg₁,R.chart_eq] at hr
    rw [hr'',hr]
  obtain ⟨m,hm,a,ha,hh⟩ := CubicHullLocalTrap.equal_product_ordinary_extreme_corner
    B j gn hΓ hΓon hmetric hj.inner_at_center F hmet hk hJ
  refine ⟨m,hm,a,ha,?_⟩
  filter_upwards [hh,he (plane 1 0),he (plane 0 1)] with r hr h1 h2
  have hs : (B.chart j).symm ''
      KKM.MaximizingHullContact.corner gn r u v = ({p,
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 1 0))),
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 0 1)))} : Set M) := by
    have hzero : (B.chart j).symm (0 : E) = p := by
      rw [← hj.center, (B.chart j).left_inv hj.source]
    simp only [KKM.MaximizingHullContact.corner, Set.image_insert_eq, Set.image_singleton]
    dsimp only [u,v]
    rw [hzero,h1,h2]
  have hhull : hull B ((B.chart j).symm '' KKM.MaximizingHullContact.corner gn r u v) =
      hull A ({p,
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 1 0))),
        (A.chart i).symm (g₀.endpoint (A.chart i p,r • F₀ (plane 0 1)))} : Set M) := by
    rw [hs, ← R.hull_eq]
  change IsCompact (closure (hull B ((B.chart j).symm ''
    KKM.MaximizingHullContact.corner gn r u v))) ∧ _ at hr
  exact ⟨hs,hhull,hhull ▸ hr.1,hhull ▸ hr.2.1,fun q hq hmax => by
    obtain ⟨hc,hn,hext⟩ := hr.2.2 q hq hmax
    refine ⟨hhull ▸ hc,hhull ▸ hn,?_⟩
    intro b hb d hd hbd C hC t ht
    -- Compare the two ambient minimizing-chord predicates by refinement.
    obtain ⟨C',hC',hpos,_⟩ := (R.minimizing_iff C.pos C.length).mp ⟨C,hC,rfl,rfl⟩
    have hext' := hext b (hhull.symm ▸ hb) d (hhull.symm ▸ hd) hbd
    -- Transporting an A chord in the other direction requires its B representative.
    intro heq
    exact hext' C' hC' t ht (by rw [hpos]; exact heq)⟩

private theorem factor_polynomial (κ : ℝ) (x y : ℝ × ℝ) :
    (productJacobi κ (x,x) (y,y)).1 =
      κ • ((x.1*x.1 + x.2*x.2) • y - (y.1*x.1 + y.2*x.2) • x) := by
  change (-(κ * (x.1*y.2-x.2*y.1)) * x.2, κ * (x.1*y.2-x.2*y.1) * x.1) = _
  apply Prod.ext <;> dsimp <;> ring

private theorem factor_polynomial_snd (κ : ℝ) (x y : ℝ × ℝ) :
    (productJacobi κ (x,x) (y,y)).2 =
      κ • ((x.1*x.1 + x.2*x.2) • y - (y.1*x.1 + y.2*x.2) • x) :=
  factor_polynomial κ x y

/-- The Jacobi operator of a locally split metric in orthonormal factor
frames. The two space-form identities concern the actual factor connections
at the marked point. The product connection and curvature are derived from
the metric split, not postulated. -/
theorem product_jacobi_of_factor_metrics
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : GaussLemma.MetricConnection (X × Y)) (m₁ : GaussLemma.MetricConnection X)
    (m₂ : GaussLemma.MetricConnection Y) (p : X × Y)
    (hdom : ∀ᶠ z in 𝓝 p, z ∈ m.domain ∧ z.1 ∈ m₁.domain ∧ z.2 ∈ m₂.domain)
    (hpos : ∀ z ∈ m.domain, ∀ v ≠ 0, 0 < m.g z v v)
    (hg : ∀ᶠ z in 𝓝 p, ∀ u v, m.g z u v = m₁.g z.1 u.1 v.1 + m₂.g z.2 u.2 v.2)
    (hm : DifferentiableAt ℝ m.Γ p) (hm₁ : DifferentiableAt ℝ m₁.Γ p.1)
    (hm₂ : DifferentiableAt ℝ m₂.Γ p.2)
    (F₁ : (ℝ × ℝ) ≃ₗ[ℝ] X) (F₂ : (ℝ × ℝ) ≃ₗ[ℝ] Y) {κ : ℝ}
    (hf₁ : ∀ x y, m₁.g p.1 (F₁ x) (F₁ y) = x.1*y.1 + x.2*y.2)
    (hf₂ : ∀ x y, m₂.g p.2 (F₂ x) (F₂ y) = x.1*y.1 + x.2*y.2)
    (hr₁ : ∀ u v w, riemann m₁.Γ p.1 u v w =
      κ • (m₁.g p.1 v w • u - m₁.g p.1 u w • v))
    (hr₂ : ∀ u v w, riemann m₂.Γ p.2 u v w =
      κ • (m₂.g p.2 v w • u - m₂.g p.2 u w • v)) :
    ∀ x y : V, curvatureOperator m.Γ p ((F₁.prodCongr F₂) x) ((F₁.prodCongr F₂) y) =
      (F₁.prodCongr F₂) (productJacobi κ x y) := by
  intro x y
  rw [← riemann_jacobi, riemann_of_product_metric m m₁ m₂ p hdom hpos hg hm hm₁ hm₂]
  change (riemann m₁.Γ p.1 (F₁ y.1) (F₁ x.1) (F₁ x.1),
    riemann m₂.Γ p.2 (F₂ y.2) (F₂ x.2) (F₂ x.2)) = _
  rw [hr₁,hr₂,hf₁,hf₁,hf₂,hf₂]
  have h₁ := factor_polynomial κ x.1 y.1
  have h₂ := factor_polynomial_snd κ x.2 y.2
  apply Prod.ext
  · change _ = F₁ (productJacobi κ (x.1,x.1) (y.1,y.1)).1
    rw [h₁]
    simp only [map_smul, map_sub]
  · change _ = F₂ (productJacobi κ (x.2,x.2) (y.2,y.2)).2
    rw [h₂]
    simp only [map_smul, map_sub]

#print axioms frame_in_normal_chart
#print axioms normal_point_eq_original_exp
#print axioms exists_marked_product_frame
#print axioms contact_in_refinement
#print axioms product_jacobi_of_factor_metrics
end KKM.EqualProductMarked
