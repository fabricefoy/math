import KerrOrdinaryHull
import AmbientOrdinaryTransfer

open Filter Set
open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength KKM.ShortGeodesicChart
  KKM.NormalChartLength KKM.AmbientChartDistance KKM.EinsteinRepeatedMinimizingHull
  KKM.CoordinateMetricJet KKM.CurvedNormalChart KKM.HullInterpolation
open scoped Topology InnerProductSpace ContDiff Matrix

namespace KerrAmbient

abbrev Y := EuclideanSpace ℝ (Fin 4)
noncomputable def ec : X ≃L[ℝ] Y := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

theorem dot_ec (x y : X) : dotProduct x y = ⟪ec x, ec y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct x y = dotProduct y (star x)
  rw [star_trivial, dotProduct_comm]

theorem inner_at_test (u v : Y) :
    metricPairing metric (contactCoordinates.symm (contactCoordinates testPoint))
      (contactCoordinates.symm u) (contactCoordinates.symm v) = ⟪u,v⟫_ℝ := by
  have he (w : Y) : contactCoordinates.symm w = carter testPoint *ᵥ ec.symm w := rfl
  rw [contactCoordinates.symm_apply_apply, he, he, carter_pairing test_exterior,
    dot_ec, ec.apply_symm_apply, ec.apply_symm_apply]

theorem kerr_normal_data :
    ContDiffAt ℝ 2 kerrLengthConnection.Γ (contactCoordinates testPoint) ∧
      (∀ v w : Y, kerrLengthConnection.g (contactCoordinates testPoint) v w = ⟪v,w⟫_ℝ) := by
  let e := contactCoordinates.symm
  let p := contactCoordinates testPoint
  have hp : e p ∈ setOf Exterior := by simpa [e, p] using test_exterior
  let pd : ∀ x ∈ setOf Exterior, (metric x).PosDef := fun _ hx => metric_posDef hx
  let dm : ∀ x ∈ setOf Exterior, ∀ i j, DifferentiableAt ℝ (fun y => metric y i j) x :=
    fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num)
  have h₃ : ∀ i j, ContDiffAt ℝ 3 (fun x => metric x i j) (e p) :=
    fun i j => metric_smooth hp i j 3
  have hi : ∀ u v, metricPairing metric (e p) (e u) (e v) = ⟪u,v⟫_ℝ := inner_at_test
  obtain ⟨hΓ, _, _, _, hI⟩ :=
    euclideanCoordinateConnectionIn_normal_hypotheses
      (show IsOpen (setOf Exterior) from by
        apply isOpen_iff_mem_nhds.mpr
        intro x hx
        exact exterior_near hx) pd dm e hp h₃ hi
  exact ⟨hΓ, hI⟩

/-- In any ambient atlas realizing the Kerr coordinate metric, all sufficiently
nearby endpoint pairs have exactly the Kerr short chord as their unique
ambient minimizer. The trapping argument in eventually_ambient_chords
compares against every piecewise ambient path. -/
theorem eventually_ambient_kerr {M ι : Type} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι Y M) (i : ι)
    (hm : A.metric i = kerrLengthConnection)
    (hp : contactCoordinates testPoint ∈ (A.chart i).target)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∀ᶠ ab : X × X in 𝓝 (testPoint, testPoint),
      (ab.1, ab.2) ∈ g.segmentDomain ∧
      ∃ C : AffineChord A ((A.chart i).symm (contactCoordinates ab.1))
          ((A.chart i).symm (contactCoordinates ab.2)),
        C.Minimizing ∧
        EqOn C.pos (fun t => (A.chart i).symm (contactCoordinates (g.segment ab t))) times ∧
        ∀ D : AffineChord A ((A.chart i).symm (contactCoordinates ab.1))
            ((A.chart i).symm (contactCoordinates ab.2)),
          D.Minimizing → EqOn D.pos C.pos times := by
  have hΓ : ContDiffAt ℝ 2 (A.metric i).Γ (contactCoordinates testPoint) :=
    hm ▸ kerr_normal_data.1
  have hn : ∀ v : Y, (A.metric i).g (contactCoordinates testPoint) v v = ‖v‖ ^ 2 := by
    rw [hm]
    exact fun v => (kerr_normal_data.2 v v).trans (real_inner_self_eq_norm_sq v)
  let j := Classical.choice (exists_christoffel_shortExponential
    (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
  have hj := eventually_ambient_chords (A := A) j hΓ hp hn
  have hmap : Tendsto (fun ab : X × X => (contactCoordinates ab.1, contactCoordinates ab.2))
      (𝓝 (testPoint, testPoint)) (𝓝 (contactCoordinates testPoint, contactCoordinates testPoint)) :=
    ((contactCoordinates.continuous.comp continuous_fst).prodMk
      (contactCoordinates.continuous.comp continuous_snd)).continuousAt
  filter_upwards [hmap.eventually hj, eventually_kerr_segment_minimizes g] with ab hab hk
  obtain ⟨W, hdom, _, _, huniq⟩ := hk
  obtain ⟨_, _, C, hC, hpos, ⟨J, hJ, hCJ⟩, _, hD⟩ := hab
  let V : ChartCurve kerrLengthConnection.domain
      (contactCoordinates ab.1) (contactCoordinates ab.2) :=
    { J with mem := fun t ht => hm ▸ J.mem ht }
  have hV : EqOn (fun t => contactCoordinates.symm (V.pos t)) (g.segment ab) (Icc 0 1) :=
    huniq V (by
      intro t ht
      simpa only [V, ← hm] using hJ.2 t ht) (by
      change J.length kerrLengthConnection.g = _
      rw [← hm]
      exact hJ.1)
  refine ⟨hdom, C, hC, ?_, hD⟩
  intro t ht
  rw [hCJ ht]
  change (A.chart i).symm (J.pos t) = _
  have he : J.pos t = contactCoordinates (g.segment ab t) := by
    rw [← hV ht]
    exact (contactCoordinates.apply_symm_apply _).symm
  rw [he]

set_option maxHeartbeats 30000

/-- Finite short joins remain in a trapped closed coordinate ball. -/
theorem shortHull_subset_of_trap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : E × E → E} {p : E} (g : ShortExponential D p) (e : E ≃L[ℝ] F)
    (δ : ℝ) (S : Set E)
    (hs : S ⊆ ShortHullTrapping.coordinateBall e p δ)
    (ht : ∀ ab : E × E, ab.1 ∈ ShortHullTrapping.coordinateBall e p δ →
      ab.2 ∈ ShortHullTrapping.coordinateBall e p δ →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        g.segment ab t ∈ ShortHullTrapping.coordinateBall e p δ) :
    closure (shortHull g S) ⊆ ShortHullTrapping.coordinateBall e p δ := by
  classical
  let B := ShortHullTrapping.coordinateBall e p δ
  have hstage : ∀ n, HullStageDescent.stage (ShortChordOrdinaryTransfer.shortInterp g) S n ⊆ B := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      rintro x (hx | ⟨a, ha, b, hb, t, he⟩)
      · exact ih hx
      · have hh := ht (a,b) (ih ha) (ih hb)
        change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) = x at he
        rw [if_pos hh.1] at he
        exact he ▸ hh.2 _ t.property
  apply closure_minimal _ (ShortHullTrapping.coordinateBall_closed e p δ)
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact hstage n hn

set_option maxHeartbeats 30000

theorem christoffel_regular : ContDiffAt ℝ 1 (metricChristoffel metric) testPoint :=
  metricChristoffel_contDiffAt_succ (metric_posDef test_exterior)
    (fun i j => metric_smooth test_exterior i j _)

set_option maxHeartbeats 100000

/-- Shrinking generators have shrinking short hulls, in the topology of
any fixed linear coordinate realization. -/
theorem eventually_shortHull_subset {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (e : E ≃L[ℝ] F)
    (hΓ : ContinuousAt Γ p) (S : ℝ → Set E)
    (hS : ∀ δ > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      S r ⊆ ShortHullTrapping.coordinateBall e p δ)
    {U : Set E} (hU : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closure (shortHull g (S r)) ⊆ U := by
  classical
  obtain ⟨R, hR, htrap⟩ := ShortHullTrapping.exists_coordinateBalls_trapping e g hΓ
  have hU' : {y : F | e.symm y ∈ U} ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt (by simpa using hU)
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hU'
  let δ := min R (d / 2)
  have hδ : 0 < δ := lt_min hR (half_pos hd)
  have hδU : ShortHullTrapping.coordinateBall e p δ ⊆ U := by
    intro x hx
    have hx' : dist (e x) (e p) ≤ δ := hx
    have hh := hsub (show e x ∈ Metric.ball (e p) d from
      hx'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd)))
    simpa using hh
  filter_upwards [hS δ hδ] with r hr
  exact (shortHull_subset_of_trap g e δ (S r) hr
    (fun ab ha hb => htrap δ (min_le_left _ _) ab ha hb)).trans hδU

set_option maxHeartbeats 30000

theorem eventually_endpoint_in_coordinateBall {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : E × E → E} {p : E} (g : ShortExponential D p) (e : E ≃L[ℝ] F)
    (v : E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), g.endpoint (p, r • v) ∈ ShortHullTrapping.coordinateBall e p δ := by
  have hh : ContinuousAt (fun r : ℝ => (p, r • v)) 0 := by fun_prop
  have he : ContinuousAt g.endpoint (p, (0 : E)) := g.endpoint_strict.continuousAt
  have hc : ContinuousAt (fun r : ℝ => g.endpoint (p, r • v)) 0 := by
    simpa only [Function.comp_def] using he.comp_of_eq hh (by simp)
  have hn : ShortHullTrapping.coordinateBall e p δ ∈ 𝓝 p :=
    e.continuous.continuousAt (Metric.closedBall_mem_nhds _ hδ)
  have hr : g.endpoint (p, (0 : ℝ) • v) = p := by simpa using g.endpoint_at_rest
  exact nhdsWithin_le_nhds (hc.tendsto.eventually (hr.symm ▸ hn))

theorem eventually_kerr_generators
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (η δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      kerrUnitTriangle g r η ⊆ ShortHullTrapping.coordinateBall contactCoordinates testPoint δ := by
  classical
  filter_upwards [eventually_endpoint_in_coordinateBall g contactCoordinates (-unitBase) hδ,
    eventually_endpoint_in_coordinateBall g contactCoordinates unitBase hδ,
    eventually_endpoint_in_coordinateBall g contactCoordinates (unitApex η) hδ] with r h₁ h₂ h₃
  change {g.endpoint (testPoint, (-r) • unitBase), g.endpoint (testPoint, r • unitBase),
    g.endpoint (testPoint, r • unitApex η)} ⊆ _
  rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
  exact ⟨by simpa only [smul_neg, neg_smul] using h₁, h₂, h₃⟩

theorem eventually_kerr_hull_subset
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (η : ℝ) {U : Set X} (hU : U ∈ 𝓝 testPoint) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, closure (shortHull g (kerrUnitTriangle g r η)) ⊆ U := by
  exact eventually_shortHull_subset (Γ := metricChristoffel metric) (p := testPoint)
    g contactCoordinates christoffel_regular.continuousAt _
    (fun δ hδ => eventually_kerr_generators g η δ hδ) hU

end KerrAmbient
