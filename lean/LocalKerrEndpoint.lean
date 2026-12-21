import LocalKerr

open Filter Set
open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength KKM.ShortGeodesicChart
  KKM.NormalChartLength KKM.AmbientChartDistance KKM.EinsteinRepeatedMinimizingHull
  KKM.CoordinateMetricJet KKM.CurvedNormalChart KKM.HullInterpolation
open scoped Topology InnerProductSpace Matrix

namespace KerrAmbient

/-- The ambient comparison needs the Kerr metric and connection only as germs
at the marked point. -/
theorem eventually_ambient_kerr_local {M ι : Type} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι Y M) (i : ι)
    (hp : contactCoordinates testPoint ∈ (A.chart i).target)
    (hg : ∀ᶠ y in 𝓝 (contactCoordinates testPoint),
      (A.metric i).g y = kerrLengthConnection.g y)
    (hΓ : ∀ᶠ y in 𝓝 (contactCoordinates testPoint),
      (A.metric i).Γ y = kerrLengthConnection.Γ y)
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
  let p := contactCoordinates testPoint
  have hΓ' : ContDiffAt ℝ 2 (A.metric i).Γ p :=
    kerr_normal_data.1.congr_of_eventuallyEq (show (A.metric i).Γ =ᶠ[𝓝 p] kerrLengthConnection.Γ from hΓ)
  have hn : ∀ v : Y, (A.metric i).g p v v = ‖v‖ ^ 2 := by
    have he : (A.metric i).g p = kerrLengthConnection.g p := hg.self_of_nhds
    rw [he]
    exact fun v => (kerr_normal_data.2 v v).trans (real_inner_self_eq_norm_sq v)
  let j := Classical.choice (exists_christoffel_shortExponential
    (kerr_normal_data.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
  let j' := restrictExponential j hΓ
  have hj := eventually_ambient_chords (A := A) j' hΓ' hp hn
  have he : ∀ ab t, j'.segment ab t = j.segment ab t := fun ab t =>
    restrictExponential_segment j hΓ ab t
  let e := contactCoordinates.symm
  have hp' : e p ∈ setOf Exterior := by simpa [e, p] using test_exterior
  have pd : ∀ x ∈ setOf Exterior, (metric x).PosDef := fun _ hx => metric_posDef hx
  have dm : ∀ x ∈ setOf Exterior, ∀ a b, DifferentiableAt ℝ (fun y => metric y a b) x :=
    fun _ hx a b => (metric_smooth hx a b 1).differentiableAt (by norm_num)
  have hΓ₁ : ContDiffAt ℝ 1 (metricChristoffel metric) testPoint :=
    metricChristoffel_contDiffAt_succ (metric_posDef test_exterior)
      (fun a b => metric_smooth test_exterior a b _)
  have ho : IsOpen (setOf Exterior) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact exterior_near hx
  have ha := euclidean_short_segments_agree_in ho pd dm e hΓ₁ g j
  have hmap : Tendsto (fun ab : X × X => (contactCoordinates ab.1, contactCoordinates ab.2))
      (𝓝 (testPoint, testPoint)) (𝓝 (p,p)) :=
    ((contactCoordinates.continuous.comp continuous_fst).prodMk
      (contactCoordinates.continuous.comp continuous_snd)).continuousAt
  filter_upwards [hmap.eventually hj, ha] with ab h h'
  obtain ⟨_, _, C, hC, hpos, _, _, huniq⟩ := h
  refine ⟨h'.1, C, hC, ?_, huniq⟩
  intro t ht
  rw [hpos ht]
  change (A.chart i).symm (j'.segment (contactCoordinates ab.1, contactCoordinates ab.2) t) = _
  rw [he]
  have hh := h'.2.2 t ht
  have hh' : j.segment (contactCoordinates ab.1, contactCoordinates ab.2) t =
      contactCoordinates (g.segment ab t) := by
    simpa [e] using congrArg contactCoordinates hh
  rw [hh']

#print axioms eventually_ambient_kerr_local
end KerrAmbient
