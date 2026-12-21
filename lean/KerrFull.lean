import KerrStageTransfer

open Filter Set
open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength KKM.ShortGeodesicChart
  KKM.NormalChartLength KKM.AmbientChartDistance KKM.EinsteinRepeatedMinimizingHull
  KKM.CoordinateMetricJet KKM.CurvedNormalChart KKM.HullInterpolation
  KKM.TangentChord
open scoped Topology InnerProductSpace Matrix

namespace KerrAmbient

/-- The local chart isometry identifies the Kerr metric in the fixed
Carter-coordinate realization. -/
theorem kerr_pairing (q v w : X) :
    kerrLengthConnection.g (contactCoordinates q) (contactCoordinates v)
      (contactCoordinates w) = metricPairing metric q v w := by
  change metricPairing metric (contactCoordinates.symm (contactCoordinates q))
    (contactCoordinates.symm (contactCoordinates v)) (contactCoordinates.symm (contactCoordinates w)) = _
  simp

/-- Conditional on the ambient chart realizing the exterior Kerr metric,
the same normalized generators give the full ambient ordinary hull. -/
theorem kerr_ambient_ordinary {M ι : Type} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι Y M) (i : ι)
    (hm : A.metric i = kerrLengthConnection)
    (hp : contactCoordinates testPoint ∈ (A.chart i).target) :
    ∃ (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
      (η : ℝ), η ≠ 0 ∧
      metricPairing metric testPoint unitBase unitBase = 1 ∧
      metricPairing metric testPoint (unitApex η) (unitApex η) = 1 ∧
      metricPairing metric testPoint (unitApex η) unitBase = 0 ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let S := kerrUnitTriangle g r η
        let F := (A.chart i).symm ∘ contactCoordinates
        let H := EinsteinRepeatedAmbientHull.hull A (F '' S)
        let Q := closure (shortHull g S)
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧
        (∀ n, EinsteinRepeatedAmbientHull.stage A (F '' S) n =
          F '' HullStageDescent.stage (ShortChordOrdinaryTransfer.shortInterp g) S n) ∧
        closure H = F '' Q ∧
        ∃ q ∈ frontier Q, F q ∈ frontier (closure H) ∧ F q ∉ H ∧ Exterior q ∧
          (∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y → ∀ C : AffineChord A x y,
            C.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ F q) ∧
          ∃ n : X, dotProduct n n = 1 ∧
            metricPairing metric q (carter q *ᵥ n) (carter q *ᵥ n) = 1 ∧
            stationaryPair q (carter q *ᵥ n) < 0 ∧
            tangentCone Q q = {w | 0 ≤ metricPairing metric q (carter q *ᵥ n) w} := by
  obtain ⟨g, η, hη, hv, hw, hvw, _⟩ := kerr_normalized_ordinary_hull
  obtain ⟨η', hη', hgood⟩ := eventually_kerr_unit_hull_missing_contact g
  obtain ⟨hv', hw', hvw'⟩ := unit_generators η'
  refine ⟨g, η', hη', hv', hw', hvw', ?_⟩
  have hevent := eventually_ambient_kerr A i hm hp g
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hevent
  let W : Set X := (U ∩ V) ∩ contactCoordinates ⁻¹' (A.chart i).target
  have hW : W ∈ 𝓝 testPoint :=
    inter_mem (inter_mem hU hV) (contactCoordinates.continuous.continuousAt
      ((A.chart i).open_target.mem_nhds hp))
  filter_upwards [hgood, eventually_kerr_hull_subset g η' hW] with r hr hsub
  dsimp only at hr
  obtain ⟨hc, hi, hmin, q, hq, ho, hExt, hn, n, hn1, hsign, hcone⟩ := hr
  let S := kerrUnitTriangle g r η'
  let Q := closure (shortHull g S)
  let F := (A.chart i).symm ∘ contactCoordinates
  have hd : Q ⊆ contactCoordinates ⁻¹' (A.chart i).target := fun _ hx => (hsub hx).2
  have ha : ∀ a ∈ Q, ∀ b ∈ Q,
      ∃ C : AffineChord A (F a) (F b), C.Minimizing ∧
        EqOn C.pos (fun t => F (g.segment (a,b) t)) times ∧
        ∀ D : AffineChord A (F a) (F b), D.Minimizing → EqOn D.pos C.pos times := by
    intro a ha b hb
    exact (hUV (show (a,b) ∈ U ×ˢ V from ⟨(hsub ha).1.1, (hsub hb).1.2⟩)).2
  have hs : ∀ a ∈ Q, ∀ b ∈ Q, (a,b) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t ∈ Q := by
    apply closure_shortHull_segment g S
    intro a ha b hb
    obtain ⟨W, hdom, _⟩ := hmin a ha b hb
    exact hdom
  obtain ⟨hc', hi', hst, hcl, hf, hmiss, hno⟩ :=
    ambient_contact_transfer A i contactCoordinates.toHomeomorph g S hc hi hd hs ha hq ho hn
  refine ⟨hc', hi', hst, hcl, q, hq, hf, hmiss, hExt, hno, n, hn1, ?_, hsign, hcone⟩
  rw [← hcone] at *
  exact (carter_pairing hExt n n).trans hn1

/-- The stationary axis in the chart is the coordinate representative of
the Kerr stationary field. -/
theorem stationary_in_chart {M ι : Type} [TopologicalSpace M]
    (A : MetricAtlas ι Y M) (i : ι) (hm : A.metric i = kerrLengthConnection)
    (K : M → Y) (hK : ∀ y ∈ (A.chart i).target,
      K ((A.chart i).symm y) = contactCoordinates (axis 0))
    (q n : X) (hq : contactCoordinates q ∈ (A.chart i).target) :
    (A.metric i).g ((A.chart i) ((A.chart i).symm (contactCoordinates q)))
      (contactCoordinates (carter q *ᵥ n)) (K ((A.chart i).symm (contactCoordinates q))) =
      stationaryPair q (carter q *ᵥ n) := by
  rw [(A.chart i).right_inv hq, hK _ hq, hm, kerr_pairing]
  rfl

#print axioms kerr_ambient_ordinary
#print axioms stationary_in_chart
#print axioms ambient_contact_transfer
#print axioms eventually_ambient_kerr

end KerrAmbient
