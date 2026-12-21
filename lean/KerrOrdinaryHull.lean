import KerrHull
import ShortChordOrdinaryTransfer

open Filter Set
open scoped Topology InnerProductSpace Matrix

namespace KKM.Kerr

open ShortGeodesicChart HullInterpolation EinsteinRepeatedMinimizingHull
  ShortChordOrdinaryTransfer CoordinateMetricJet NormalChartLength TangentChord

noncomputable def kerrUnitTriangle
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (r η : ℝ) : Set X :=
  {g.endpoint (testPoint, (-r) • unitBase), g.endpoint (testPoint, r • unitBase),
    g.endpoint (testPoint, r • unitApex η)}

private theorem kerr_ordinary_agreement
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (S : Set X)
    (h : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      IsKerrMinimizingSegment g (a,b)) :
    ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      (a,b) ∈ g.segmentDomain ∧
      (∃ C : ChartCurve kerrLengthConnection.domain (contactCoordinates a) (contactCoordinates b),
        Minimizing kerrLengthConnection C ∧
        EqOn (fun t => contactCoordinates.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ C : ChartCurve kerrLengthConnection.domain (contactCoordinates a) (contactCoordinates b),
        Minimizing kerrLengthConnection C →
        EqOn (fun t => contactCoordinates.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1) := by
  intro a ha b hb
  obtain ⟨C, hab, hpos, hlen, huniq⟩ := h a ha b hb
  have hpos' : EqOn (fun t => contactCoordinates.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1) := hpos
  obtain ⟨D, hD, hDpos⟩ := minimizing_short_curve metric
    (show IsOpen {x | Exterior x} from by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact exterior_near hx)
    (fun _ hx => metric_posDef hx)
    (fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num))
    contactCoordinates.symm g (a,b) hab C hpos' hlen
  have hD' : Minimizing kerrLengthConnection D := hD
  refine ⟨hab, ⟨D, hD', hDpos⟩, ?_⟩
  intro W hW
  exact huniq W hW.2 hW.1

/-- The ordinary minimizing hull in the full exterior metric domain, expressed
in the original chart coordinates. -/
noncomputable def kerrOrdinaryHull (S : Set X) : Set X :=
  contactCoordinates.symm '' minimizingHull kerrLengthConnection (contactCoordinates '' S)

private theorem kerr_ordinary_stages
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (S : Set X)
    (h : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      IsKerrMinimizingSegment g (a,b)) (n : ℕ) :
    contactCoordinates.symm '' stage kerrLengthConnection (contactCoordinates '' S) n =
      HullStageDescent.stage (shortInterp g) S n := by
  have he := minimizing_stages_eq_short_stages kerrLengthConnection
    contactCoordinates.symm.toHomeomorph g S (kerr_ordinary_agreement g S h) n
  have hstage : stage kerrLengthConnection (contactCoordinates '' S) n =
      contactCoordinates '' HullStageDescent.stage (shortInterp g) S n := he
  rw [hstage]
  exact contactCoordinates.toHomeomorph.symm_image_image _

private theorem kerr_ordinary_eq_short
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (S : Set X)
    (h : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      IsKerrMinimizingSegment g (a,b)) :
    kerrOrdinaryHull S = shortHull g S := by
  classical
  change contactCoordinates.symm '' (⋃ n, stage kerrLengthConnection
    (contactCoordinates '' S) n) = ⋃ n, HullStageDescent.stage
      (fun a b t => if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) S n
  rw [Set.image_iUnion]
  exact iUnion_congr (fun n => kerr_ordinary_stages g S h n)

/-- Coordinates are (t, r_K, cos θ, φ); the metric uses m = 1 and a = 1/2. -/
theorem kerr_test_coordinates :
    testPoint 0 = 0 ∧ testPoint 1 = 4 ∧ testPoint 2 = Real.cos (Real.pi / 3) ∧
      testPoint 3 = 0 ∧ Expr.eval testPoint spin = 1 / 2 := by
  have h0 : testQ 0 = 0 := by decide
  have h1 : testQ 1 = 4 := by decide
  have h2 : testQ 2 = 1 / 2 := by rfl
  have h3 : testQ 3 = 0 := by rfl
  have he : Expr.eval testPoint spin = 1 / 2 := by norm_num [spin, Expr.eval]
  simp only [testPoint, h0, h1, h2, h3, Rat.cast_zero, Rat.cast_ofNat,
    Real.cos_pi_div_three, he]
  norm_num

/-- The normalized Euclidean Kerr example, with minimizing segments in the
full exterior metric domain. The contact normal is a unit Carter vector. -/
theorem kerr_normalized_ordinary_hull :
    ∃ (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
      (η : ℝ), η ≠ 0 ∧
      metricPairing metric testPoint unitBase unitBase = 1 ∧
      metricPairing metric testPoint (unitApex η) (unitApex η) = 1 ∧
      metricPairing metric testPoint (unitApex η) unitBase = 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let S := kerrUnitTriangle g r η
        let H := kerrOrdinaryHull S
        let Q := closure H
        IsCompact Q ∧ (interior Q).Nonempty ∧ ¬ IsClosed H ∧
        (∀ n, contactCoordinates.symm '' stage kerrLengthConnection (contactCoordinates '' S) n =
          HullStageDescent.stage (shortInterp g) S n) ∧
        ∃ q ∈ frontier Q, q ∉ H ∧ Exterior q ∧
          (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
            ∀ C : ChartCurve kerrLengthConnection.domain
              (contactCoordinates a) (contactCoordinates b),
              Minimizing kerrLengthConnection C → ∀ t ∈ Ioo (0 : ℝ) 1,
                contactCoordinates.symm (C.pos t) ≠ q) ∧
          ∃ n : X, dotProduct n n = 1 ∧
            metricPairing metric q (carter q *ᵥ n) (carter q *ᵥ n) = 1 ∧
            stationaryPair q (carter q *ᵥ n) < 0 ∧
            tangentCone Q q = {w | 0 ≤ metricPairing metric q (carter q *ᵥ n) w} := by
  obtain ⟨g⟩ := exists_kerr_shortExponential
  obtain ⟨η, hη, hh⟩ := eventually_kerr_unit_hull_missing_contact g
  obtain ⟨hv, hw, hvw⟩ := unit_generators η
  refine ⟨g, η, hη, hv, hw, hvw, ?_⟩
  filter_upwards [hh] with r hr
  dsimp only at hr ⊢
  obtain ⟨hc, hi, hmin, q, hq, hmiss, hex, hno, n, hn, hs, hcone⟩ := hr
  have hmin' : ∀ a ∈ closure (shortHull g (kerrUnitTriangle g r η)),
      ∀ b ∈ closure (shortHull g (kerrUnitTriangle g r η)),
      IsKerrMinimizingSegment g (a,b) := hmin
  have he := kerr_ordinary_eq_short g _ hmin'
  have hcl : ¬ IsClosed (shortHull g (kerrUnitTriangle g r η)) := by
    intro h
    apply hmiss
    have hq' : q ∈ closure (closure (shortHull g (kerrUnitTriangle g r η))) := hq.1
    rwa [closure_closure, h.closure_eq] at hq'
  change IsCompact (closure (kerrOrdinaryHull (kerrUnitTriangle g r η))) ∧ _
  rw [he]
  refine ⟨hc, hi, hcl, fun k => kerr_ordinary_stages g _ hmin' k,
    q, hq, hmiss, hex, ?_, n, hn, ?_, hs, hcone⟩
  · intro a ha b hb hab C hC t ht heq
    have hEq := (kerr_ordinary_agreement g _ hmin' a ha b hb).2.2 C hC
    exact hno a ha b hb hab t ht ((hEq ⟨ht.1.le, ht.2.le⟩).symm.trans heq)
  · exact (carter_pairing hex n n).trans hn

#print axioms KKM.Kerr.kerr_normalized_ordinary_hull

end KKM.Kerr
