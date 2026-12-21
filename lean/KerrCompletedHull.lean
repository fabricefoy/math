import LocalHullCompletion
import KerrCompletionStationary

open Set Filter
open scoped Topology ContDiff Matrix

namespace KKM.KerrQuotient

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.LocalHullCompletion
  KKM.EinsteinRepeatedAmbientHull KKM.RegularMetricCompletion KKM.HullInterpolation
  KKM.Kerr KerrAmbient KKM.CoordinateMetricJet KKM.TangentChord

noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric
noncomputable local instance : MetricSpace LengthCompletion :=
  @UniformSpace.Completion.instMetricSpace RegularOrbit regularLengthMetric.toPseudoMetricSpace
local instance : LocallyCompactSpace RegularOrbit := regularOrbits.2.locallyCompactSpace

/-- The metric hull in the intrinsic metric completion of the entire
regular Kerr quotient have the original omitted contact and its signed normal. -/
theorem kerr_completed_metric_hull :
    ∃ C : PartialHomeomorph LengthCompletion E,
      intoCompletion markedOrbit ∈ C.source ∧
      C (intoCompletion markedOrbit) = contactCoordinates testPoint ∧
      C.target = (atlasChart (0,0)).target ∧
      (∀ y ∈ (atlasChart (0,0)).target,
        C.symm y = intoCompletion ((atlasChart (0,0)).symm y)) ∧
    ∃ (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
        (η : ℝ), η ≠ 0 ∧
      metricPairing metric testPoint unitBase unitBase = 1 ∧
      metricPairing metric testPoint (unitApex η) (unitApex η) = 1 ∧
      metricPairing metric testPoint (unitApex η) unitBase = 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let F := (regularAtlas.chart (0,0)).symm ∘ contactCoordinates
        let G := kerrUnitTriangle g r η
        let S := F '' G
        let Q := closure (shortHull g G)
        let H' := metricHull (intoCompletion '' S)
        PreservesHull regularAtlas S ∧
        contactCoordinates '' Q ⊆ (atlasChart (0,0)).target ∧
        closure H' = (intoCompletion ∘ F) '' Q ∧
        ∃ q ∈ frontier Q, intoCompletion (F q) ∈ closure H' ∧
          intoCompletion (F q) ∉ H' ∧ Exterior q ∧
          intoCompletion (F q) ∈ C.source ∧
          HasDerivAt (fun s => C (intoCompletion (regularStationary s (F q))))
            (contactCoordinates (axis (0 : Fin 4))) 0 ∧
          (∀ a ∈ closure H', ∀ b ∈ closure H',
            intoCompletion (F q) ≠ a → intoCompletion (F q) ≠ b →
            dist a (intoCompletion (F q)) + dist (intoCompletion (F q)) b ≠ dist a b) ∧
          ∃ n : X, dotProduct n n = 1 ∧
            metricPairing metric q (carter q *ᵥ n) (carter q *ᵥ n) = 1 ∧
            stationaryPair q (carter q *ᵥ n) < 0 ∧
            tangentCone Q q = {w | 0 ≤ metricPairing metric q (carter q *ᵥ n) w} := by
  let i : ℝ × ℝ := (0,0)
  let F := (regularAtlas.chart i).symm ∘ contactCoordinates
  let p := F testPoint
  have hp : p ∈ (regularAtlas.chart i).source :=
    (regularAtlas.chart i).map_target marked_target_global
  have hA (i j : ℝ × ℝ) (x : E) (hx : x ∈ (regularAtlas.chart i).target)
      (hy : (regularAtlas.chart i).symm x ∈ (regularAtlas.chart j).source) :
      ContDiffAt ℝ 3 (regularAtlas.chart j ∘ (regularAtlas.chart i).symm) x := by
    obtain ⟨u,_,_,hu⟩ := atlasChart_transition hx hy
    exact ((contDiffAt_id : ContDiffAt ℝ 3 (id : E → E) x).add
      contDiffAt_const).congr_of_eventuallyEq hu
  have hΓ (x : E) (hx : x ∈ (regularAtlas.metric i).domain) :
      ContDiffAt ℝ ∞ (regularAtlas.metric i).Γ x :=
    (atlasConnection i).christoffel_smooth (atlasChart i).open_target
      (fun y hy => regular_metric_smooth i hy ∞)
      (fun y hy => regularAtlas.positive i y hy) x hx
  obtain ⟨U,hU,htransfer⟩ :=
    exists_neighborhood_preserves_hull regularAtlas hA rfl i p hp hΓ
  obtain ⟨g,η,hη,hbase,hapex,horth,hg⟩ := hull_in_regular_quotient
  have hF : ContinuousAt F testPoint :=
    ((regularAtlas.chart i).continuousOn_symm _ marked_target_global).continuousAt
      ((regularAtlas.chart i).open_target.mem_nhds marked_target_global)
      |>.comp contactCoordinates.continuous.continuousAt
  have htarget : ∀ᶠ x in 𝓝 testPoint, contactCoordinates x ∈ (atlasChart i).target :=
    contactCoordinates.continuous.continuousAt.eventually
      ((atlasChart i).open_target.mem_nhds marked_target_global)
  have hnear : (F ⁻¹' U) ∩ (contactCoordinates ⁻¹' (atlasChart i).target) ∈ 𝓝 testPoint :=
    (hF.eventually hU).and htarget
  have hsmall := eventually_kerr_hull_subset g η hnear
  obtain ⟨C,hCs,hC0,hCt,hC⟩ := marked_completion_chart
  refine ⟨C,hCs,hC0,hCt,hC,g,η,hη,hbase,hapex,horth,?_⟩
  filter_upwards [hg,hsmall] with r hr hs
  dsimp only at hr ⊢
  obtain ⟨hc,hi,_,hcl,q,hq,hfront,hqo,hExt,hqe,hN⟩ := hr
  have hqm : F q ∈ closure (hull regularAtlas (F '' kerrUnitTriangle g r η)) := by
    simpa only [closure_closure] using frontier_subset_closure hfront
  have hnot : ¬ IsClosed (hull regularAtlas (F '' kerrUnitTriangle g r η)) :=
    fun h => hqo (h.closure_eq ▸ hqm)
  have hsub : closure (hull regularAtlas (F '' kerrUnitTriangle g r η)) ⊆ U := by
    rw [hcl]
    exact image_subset_iff.mpr (fun x hx => (hs hx).1)
  have ht := htransfer _ hsub hc hi hnot
  obtain ⟨hqc,hqn,hqe'⟩ := ht.2.2.2.2.2.2 _ hqm hqo hqe
  have hQchart : contactCoordinates '' closure (shortHull g (kerrUnitTriangle g r η)) ⊆
      (atlasChart i).target := image_subset_iff.mpr (fun _ hx => (hs hx).2)
  have hqQ : q ∈ closure (shortHull g (kerrUnitTriangle g r η)) := by
    simpa only [closure_closure] using frontier_subset_closure hq
  have hqchart := hQchart (mem_image_of_mem contactCoordinates hqQ)
  have hqC : intoCompletion (F q) ∈ C.source := by
    rw [show intoCompletion (F q) = C.symm (contactCoordinates q) from (hC _ hqchart).symm]
    exact C.map_target (hCt.symm ▸ hqchart)
  refine ⟨ht,hQchart,?_,q,hq,hqc,hqn,hExt,hqC,
    stationary_completion_deriv C hCt hC hqchart,hqe',hN⟩
  refine ht.2.2.1.trans ?_
  rw [hcl, image_image]
  rfl

#print axioms kerr_completed_metric_hull
end KKM.KerrQuotient
