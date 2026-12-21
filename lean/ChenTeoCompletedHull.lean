import LocalHullCompletion
import ChenTeoLengthCompletion
import ChenTeoHullConfinement

open Set Filter
open scoped Topology ContDiff

namespace ChenTeo.RodChart

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ChenTeoAmbient
  KKM.ChenTeoNamedAmbient KKM.LocalHullCompletion KKM.EinsteinRepeatedAmbientHull
  KKM.RegularMetricCompletion KKM.HullInterpolation KKM.CoordinateMetricJet ChenTeo

noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric
noncomputable local instance : MetricSpace LengthCompletion :=
  @UniformSpace.Completion.instMetricSpace RegularOrbit regularLengthMetric.toPseudoMetricSpace
local instance : LocallyCompactSpace RegularOrbit := regularOrbits.2.locallyCompactSpace

/-- The metric completion of the full regular Chen–Teo quotient contains
the same confined nonclosed hull, with each minimizing stage preserved. -/
theorem chen_teo_completed_metric_hull :
    metricPairing metric point (direction 2) (direction 2) = 1 ∧
    metricPairing metric point (direction 3) (direction 3) = 1 ∧
    metricPairing metric point (direction 2) (direction 3) = 0 ∧
    ∃ C : PartialHomeomorph LengthCompletion Euclidean,
      intoCompletion markedOrbit ∈ C.source ∧
      C (intoCompletion markedOrbit) = normalCoordinates.symm point ∧
      C.target = (atlasChart (0,0)).target ∧
      (∀ y ∈ (atlasChart (0,0)).target,
        C.symm y = intoCompletion ((atlasChart (0,0)).symm y)) ∧
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let c := originalChart regularAtlas (0,0)
        let S := c.symm '' triangle g r
        let H' := metricHull (intoCompletion '' S)
        PreservesHull regularAtlas S ∧ closure H' ⊆ C.source ∧
        ∃ q ∈ closure H', q ∉ H' ∧
          ∀ a ∈ closure H', ∀ b ∈ closure H', q ≠ a → q ≠ b →
            dist a q + dist q b ≠ dist a b := by
  let i : ℝ × ℝ := (0,0)
  let p := (regularAtlas.chart i).symm (normalCoordinates.symm point)
  have hp : p ∈ (regularAtlas.chart i).source :=
    (regularAtlas.chart i).map_target marked_target_global
  have hA (i j : ℝ × ℝ) (x : Euclidean) (hx : x ∈ (regularAtlas.chart i).target)
      (hy : (regularAtlas.chart i).symm x ∈ (regularAtlas.chart j).source) :
      ContDiffAt ℝ 3 (regularAtlas.chart j ∘ (regularAtlas.chart i).symm) x := by
    obtain ⟨u,_,_,hu⟩ := atlasChart_transition hx hy
    exact ((contDiffAt_id : ContDiffAt ℝ 3 (id : Euclidean → Euclidean) x).add
      contDiffAt_const).congr_of_eventuallyEq hu
  have hΓ (x : Euclidean) (hx : x ∈ (regularAtlas.metric i).domain) :
      ContDiffAt ℝ ∞ (regularAtlas.metric i).Γ x :=
    (atlasConnection i).christoffel_smooth (atlasChart i).open_target
      (fun y hy => regular_metric_smooth i hy ∞)
      (fun y hy => regularAtlas.positive i y hy) x hx
  obtain ⟨U,hU,htransfer⟩ :=
    exists_neighborhood_preserves_hull regularAtlas hA rfl i p hp hΓ
  obtain ⟨g,hg⟩ := hull_in_regular_quotient
  have hnear : U ∩ (atlasChart i).source ∈ 𝓝 p :=
    inter_mem hU ((atlasChart i).open_source.mem_nhds hp)
  have hsmall := eventually_closed_hull_in (A := regularAtlas) (i := i)
    marked_target_global g (show _ ∈ 𝓝 ((originalChart regularAtlas i).symm point) from hnear)
  obtain ⟨C,hCs,hC0,hCt,hC⟩ := marked_completion_chart
  refine ⟨by simpa using direction_pair 2 2,by simpa using direction_pair 3 3,
    by simpa using direction_pair 2 3,C,hCs,hC0,hCt,hC,g,?_⟩
  filter_upwards [hg,hsmall] with r hr hs
  dsimp only at hr ⊢
  obtain ⟨hc,hi,hn,hcl,_,q,hq,hqo,hqe⟩ := hr
  have hsub : closure (hull regularAtlas ((originalChart regularAtlas i).symm '' triangle g r))
      ⊆ U ∩ (atlasChart i).source := hcl ▸ hs
  have ht := htransfer _ (hsub.trans inter_subset_left) hc hi hn
  refine ⟨ht,?_,intoCompletion q,ht.2.2.2.2.2.2 q hq hqo hqe⟩
  refine ht.2.2.1.symm ▸ ?_
  rintro _ ⟨a,ha,rfl⟩
  have has := (hsub ha).2
  have hat := (atlasChart i).map_source has
  have hCa : C.symm ((atlasChart i) a) = intoCompletion a :=
    (hC _ hat).trans (congrArg intoCompletion ((atlasChart i).left_inv has))
  change intoCompletion a ∈ C.source
  rw [← hCa]
  exact C.map_target (hCt.symm ▸ hat)

#print axioms chen_teo_completed_metric_hull
end ChenTeo.RodChart
