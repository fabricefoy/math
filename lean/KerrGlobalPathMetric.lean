import KerrMetricEuclidean
import KerrRegularInclusion
import ManifoldPathMetricTopology

open Set Filter
open scoped Topology ContDiff
open KKM.ManifoldLength

namespace KKM.KerrBolt

private instance : PreconnectedSpace PolarHeight :=
  isPreconnected_iff_preconnectedSpace.mp (convex_Icc (-1 : ℝ) 1).isPreconnected

private instance : PreconnectedSpace Circle := by
  let h := AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0)
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  refine ⟨?_⟩
  rw [← h.surjective.range_eq,← image_univ]
  exact isPreconnected_univ.image _ h.continuous.continuousOn

private instance : PreconnectedSpace AngularSphere := by
  refine ⟨?_⟩
  rw [← angularBlowdown_surjective.range_eq,← image_univ]
  exact isPreconnected_univ.image _ angularBlowdown_continuous.continuousOn

instance : PreconnectedSpace KerrCollapsed :=
  inferInstanceAs (PreconnectedSpace (ℂ × AngularSphere))

/-- The intrinsic length metric of the smooth atlas on the collapsed exterior. -/
noncomputable def globalLengthMetric : MetricSpace KerrCollapsed :=
  kerrGlobalMetricAtlas.pathMetric
    (fun i j x hx hy => (euclideanChart_smooth i j x hx hy).of_le le_top)
    (fun i x hx => by
      have hd := euclideanConnection_domain i
      exact (euclideanConnection i).christoffel_smooth (hd.symm ▸ (euclideanChart i).open_target)
        (fun y hy => euclideanConnection_smooth i y (hd ▸ hy) ∞)
        (fun y hy => euclideanConnection_positive i y (hd ▸ hy)) x (hd.symm ▸ hx))

theorem global_dist_eq_length (p q : KerrCollapsed) :
    @dist KerrCollapsed globalLengthMetric.toDist p q =
      kerrGlobalMetricAtlas.pathLengthDistance p q := rfl

#print axioms globalLengthMetric
#print axioms global_dist_eq_length

end KKM.KerrBolt
