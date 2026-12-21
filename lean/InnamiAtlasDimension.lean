import AtlasHausdorffDimension
import InnamiChartTransport

open Set Filter Metric
open scoped Topology

namespace Innami

open KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- In a normalized atlas ball, the coordinate calculation uses the
    intrinsic path-length Hausdorff dimension. -/
theorem atlas_dimH_local (A : MetricAtlas ι E M) {i : ι} {c : E}
    (hc : c ∈ (A.chart i).target)
    (hmetric : ∀ v, (A.metric i).g c v v = ‖v‖^2)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ R > (0 : ℝ), closedBall c R ⊆ (A.chart i).target ∧
      ∀ Q : Set M, Q ⊆ (A.chart i).source →
        A.chart i '' Q ⊆ closedBall c R →
        dimH Q = dimH (A.chart i '' Q) := by
  obtain ⟨R, hR, hT, h⟩ := local_chart_dimH_image hc hmetric hdist
  refine ⟨R, hR, hT, ?_⟩
  intro Q hQ hsub
  have he : (A.chart i).symm '' (A.chart i '' Q) = Q := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [(A.chart i).left_inv (hQ hy)] using hy
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, (A.chart i).left_inv (hQ hx)⟩
  simpa only [he] using h _ hsub

end Innami
