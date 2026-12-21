import SymmetricProductTangent
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Topology
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductEmbedding
open KKM.SymmetricProductTangent KKM.SymmetricProductCurvatureAlgebra

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]

/-- The image of the product tangent frame in any global normal chart is
an embedded closed three-dimensional slice. -/
theorem product_closedEmbedding (T : Curvature E) (F : ProductFrame T)
    (e : E ≃ₜ M) : IsClosedEmbedding (fun x : ℝ × ℝ × ℝ => e (F.coords x)) := by
  have h : IsClosedEmbedding (F.coords : (ℝ × ℝ × ℝ) → E) :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr F.coords_injective)
  exact e.isClosedEmbedding.comp h

/-- The image is closed in the manifold topology, not just in the slice. -/
theorem product_closed (T : Curvature E) (F : ProductFrame T)
    (e : E ≃ₜ M) : IsClosed (Set.range (fun x : ℝ × ℝ × ℝ => e (F.coords x))) :=
  (product_closedEmbedding T F e).isClosed_range

#print axioms product_closedEmbedding
#print axioms product_closed
end KKM.SymmetricProductEmbedding
