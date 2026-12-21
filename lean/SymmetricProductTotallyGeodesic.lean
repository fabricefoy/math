import SymmetricProductNormalDerivative
import SymmetricProductCross

open Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductTotallyGeodesic
open GaussLemma InterpolationRauch ParallelJacobi CovariantJacobi RadialJacobiIsometry
  KKM.SymmetricProductCurvatureAlgebra KKM.SymmetricProductRadial
  KKM.SymmetricProductCross KKM.SymmetricProductConnection KKM.SymmetricProductNormalDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 2000000 in
/-- A linear Lie triple system in actual global normal coordinates is
preserved by the ambient Levi-Civita connection. -/
theorem normal_slice_connection (T : Curvature E) (W : Submodule ℝ E)
    (hW : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, T.R x y z ∈ W)
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    {x u v : E} (hx : x ∈ W) (hu : u ∈ W) (hv : v ∈ W) :
    m.Γ x u v ∈ W := by
  have hc (a : E) (ha : a ∈ W) (b : E) (hb : b ∈ W) (n : E) (hn : n ∈ Wᗮ) :
      m.g a b n = 0 := by
    apply normal_metric_cross m hm hg hr hp h0 W a _ _ hb hn
    · intro y hy
      rw [hR]
      exact hW y hy a ha a ha
    · intro y z
      rw [hR,hR]
      exact T.J_symmetric a y z
  have hd (a : E) (ha : a ∈ W) (n : E) (hn : n ∈ Wᗮ)
      (b : E) (hb : b ∈ W) (c : E) (hc' : c ∈ W) : m.dg a n b c = 0 :=
    normal_metric_derivative_zero T W hW m hm hg hr hp h0 hR ha hn hb hc'
  exact connection_preserves_slice m hm W hpos hc hd hx hu hv

#print axioms normal_slice_connection
end KKM.SymmetricProductTotallyGeodesic
