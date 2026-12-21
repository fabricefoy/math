import SymmetricProductFlowDerivative

open Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductEndpoint

open GaussLemma InterpolationRauch ParallelJacobi CovariantJacobi RadialJacobiIsometry
  KKM.SymmetricProductRadial KKM.SymmetricProductFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The normal metric is the Gram form of the constant-coefficient Jacobi
endpoint in the original metric at the center. -/
theorem normal_metric_endpoint
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (v w z : E) :
    m.g v w z = ⟪endpoint (curvatureOperator m.Γ 0 v) w,
      endpoint (curvatureOperator m.Γ 0 v) z⟫_ℝ := by
  let B := curvatureOperator m.Γ 0 v
  obtain ⟨P,hP,hY⟩ := normal_jacobi_frame m hm hg hr hp v
  have he (x : E) : P.Q 1 x = endpoint B x := by
    obtain ⟨y,dy,hy0,hdy0,hy,hy1⟩ := hY x
    obtain ⟨z,dz,hz0,hdz0,hz,hz1⟩ := endpoint_solution B x
    have hh := jacobi_ivp_compare B hy hz
      (show y 0 = z 0 ∧ dy 0 = dz 0 by simp only [hy0,hz0,hdy0,hdz0,and_self])
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    exact hy1.trans (hh.trans hz1.symm)
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  calc
    m.g v w z = m.g v (P.P 1 (P.Q 1 w)) (P.P 1 (P.Q 1 z)) := by rw [P.PQ 1 h1,P.PQ 1 h1]
    _ = m.g 0 (P.Q 1 w) (P.Q 1 z) := hP _ _
    _ = _ := by rw [h0,he,he]

#print axioms normal_metric_endpoint
end KKM.SymmetricProductEndpoint
