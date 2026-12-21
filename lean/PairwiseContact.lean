import PairwiseNormal
import MovingGatedFrame
import MovingGeodesicArcs
import MovingBallContainment

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace PairwiseNormal.Data

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M] (N : PairwiseNormal.Data E M)

/-- Entry uses only the radial minimizing trace to the tested point, which
    must be in the common normal domain. -/
theorem local_inside {Q : Set M} (hQ : IsClosed Q) {y q z : M}
    (hy : y ∈ interior Q) (hyU : y ∈ N.U) (hzU : z ∈ N.U)
    (hn : dist y q = infDist y (frontier Q)) (hz : dist z y < dist y q) :
    z ∈ Q := by
  let e := N.chart y
  let γ : ℝ → M := fun t => e.symm (t • e z)
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :
      t • e z ∈ e.target := by
    rw [← N.straight y hyU z hzU t h]
    exact e.map_source ((N.source y hyU).symm ▸ N.trace_mem y hyU z hzU t h)
  have hc : ContinuousOn γ (Icc 0 1) :=
    e.symm.continuousOn.comp
      ((continuous_id.smul continuous_const).continuousOn) (fun t h => ht t h)
  have h₀ : γ 0 = y := by simpa [γ] using N.symm_zero hyU
  have h₁ : γ 1 = z := by
    simpa [γ, e] using (N.chart y).left_inv ((N.source y hyU).symm ▸ hzU)
  have hb : MapsTo γ (Icc 0 1) (ball y (dist y q)) := by
    intro t h
    have hu : γ t ∈ N.U := N.source y hyU ▸ e.map_target (ht t h)
    have he : e (γ t) = t • e z := e.right_inv (ht t h)
    change dist (γ t) y < dist y q
    rw [dist_comm (γ t) y, N.distance y hyU _ hu]
    change ‖e (γ t)‖ < dist y q
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
    change t * ‖N.chart y z‖ < dist y q
    rw [← N.distance y hyU z hzU]
    exact (mul_le_of_le_one_left (dist_nonneg) h.2).trans_lt
      (by simpa [dist_comm] using hz)
  exact KKM.MovingBallContainment.mem_of_path_inside_nearest_ball
    hQ hy hn γ hc h₀ h₁ hb

end PairwiseNormal.Data

#print axioms PairwiseNormal.Data.local_inside
