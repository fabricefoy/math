import SymmetricProductConnection

open Set
open scoped Topology InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductMetricDerivative
open GaussLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of a fixed metric pairing along a straight coordinate line. -/
theorem metric_line_derivative (m : MetricConnection E) (hm : m.domain = univ)
    (v n w z : E) :
    HasDerivAt (fun t : ℝ => m.g (v + t • n) w z) (m.dg v n w z) 0 := by
  have hp : HasDerivAt (fun t : ℝ => v + t • n) n 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const n).const_add v
  have hg : HasDerivAt (fun t : ℝ => m.g (v + t • n)) (m.dg v n) 0 := by
    have h0 : HasFDerivAt m.g (m.dg v) (v + (0:ℝ) • n) := by
      simpa using m.deriv v (by simp [hm])
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (f := fun t : ℝ => v + t • n)
      (l := m.g) 0 h0 hp
  have h := (hg.clm_apply (hasDerivAt_const (0:ℝ) w)).clm_apply
    (hasDerivAt_const (0:ℝ) z)
  simpa only [Function.comp_apply,add_zero,ContinuousLinearMap.zero_apply,
    map_zero,smul_zero] using h

#print axioms metric_line_derivative
end KKM.SymmetricProductMetricDerivative
