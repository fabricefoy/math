import KerrBoltCartesian

open KKM KKM.Kerr KKM.KerrQuotient
open scoped Topology

namespace KKM.KerrBolt

attribute [local fun_prop] analyticAt_fst analyticAt_snd

set_option maxHeartbeats 4000000

theorem coefficients_analytic (z b : ℝ) (hz : 0 ≤ z) (hb : 0 < b) :
    AnalyticAt ℝ (fun y : ℝ × ℝ => C y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => G y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => D y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => E y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => F y.1 y.2) (z,b) := by
  have hs : S z b ≠ 0 := (S_pos z b hz hb).ne'
  have hh : gap + z ≠ 0 := (add_pos_of_pos_of_nonneg gap_pos hz).ne'
  have hg : gap ≠ 0 := gap_pos.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hL : AnalyticAt ℝ (fun y : ℝ × ℝ => slope y.1) (z,b) := by
    unfold slope
    fun_prop
  have hQ : AnalyticAt ℝ (fun y : ℝ × ℝ => Q y.1) (z,b) := by
    unfold Q
    fun_prop
  have h0 : AnalyticAt ℝ (fun y : ℝ × ℝ => S0 y.2) (z,b) := by
    unfold S0
    fun_prop
  have hS : AnalyticAt ℝ (fun y : ℝ × ℝ => S y.1 y.2) (z,b) := by
    unfold S
    fun_prop
  have hgap : AnalyticAt ℝ (fun y : ℝ × ℝ => gap + y.1) (z,b) := by fun_prop
  constructor
  · unfold C
    fun_prop (disch := positivity)
  constructor
  · unfold G
    fun_prop (disch := positivity)
  constructor
  · unfold D
    fun_prop (disch := positivity)
  constructor
  · unfold E
    fun_prop (disch := positivity)
  · unfold F
    fun_prop (disch := positivity)

#print axioms coefficients_analytic
end KKM.KerrBolt
