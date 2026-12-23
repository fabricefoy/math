import LorentzianWarpedRegression
import LorentzianTenEventIntervals

open Filter Matrix Set
open scoped ContDiff Topology BigOperators

namespace KKM.LorentzianWarpedRegression

open CoordinateMetricJet ShortGeodesicChart GaussLemma
open LorentzianTenEvents
open private nondegenerateConnection from LorentzianTenEventIntervals
open private metric_smooth metric_det weight_diff gamma_formula from LorentzianWarpedRegression
open private pairing_apply coordinateBilinear from MetricGeodesicChart

noncomputable section

/-- The Levi-Civita connection of the warped regression metric on the
nondegenerate locus. -/
def connection : MetricConnection Point :=
  nondegenerateConnection metric {x | weight x ≠ 0}
    (isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun x => (weight_diff x).continuousAt))
    (fun x hx => by rw [metric_det]; exact neg_ne_zero.mpr hx)
    (fun x i j => by
      by_cases h : i = j
      · subst j
        rfl
      · simp [metric,Matrix.diagonal_apply,h,Ne.symm h])
    (fun x _ i j => (metric_smooth x i j).differentiableAt (by decide))

theorem connection_smooth {x : Point} (hx : x ∈ connection.domain) :
    ContDiffAt ℝ ∞ connection.Γ x := by
  have hx' : weight x ≠ 0 := hx
  have hY : ContDiffAt ℝ ∞ (fun y : Point => y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).contDiff.contDiffAt
  have hW : ContDiffAt ℝ ∞ weight x := by
    exact (contDiffAt_const.add (contDiffAt_const.mul (hY.pow 2))).add
      (contDiffAt_const.mul (hY.pow 3))
  have hS : ContDiffAt ℝ ∞ slope x :=
    (contDiffAt_const.mul hY).add (contDiffAt_const.mul (hY.pow 2))
  have hΓ (k i j : Fin 4) : ContDiffAt ℝ ∞ (christoffelEntry metric k i j) x := by
    have he := ((weight_diff x).continuousAt.eventually_ne hx').mono
      fun y hy => gamma_formula y hy k i j
    apply ContDiffAt.congr_of_eventuallyEq _ he
    split_ifs
    · exact hS.neg
    · exact hS.div hW hx'
    · exact contDiffAt_const
  change ContDiffAt ℝ ∞ (metricChristoffel metric) x
  unfold metricChristoffel
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    (hΓ k i j).smul (contDiffAt_const (c := coordinateBilinear k i j))

theorem coordinate_acceleration (x v : Point) (hx : x ∈ connection.domain) (j : Fin 4) :
    christoffelAcceleration connection.Γ (x,v) j =
      if j = 2 then slope x*(v 3)^2
      else if j = 3 then -(2*slope x/weight x)*(v 2)*(v 3)
      else 0 := by
  change -(metricChristoffel metric x v v j) = _
  rw [metricChristoffel_apply]
  simp only [gamma_formula x (show weight x ≠ 0 from hx)]
  fin_cases j <;> simp [Fin.sum_univ_four] <;> ring

theorem connection_energy (x v : Point) :
    connection.g x v v = -(v 0)^2+(v 1)^2+(v 2)^2+weight x*(v 3)^2 := by
  change metricPairing metric x v v = _
  rw [pairing_apply]
  simp [metric,Matrix.diagonal_apply,Fin.sum_univ_four,diag]
  ring

theorem connection_origin : (0 : Point) ∈ connection.domain := by
  change weight 0 ≠ 0
  simp [weight]

theorem connection_symbols_zero : connection.Γ 0 = 0 := by
  ext u v j
  change metricChristoffel metric 0 u v j = 0
  rw [metricChristoffel_apply]
  simp [gamma_formula (0 : Point) (show weight 0 ≠ 0 from connection_origin),slope]

theorem exists_physical_exponential :
    Nonempty (ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) :=
  exists_christoffel_shortExponential ((connection_smooth connection_origin).of_le (by decide))

end
end KKM.LorentzianWarpedRegression

#print axioms KKM.LorentzianWarpedRegression.coordinate_acceleration
#print axioms KKM.LorentzianWarpedRegression.exists_physical_exponential
