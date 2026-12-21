import KerrQuotientTopology

open KKM KKM.Kerr KKM.ShortGeodesicChart
open scoped Matrix

namespace KKM.KerrQuotient

private theorem eval_div' (x : X) (a b : Expr) :
    Expr.eval x (a / b) = Expr.eval x a / Expr.eval x b := by
  change Expr.eval x (a * b⁻¹) = _
  simp [div_eq_mul_inv]

/-- Polarized Boyer–Lindquist line element for mass one, spin one half,
in the coordinates (t,r,x=cos θ,φ). -/
noncomputable def blPair (q v w : X) : ℝ :=
  let a : ℝ := 1/2
  let Q := q 1 * q 1 - a*a
  let D := Q - 2 * q 1
  let B := 1 - q 2 * q 2
  let S := Q + a*a*B
  D / S * (v 0 - a*B*v 3) * (w 0 - a*B*w 3) +
    B / S * (a*v 0 + Q*v 3) * (a*w 0 + Q*w 3) +
    S / D * v 1 * w 1 + S / B * v 2 * w 2

theorem metric_is_boyer_lindquist (q v w : X) :
    metricPairing metric q v w = blPair q v w := by
  change (∑ i : Fin 4, ∑ j : Fin 4, metric q i j * (v i * w j)) = _
  simp [Fin.sum_univ_four, metric, metricExpr, eval_div', delta, sigma,
    radialBlock, radius, spin, band, latitude, Expr.eval, blPair]
  <;> ring

theorem quotient_line_element (q v w : X) :
    (atlas.metric ()).g (contactCoordinates q) (contactCoordinates v) (contactCoordinates w) =
      blPair q v w :=
  (raw_metric_germ q v w).trans (metric_is_boyer_lindquist q v w)

#print axioms metric_is_boyer_lindquist
#print axioms quotient_line_element
end KKM.KerrQuotient
