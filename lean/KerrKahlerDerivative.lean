import KerrLocalCurvature

/-! The differentiated chiral tensor on the Kerr chart. -/

open scoped BigOperators Matrix

namespace KKM.Kerr

open CoordinateMetricJet Expr Certificate

/-- The principal two-form derivative expressed through the Lee form. -/
def omegaDExpr (s : Bool) (m a b : I) : Expr :=
  metricExpr a m * (Expr.sum fun k => leeVectorExpr s k * omegaExpr s k b) -
  omegaExpr s m b * leeExpr s a - leeExpr s b * omegaExpr s a m +
  metricExpr m b * (Expr.sum fun k => omegaExpr s a k * leeVectorExpr s k)

def mulDExpr (s : Bool) (m a b c d : I) : Expr :=
  diff m (alphaExpr s) * omegaExpr s a b * omegaExpr s c d +
  alphaExpr s * (omegaDExpr s m a b * omegaExpr s c d +
    omegaExpr s a b * omegaDExpr s m c d)

def derivativeModel (m a b c d : I) : Expr :=
  let ap := diff m (alphaExpr true)
  let am := diff m (alphaExpr false)
  let G := metricExpr a c * metricExpr b d - metricExpr a d * metricExpr b c
  (-(ap + am) * G - (ap - am) * volume a b c d +
    3 * (mulDExpr true m a b c d + mulDExpr false m a b c d)) / 2

set_option maxRecDepth 8192 in
private theorem derivativeCertificate :
    ∀ m a b c d, same (chiralCovDerivativeExpr m a b c d) (derivativeModel m a b c d) = true := by
  native_decide

private theorem omegaLowerCertificate :
    ∀ s a b, same (omegaExpr s a b)
      (Expr.sum fun k => metricExpr a k * complexExpr s k b) = true := by
  native_decide

private theorem stationaryCertificate :
    ∀ s a, same (Expr.sum fun k => omegaExpr s a k * leeVectorExpr s k)
      (metricExpr a 0 / zExpr s) = true := by
  native_decide

theorem actual_derivative_model {q : X} (hq : Domain q) (m a b c d : I) :
    derivativeComponent metric m a b c d q = eval q (derivativeModel m a b c d) :=
  (local_covariantDerivative hq m a b c d).trans (same_sound hq (derivativeCertificate m a b c d))

theorem lower_complex {q : X} (hq : Domain q) (s : Bool) (a b : I) :
    eval q (omegaExpr s a b) = ∑ k, metric q a k * complexStructure s q k b := by
  exact (same_sound hq (omegaLowerCertificate s a b)).trans (by
    simp only [eval_sum, eval_mul, metric, complexStructure])

theorem stationary_lower {q : X} (hq : Domain q) (s : Bool) (a : I) :
    (∑ k, eval q (omegaExpr s a k) * eval q (leeVectorExpr s k)) =
      metric q a 0 / eval q (zExpr s) := by
  calc
    _ = eval q (metricExpr a 0 / zExpr s) := by
      simpa only [eval_sum, eval_mul] using same_sound hq (stationaryCertificate s a)
    _ = _ := eval_mul q (metricExpr a 0) (zExpr s)⁻¹

end KKM.Kerr

#print axioms KKM.Kerr.actual_derivative_model
