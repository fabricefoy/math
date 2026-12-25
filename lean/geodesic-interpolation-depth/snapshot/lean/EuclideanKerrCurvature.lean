import EuclideanKerrMetric

/-! Exact chiral curvature and first covariant derivative at the Kerr test point.
The sign is the one used by CoordinateMetricJet.component. -/

open scoped BigOperators Matrix

namespace KKM.Kerr

open Expr CoordinateMetricJet CoordinateRicci

def zExpr (plus : Bool) : Expr :=
  if plus then radius - spin * latitude else radius + spin * latitude

/-- A signed coordinate volume entry in the orientation (t,r,x,φ). -/
def volume (a b c d : I) : Expr :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else if ((if b < a then 1 else 0 : ℕ) + (if c < a then 1 else 0) +
           (if d < a then 1 else 0) + (if c < b then 1 else 0) +
           (if d < b then 1 else 0) + (if d < c then 1 else 0)) % 2 = 0
    then sigma else -sigma

private def omegaUpper (plus : Bool) (i j : I) : Expr :=
  let sign : Expr := if plus then 1 else -1
  if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 3 then spin * band
  else if i = 0 ∧ j = 2 then -sign * spin
  else if i = 2 ∧ j = 3 then sign * radialBlock
  else 0

/-- The unnormalized principal forms in the two chiral spaces. -/
def omegaExpr (plus : Bool) (i j : I) : Expr :=
  if i ≤ j then omegaUpper plus i j else -omegaUpper plus j i

private theorem good_ite {q : X} {p : Prop} [Decidable p] {a b : Expr}
    (ha : definedAt q a) (hb : definedAt q b) :
    definedAt q (if p then a else b) := by split <;> assumption

theorem good_volume (q : X) (a b c d : I) : definedAt q (volume a b c d) :=
  good_ite (definedAt_num q 0) (good_ite (good_sigma q) (definedAt_neg (good_sigma q)))

private theorem good_omegaUpper (q : X) (s : Bool) (i j : I) :
    definedAt q (omegaUpper s i j) := by
  have ha : definedAt q spin := trivial
  have hs : definedAt q (if s then (1 : Expr) else -1) := by cases s <;> trivial
  unfold omegaUpper
  dsimp only
  split
  · trivial
  split
  · exact definedAt_mul ha (good_band q)
  split
  · exact definedAt_mul (definedAt_neg hs) ha
  split
  · exact definedAt_mul hs (good_radial q)
  · trivial

theorem good_omega (q : X) (s : Bool) (i j : I) : definedAt q (omegaExpr s i j) := by
  unfold omegaExpr
  split
  · exact good_omegaUpper q s i j
  · exact definedAt_neg (good_omegaUpper q s j i)

def alphaExpr (plus : Bool) : Expr :=
  ((zExpr plus) * (zExpr plus) * (zExpr plus))⁻¹

/-- Chiral candidate for the lowered curvature tensor. -/
def chiralExpr (a b c d : I) : Expr :=
  let ap := alphaExpr true
  let am := alphaExpr false
  let G := metricExpr a c * metricExpr b d - metricExpr a d * metricExpr b c
  (-(ap + am) * G - (ap - am) * volume a b c d +
    3 * (ap * omegaExpr true a b * omegaExpr true c d +
      am * omegaExpr false a b * omegaExpr false c d)) / 2

/-- The chiral candidate with the actual connection applied in all four slots. -/
def chiralCovDerivativeExpr (m a b c d : I) : Expr :=
  diff m (chiralExpr a b c d) -
    (Expr.sum fun k => symbolExpr k m a * chiralExpr k b c d +
      symbolExpr k m b * chiralExpr a k c d + symbolExpr k m c * chiralExpr a b k d +
      symbolExpr k m d * chiralExpr a b c k)

set_option maxRecDepth 8192 in
private theorem rational_curvature_check :
    ∀ a b c d, eval testQ (curvatureExpr a b c d) = eval testQ (chiralExpr a b c d) := by
  native_decide

set_option maxRecDepth 8192 in
private theorem rational_partial_check :
    ∀ m a b c d, eval testQ (diff m (curvatureExpr a b c d)) =
      eval testQ (diff m (chiralExpr a b c d)) := by
  native_decide

/-- Chiral curvature obtained from the actual Kerr metric at the test point. -/
theorem actual_curvature (a b c d : I) :
    component metric a b c d testPoint = eval testPoint (chiralExpr a b c d) := by
  rw [curvature_eq test_exterior]
  simpa only [← eval_real_rat] using congrArg (fun q : ℚ => (q : ℝ))
    (rational_curvature_check a b c d)

/-- First covariant derivative from the actual Kerr metric, with the four
coordinate-frame connection terms. -/
theorem actual_covariantDerivative (m a b c d : I) :
    derivativeComponent metric m a b c d testPoint =
      eval testPoint (chiralCovDerivativeExpr m a b c d) := by
  rw [covDerivative_eq test_exterior]
  have hR (i j k l : I) : eval testPoint (curvatureExpr i j k l) =
      eval testPoint (chiralExpr i j k l) := by
    simpa only [← eval_real_rat] using congrArg (fun q : ℚ => (q : ℝ))
      (rational_curvature_check i j k l)
  have hD : eval testPoint (diff m (curvatureExpr a b c d)) =
      eval testPoint (diff m (chiralExpr a b c d)) := by
    simpa only [← eval_real_rat] using congrArg (fun q : ℚ => (q : ℝ))
      (rational_partial_check m a b c d)
  simp only [covDerivativeExpr, chiralCovDerivativeExpr, eval_sub, eval_add,
    eval_sum, eval_mul, hR, hD]

/-- Principal complex structures in the rational chart. -/
def complexExpr (plus : Bool) (k l : I) : Expr :=
  let sign : Expr := if plus then 1 else -1
  if k = 0 ∧ l = 1 then radialBlock / delta
  else if k = 3 ∧ l = 1 then -spin / delta
  else if k = 1 ∧ l = 0 then -delta / sigma
  else if k = 1 ∧ l = 3 then delta * spin * band / sigma
  else if k = 0 ∧ l = 2 then -sign * spin
  else if k = 3 ∧ l = 2 then -sign / band
  else if k = 2 ∧ l = 0 then sign * band * spin / sigma
  else if k = 2 ∧ l = 3 then sign * band * radialBlock / sigma
  else 0

def leeExpr (plus : Bool) (i : I) : Expr :=
  if i = 1 then (zExpr plus)⁻¹
  else if i = 2 then (if plus then -spin else spin) / zExpr plus
  else 0

def leeVectorExpr (plus : Bool) (k : I) : Expr :=
  Expr.sum fun l => inverseExpr k l * leeExpr plus l

def covJExpr (plus : Bool) (m k l : I) : Expr :=
  diff m (complexExpr plus k l) +
    (Expr.sum fun i => symbolExpr k m i * complexExpr plus i l -
      complexExpr plus k i * symbolExpr i m l)

def conformalJExpr (plus : Bool) (m k l : I) : Expr :=
  (if k = m then Expr.sum fun i => leeExpr plus i * complexExpr plus i l else 0) -
    (Expr.sum fun i => metricExpr m i * complexExpr plus i l) * leeVectorExpr plus k -
    leeExpr plus l * complexExpr plus k m +
    metricExpr m l * (Expr.sum fun i => complexExpr plus k i * leeVectorExpr plus i)

private theorem good_J {x : X} (hx : Exterior x) (s : Bool) (k i : I) :
    definedAt x (complexExpr s k i) := by
  have ha : definedAt x spin := trivial
  have hq : definedAt x radialBlock := good_radial x
  have hsign : definedAt x (if s then (1 : Expr) else -1) := by cases s <;> trivial
  unfold complexExpr
  dsimp only
  split
  · exact definedAt_div hq (good_delta x) hx.2.1.ne'
  split
  · exact definedAt_div (definedAt_neg ha) (good_delta x) hx.2.1.ne'
  split
  · exact definedAt_div (definedAt_neg (good_delta x)) (good_sigma x) hx.1.ne'
  split
  · exact definedAt_div (definedAt_mul (definedAt_mul (good_delta x) ha) (good_band x))
      (good_sigma x) hx.1.ne'
  split
  · exact definedAt_mul (definedAt_neg hsign) ha
  split
  · exact definedAt_div (definedAt_neg hsign) (good_band x) hx.2.2.ne'
  split
  · exact definedAt_div (definedAt_mul (definedAt_mul hsign (good_band x)) ha)
      (good_sigma x) hx.1.ne'
  split
  · exact definedAt_div (definedAt_mul (definedAt_mul hsign (good_band x)) hq)
      (good_sigma x) hx.1.ne'
  · trivial

private theorem rational_covJ_check :
    ∀ s m k l, eval testQ (covJExpr s m k l) = eval testQ (conformalJExpr s m k l) := by
  native_decide

private theorem rational_stationary_check :
    ∀ s k, eval testQ (Expr.sum fun l => complexExpr s k l *
      (zExpr s * leeVectorExpr s l)) = if k = 0 then (1 : ℚ) else 0 := by
  native_decide

noncomputable def complexStructure (s : Bool) (x : X) : Mat I := fun k l => eval x (complexExpr s k l)

/-- Coordinate formula for the actual covariant derivative of the principal structures. -/
theorem nablaJ_eq {q : X} (hq : Exterior q) (s : Bool) (m k l : I) :
    (matrixD m (complexStructure s) q + connection metric m q * complexStructure s q -
      complexStructure s q * connection metric m q) k l = eval q (covJExpr s m k l) := by
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, connection, matrixD,
    complexStructure, D_eval (good_J hq s k l), symbol_eq hq,
    covJExpr, eval_add, eval_sub, eval_mul, eval_sum, Finset.sum_sub_distrib]
  ring

/-- The actual coordinate covariant derivative of the principal structures
agrees with the conformal connection formula at the Kerr test point. -/
theorem actual_nablaJ (s : Bool) (m k l : I) :
    (matrixD m (complexStructure s) testPoint + connection metric m testPoint * complexStructure s testPoint -
      complexStructure s testPoint * connection metric m testPoint) k l =
        eval testPoint (conformalJExpr s m k l) := by
  rw [nablaJ_eq test_exterior]
  simpa only [← eval_real_rat] using congrArg (fun q : ℚ => (q : ℝ))
    (rational_covJ_check s m k l)

/-- Applying either principal structure to the metric gradient of z gives
the same coordinate stationary vector at the test point. -/
theorem actual_stationary (s : Bool) (k : I) :
    (∑ l, complexStructure s testPoint k l * eval testPoint (zExpr s * leeVectorExpr s l)) =
      axis 0 k := by
  simp only [complexStructure, ← eval_mul, ← eval_sum]
  change eval (fun i => (testQ i : ℝ))
    (Expr.sum fun l => complexExpr s k l * (zExpr s * leeVectorExpr s l)) = _
  rw [eval_real_rat, rational_stationary_check s k]
  by_cases h : k = 0
  · subst k
    simp [axis, Pi.single_apply]
  · simp [axis, Pi.single_apply, h, Ne.symm h]

end KKM.Kerr

#print axioms KKM.Kerr.actual_curvature
#print axioms KKM.Kerr.actual_covariantDerivative
#print axioms KKM.Kerr.actual_nablaJ
#print axioms KKM.Kerr.actual_stationary
