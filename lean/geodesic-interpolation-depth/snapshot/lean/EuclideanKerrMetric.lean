import KerrCoordinateExpr

/-! The Euclidean Kerr metric with m = 1 and a = 1/2, in coordinates
(t, r, x = cos θ, φ). The curvature uses the actual chart connection. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace KKM.Kerr

open Expr CoordinateMetricJet ShortGeodesicChart CoordinateRicci CoordinateCurvature

def radius : Expr := .coord 1
def latitude : Expr := .coord 2
def spin : Expr := .num (1 / 2)
def band : Expr := 1 - latitude * latitude
def radialBlock : Expr := radius * radius - spin * spin
def delta : Expr := radialBlock - 2 * radius
def sigma : Expr := radialBlock + spin * spin * band

/-- Components of the Boyer–Lindquist metric after setting x = cos θ. -/
def metricExpr (i j : I) : Expr :=
  let a := spin
  let Q := radialBlock
  let s := band
  if i = 0 ∧ j = 0 then (delta + a * a * s) / sigma
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a * s * (Q - delta) / sigma
  else if i = 3 ∧ j = 3 then s * (Q * Q + a * a * s * delta) / sigma
  else if i = 1 ∧ j = 1 then sigma / delta
  else if i = 2 ∧ j = 2 then sigma / s
  else 0

def inverseExpr (i j : I) : Expr :=
  let a := spin
  let Q := radialBlock
  let s := band
  if i = 0 ∧ j = 0 then (Q * Q / delta + a * a * s) / sigma
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then (a - a * Q / delta) / sigma
  else if i = 3 ∧ j = 3 then (a * a / delta + s⁻¹) / sigma
  else if i = 1 ∧ j = 1 then delta / sigma
  else if i = 2 ∧ j = 2 then s / sigma
  else 0

noncomputable def metric (x : X) : Mat I := fun i j => eval x (metricExpr i j)
private noncomputable def inverse (x : X) : Mat I := fun i j => eval x (inverseExpr i j)

def testQ : I → ℚ := ![0, 4, 1/2, 0]
noncomputable def testPoint : X := fun i => (testQ i : ℝ)

def Exterior (x : X) : Prop := 0 < eval x sigma ∧ 0 < eval x delta ∧ 0 < eval x band

theorem test_exterior : Exterior testPoint := by
  norm_num [Exterior, testPoint, testQ, sigma, delta, radialBlock, band, radius, latitude, spin,
    eval, Matrix.cons_val_two]

theorem good_radial (x : X) : definedAt x radialBlock :=
  definedAt_sub (definedAt_mul (definedAt_coord x 1) (definedAt_coord x 1))
    (definedAt_mul (definedAt_num x _) (definedAt_num x _))

theorem good_band (x : X) : definedAt x band :=
  definedAt_sub (definedAt_nat x 1) (definedAt_mul (definedAt_coord x 2) (definedAt_coord x 2))

theorem good_sigma (x : X) : definedAt x sigma :=
  definedAt_add (good_radial x)
    (definedAt_mul (definedAt_mul (definedAt_num x _) (definedAt_num x _)) (good_band x))

theorem good_delta (x : X) : definedAt x delta :=
  definedAt_sub (good_radial x) (definedAt_mul (definedAt_nat x 2) (definedAt_coord x 1))

theorem exterior_near {x : X} (hx : Exterior x) : ∀ᶠ y in 𝓝 x, Exterior y := by
  have h₁ := (smooth (n := 0) (good_sigma x)).continuousAt.eventually (lt_mem_nhds hx.1)
  have h₂ := (smooth (n := 0) (good_delta x)).continuousAt.eventually (lt_mem_nhds hx.2.1)
  have h₃ := (smooth (n := 0) (good_band x)).continuousAt.eventually (lt_mem_nhds hx.2.2)
  exact h₁.and (h₂.and h₃)

theorem good_metric {x : X} (hx : Exterior x) (i j : I) : definedAt x (metricExpr i j) := by
  have ha : definedAt x spin := trivial
  have hd := good_delta x
  have hs := good_band x
  have hq := good_radial x
  have hσ := good_sigma x
  have haas := definedAt_mul (definedAt_mul ha ha) hs
  unfold metricExpr
  dsimp only
  split
  · exact definedAt_div (definedAt_add hd haas) hσ hx.1.ne'
  split
  · exact definedAt_div (definedAt_mul (definedAt_mul ha hs) (definedAt_sub hq hd)) hσ hx.1.ne'
  split
  · exact definedAt_div (definedAt_mul hs (definedAt_add (definedAt_mul hq hq)
      (definedAt_mul haas hd))) hσ hx.1.ne'
  split
  · exact definedAt_div hσ hd hx.2.1.ne'
  split
  · exact definedAt_div hσ hs hx.2.2.ne'
  · trivial

theorem good_inverse {x : X} (hx : Exterior x) (i j : I) : definedAt x (inverseExpr i j) := by
  have ha : definedAt x spin := trivial
  have hd := good_delta x
  have hs := good_band x
  have hq := good_radial x
  have hσ := good_sigma x
  have haa := definedAt_mul ha ha
  unfold inverseExpr
  dsimp only
  split
  · exact definedAt_div (definedAt_add (definedAt_div (definedAt_mul hq hq) hd hx.2.1.ne')
      (definedAt_mul haa hs)) hσ hx.1.ne'
  split
  · exact definedAt_div (definedAt_sub ha (definedAt_div (definedAt_mul ha hq) hd hx.2.1.ne'))
      hσ hx.1.ne'
  split
  · exact definedAt_div (definedAt_add (definedAt_div haa hd hx.2.1.ne')
      (definedAt_inv hs hx.2.2.ne')) hσ hx.1.ne'
  split
  · exact definedAt_div hd hσ hx.1.ne'
  split
  · exact definedAt_div hs hσ hx.1.ne'
  · trivial

theorem metric_smooth {x : X} (hx : Exterior x) (i j : I) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y => metric y i j) x := smooth (good_metric hx i j)

private theorem eval_sigma (x : X) :
    eval x sigma = eval x radialBlock + eval x spin * eval x spin * eval x band := by
  simp [sigma]

private theorem eval_div (x : X) (a b : Expr) :
    eval x (a / b) = eval x a / eval x b := by
  change eval x (a * b⁻¹) = _
  simp [div_eq_mul_inv]

set_option maxHeartbeats 1400000 in
private theorem metric_mul_inverse {x : X} (hx : Exterior x) : metric x * inverse x = 1 := by
  have hD := hx.2.1.ne'
  have hS := hx.2.2.ne'
  have hρ := hx.1.ne'
  have he := eval_sigma x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, metric,
      inverse, metricExpr, inverseExpr, eval_div] <;>
    field_simp [hD, hS, hρ] <;> (try rw [he]) <;> ring

theorem metric_nonsing_inv {x : X} (hx : Exterior x) : (metric x)⁻¹ = inverse x := by
  have h := metric_mul_inverse hx
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at he
  have hu : IsUnit (metric x).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (he.trans_ne one_ne_zero))
  calc
    (metric x)⁻¹ = (metric x)⁻¹ * (metric x * inverse x) := by rw [h, Matrix.mul_one]
    _ = inverse x := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

private theorem kerr_metric_form (x v : X) :
    dotProduct v (metric x *ᵥ v) =
      eval x delta / eval x sigma * (v 0 - eval x spin * eval x band * v 3) ^ 2 +
      eval x band / eval x sigma * (eval x spin * v 0 + eval x radialBlock * v 3) ^ 2 +
      eval x sigma / eval x delta * (v 1)^2 + eval x sigma / eval x band * (v 2)^2 := by
  simp (disch := decide) [dotProduct, Matrix.mulVec, Fin.sum_univ_four, metric, metricExpr, eval_div]
  ring

theorem metric_posDef {x : X} (hx : Exterior x) : (metric x).PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [Matrix.conjTranspose_apply, metric, metricExpr]
  · intro v hv
    have hA : 0 < eval x delta / eval x sigma := div_pos hx.2.1 hx.1
    have hB : 0 < eval x band / eval x sigma := div_pos hx.2.2 hx.1
    have hC : 0 < eval x sigma / eval x delta := div_pos hx.1 hx.2.1
    have hD : 0 < eval x sigma / eval x band := div_pos hx.1 hx.2.2
    rw [show star v = v from star_trivial _, kerr_metric_form]
    by_contra! hn
    have eqZero (u a b c : ℝ) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
        (hh : u * (v 0 - eval x spin * eval x band * v 3)^2 + a + b + c ≤ 0) :
        v 0 - eval x spin * eval x band * v 3 = 0 := by
      by_contra hne
      have h := mul_pos hu (sq_pos_of_ne_zero hne)
      linarith only [ha, hb, hc, hh, h]
    have h₀ := eqZero _ _ _ _ hA (mul_nonneg hB.le (sq_nonneg _))
      (mul_nonneg hC.le (sq_nonneg _)) (mul_nonneg hD.le (sq_nonneg _)) hn
    have h₃ : eval x spin * v 0 + eval x radialBlock * v 3 = 0 := by
      by_contra hne
      have h := mul_pos hB (sq_pos_of_ne_zero hne)
      rw [h₀] at hn
      norm_num at hn
      linarith only [hn, h, mul_nonneg hC.le (sq_nonneg (v 1)), mul_nonneg hD.le (sq_nonneg (v 2))]
    have hv₃ : v 3 = 0 := by
      have hh : eval x sigma * v 3 = 0 := by
        rw [eval_sigma]
        linear_combination h₃ - eval x spin * h₀
      exact (mul_eq_zero.mp hh).resolve_left hx.1.ne'
    have hv₀ : v 0 = 0 := by simpa [hv₃] using h₀
    have hv₁ : v 1 = 0 := by
      by_contra hne
      have h := mul_pos hC (sq_pos_of_ne_zero hne)
      rw [h₀, h₃] at hn
      norm_num at hn
      linarith only [hn, h, mul_nonneg hD.le (sq_nonneg (v 2))]
    have hv₂ : v 2 = 0 := by
      by_contra hne
      have h := mul_pos hD (sq_pos_of_ne_zero hne)
      rw [h₀, h₃, hv₁] at hn
      norm_num at hn
      linarith only [hn, h]
    apply hv
    funext i
    fin_cases i <;> assumption

def symbolExpr (k i j : I) : Expr :=
  Expr.sum (fun l => inverseExpr k l *
      (diff i (metricExpr j l) + diff j (metricExpr i l) - diff l (metricExpr i j))) / 2

theorem good_symbol {x : X} (hx : Exterior x) (k i j : I) : definedAt x (symbolExpr k i j) :=
  definedAt_div (definedAt_sum fun l => definedAt_mul (good_inverse hx k l)
    (definedAt_sub (definedAt_add (definedAt_partial (good_metric hx j l) i)
      (definedAt_partial (good_metric hx i l) j)) (definedAt_partial (good_metric hx i j) l)))
    trivial (by change ((2 : ℚ) : ℝ) ≠ 0; norm_num)

theorem symbol_eq {x : X} (hx : Exterior x) (k i j : I) :
    christoffelEntry metric k i j x = eval x (symbolExpr k i j) := by
  rw [christoffelEntry, metric_nonsing_inv hx]
  simp only [symbolExpr, eval_div, eval_sum, eval_nat, eval_mul, eval_add, eval_sub, inverse]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  change D i (fun y => eval y (metricExpr j l)) x + D j (fun y => eval y (metricExpr i l)) x -
    D l (fun y => eval y (metricExpr i j)) x = _
  rw [D_eval (good_metric hx j l), D_eval (good_metric hx i l), D_eval (good_metric hx i j)]

theorem D_symbol_eq {x : X} (hx : Exterior x) (m k i j : I) :
    D m (christoffelEntry metric k i j) x = eval x (diff m (symbolExpr k i j)) := by
  exact ((D_congr m ((exterior_near hx).mono fun _ h => symbol_eq h k i j)).self_of_nhds).trans
    (D_eval (good_symbol hx k i j) m)

def curvatureExpr (a b c d : I) : Expr :=
  Expr.sum fun k => metricExpr c k *
    (diff a (symbolExpr k b d) - diff b (symbolExpr k a d) +
    (Expr.sum fun l => symbolExpr k a l * symbolExpr l b d -
      symbolExpr k b l * symbolExpr l a d))

theorem good_curvature {x : X} (hx : Exterior x) (a b c d : I) :
    definedAt x (curvatureExpr a b c d) :=
  definedAt_sum fun k => definedAt_mul (good_metric hx c k)
    (definedAt_add (definedAt_sub (definedAt_partial (good_symbol hx k b d) a)
      (definedAt_partial (good_symbol hx k a d) b))
      (definedAt_sum fun l => definedAt_sub (definedAt_mul (good_symbol hx k a l) (good_symbol hx l b d))
        (definedAt_mul (good_symbol hx k b l) (good_symbol hx l a d))))

theorem curvature_eq {x : X} (hx : Exterior x) (a b c d : I) :
    component metric a b c d x = eval x (curvatureExpr a b c d) := by
  have hΓ := (metricChristoffel_contDiffAt (metric_posDef hx)
    (fun i j => metric_smooth hx i j 2)).differentiableAt (by norm_num)
  rw [component, metricPairing_eq_dotProduct, axis, single_dotProduct, one_mul]
  change (∑ k, metric x c k * riemann (metricChristoffel metric) x (axis a) (axis b) (axis d) k) = _
  simp only [curvatureExpr, eval_sum, eval_mul, eval_sub, eval_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [← curvature_apply hΓ]
  simp only [curvature, connection, matrixD, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  simp only [D_symbol_eq hx, symbol_eq hx, metric, Finset.sum_sub_distrib]
  ring

def covDerivativeExpr (m a b c d : I) : Expr :=
  diff m (curvatureExpr a b c d) -
    (Expr.sum fun k => symbolExpr k m a * curvatureExpr k b c d +
      symbolExpr k m b * curvatureExpr a k c d + symbolExpr k m c * curvatureExpr a b k d +
      symbolExpr k m d * curvatureExpr a b c k)

theorem covDerivative_eq {x : X} (hx : Exterior x) (m a b c d : I) :
    derivativeComponent metric m a b c d x = eval x (covDerivativeExpr m a b c d) := by
  have h := (D_congr m ((exterior_near hx).mono fun _ h => curvature_eq h a b c d)).self_of_nhds
  rw [derivativeComponent, h, D_eval (good_curvature hx a b c d)]
  simp only [covDerivativeExpr, eval_sub, eval_sum, eval_add, eval_mul, symbol_eq hx, curvature_eq hx]

end KKM.Kerr

#print axioms KKM.Kerr.covDerivative_eq
