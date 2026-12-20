import KerrCoordinateExpr

/-! Chen–Teo's chart metric at the fixed instanton parameters used in the
three-point hull theorem. The rational expression language gives certified
coordinate derivatives of the actual real metric. -/

open Filter
open scoped BigOperators Matrix Topology

namespace ChenTeo

open KKM.Kerr (Expr I X)
open KKM.Kerr.Expr
open KKM CoordinateMetricJet ShortGeodesicChart CoordinateCurvature CoordinateRicci

def coordX : Expr := .coord 0
def coordY : Expr := .coord 1
def nu : Expr := .num (-18 / 25)
def root1 : Expr := .num (-39 / 25)
def root3 : Expr := .num (-65 / 72)
def a1 : Expr := root1 * root3
def a3 : Expr := 1 - root1 - root3

def quartic (z : Expr) : Expr := (z - root1) * (z + 1) * (z - root3) * z
def XX : Expr := quartic coordX
def YY : Expr := quartic coordY
def sep : Expr := coordX - coordY
def sep3 : Expr := sep * sep * sep

def F : Expr := XX * (coordY * coordY) - (coordX * coordX) * YY

def H : Expr :=
  (nu * coordX + coordY) *
    ((nu * coordX - coordY) * (a1 - a3 * coordX * coordY) +
      2 * (1 - nu) * (coordX * coordX) * (coordY * coordY))

def G : Expr :=
  let x2 := coordX * coordX
  let y2 := coordY * coordY
  XX * (2 * a3 * nu * (y2 * coordY) + (2 * nu - 1) * (y2 * y2)) -
    (2 * a1 * nu * coordX + nu * nu * (x2 * x2)) * YY

def baseX : Expr := H / (sep3 * XX)
def baseY : Expr := -H / (sep3 * YY)
def fiber : Expr := F / (H * sep)
def shear : Expr := G / F
def transverse : Expr := -(H * XX * YY) / (sep3 * F)

def metricExpr (i j : I) : Expr :=
  if i = 0 ∧ j = 0 then baseX
  else if i = 1 ∧ j = 1 then baseY
  else if i = 2 ∧ j = 2 then fiber
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then fiber * shear
  else if i = 3 ∧ j = 3 then fiber * shear * shear + transverse
  else 0

def inverseExpr (i j : I) : Expr :=
  if i = 0 ∧ j = 0 then baseX⁻¹
  else if i = 1 ∧ j = 1 then baseY⁻¹
  else if i = 2 ∧ j = 2 then fiber⁻¹ + shear * shear / transverse
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -shear / transverse
  else if i = 3 ∧ j = 3 then transverse⁻¹
  else 0

noncomputable def metric (x : X) : Mat I := fun i j => eval x (metricExpr i j)
private noncomputable def inverse (x : X) : Mat I := fun i j => eval x (inverseExpr i j)

def pointQ : I → ℚ := ![-19/20, -5/4, 0, 0]
noncomputable def point : X := fun i => (pointQ i : ℝ)

def Domain (x : X) : Prop :=
  0 < eval x XX ∧ eval x YY < 0 ∧ 0 < eval x sep ∧ 0 < eval x H ∧ 0 < eval x F

theorem point_domain : Domain point := by
  norm_num [Domain, point, pointQ, XX, YY, sep, H, F, nu, a1, a3, quartic, root1, root3,
    coordX, coordY, eval, Matrix.cons_val_two]

private theorem eval_div (x : X) (a b : Expr) :
    eval x (a / b) = eval x a / eval x b := by
  change eval x (a * b⁻¹) = _
  simp [div_eq_mul_inv]

macro "defined_poly" : tactic =>
  `(tactic| repeat first
    | exact definedAt_coord _ _
    | exact definedAt_num _ _
    | exact definedAt_nat _ _
    | apply definedAt_add
    | apply definedAt_sub
    | apply definedAt_mul)

private theorem good_XX (x : X) : definedAt x XX := by
  unfold XX quartic coordX root1 root3
  defined_poly

private theorem good_YY (x : X) : definedAt x YY := by
  unfold YY quartic coordY root1 root3
  defined_poly

private theorem good_sep (x : X) : definedAt x sep := by
  unfold sep coordX coordY
  defined_poly

private theorem good_H (x : X) : definedAt x H := by
  unfold H nu coordX coordY a1 a3 root1 root3
  defined_poly

private theorem good_F (x : X) : definedAt x F :=
  definedAt_sub (definedAt_mul (good_XX x) (definedAt_mul (definedAt_coord x 1) (definedAt_coord x 1)))
    (definedAt_mul (definedAt_mul (definedAt_coord x 0) (definedAt_coord x 0)) (good_YY x))

private theorem good_G (x : X) : definedAt x G := by
  unfold G nu coordX coordY a1 a3 root1 root3
  dsimp only
  apply definedAt_sub
  · apply definedAt_mul (good_XX x)
    defined_poly
  · apply definedAt_mul _ (good_YY x)
    defined_poly

theorem domain_near {x : X} (hx : Domain x) : ∀ᶠ y in 𝓝 x, Domain y :=
  ((smooth (n := 0) (good_XX x)).continuousAt.eventually (lt_mem_nhds hx.1)).and
    (((smooth (n := 0) (good_YY x)).continuousAt.eventually (gt_mem_nhds hx.2.1)).and
    (((smooth (n := 0) (good_sep x)).continuousAt.eventually (lt_mem_nhds hx.2.2.1)).and
    (((smooth (n := 0) (good_H x)).continuousAt.eventually (lt_mem_nhds hx.2.2.2.1)).and
    ((smooth (n := 0) (good_F x)).continuousAt.eventually (lt_mem_nhds hx.2.2.2.2)))))

private theorem good_sep3 (x : X) : definedAt x sep3 :=
  definedAt_mul (definedAt_mul (good_sep x) (good_sep x)) (good_sep x)

private theorem sep3_pos {x : X} (hx : Domain x) : 0 < eval x sep3 := by
  simpa [sep3] using mul_pos (mul_pos hx.2.2.1 hx.2.2.1) hx.2.2.1

private theorem baseX_pos {x : X} (hx : Domain x) : 0 < eval x baseX := by
  simpa [baseX, eval_div] using div_pos hx.2.2.2.1 (mul_pos (sep3_pos hx) hx.1)

private theorem baseY_pos {x : X} (hx : Domain x) : 0 < eval x baseY := by
  simpa [baseY, eval_div, neg_div, ← div_neg] using
    div_pos hx.2.2.2.1 (neg_pos.mpr (mul_neg_of_pos_of_neg (sep3_pos hx) hx.2.1))

private theorem fiber_pos {x : X} (hx : Domain x) : 0 < eval x fiber := by
  simpa [fiber, eval_div] using div_pos hx.2.2.2.2 (mul_pos hx.2.2.2.1 hx.2.2.1)

private theorem transverse_pos {x : X} (hx : Domain x) : 0 < eval x transverse := by
  simpa [transverse, eval_div] using div_pos
    (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hx.2.2.2.1 hx.1) hx.2.1))
    (mul_pos (sep3_pos hx) hx.2.2.2.2)

private theorem good_baseX {x : X} (hx : Domain x) : definedAt x baseX :=
  definedAt_div (good_H x) (definedAt_mul (good_sep3 x) (good_XX x))
    (by simpa using (mul_pos (sep3_pos hx) hx.1).ne')

private theorem good_baseY {x : X} (hx : Domain x) : definedAt x baseY :=
  definedAt_div (definedAt_neg (good_H x)) (definedAt_mul (good_sep3 x) (good_YY x))
    (by simpa using (mul_neg_of_pos_of_neg (sep3_pos hx) hx.2.1).ne)

private theorem good_fiber {x : X} (hx : Domain x) : definedAt x fiber :=
  definedAt_div (good_F x) (definedAt_mul (good_H x) (good_sep x))
    (by simpa using (mul_pos hx.2.2.2.1 hx.2.2.1).ne')

private theorem good_shear {x : X} (hx : Domain x) : definedAt x shear :=
  definedAt_div (good_G x) (good_F x) hx.2.2.2.2.ne'

private theorem good_transverse {x : X} (hx : Domain x) : definedAt x transverse :=
  definedAt_div (definedAt_neg (definedAt_mul (definedAt_mul (good_H x) (good_XX x)) (good_YY x)))
    (definedAt_mul (good_sep3 x) (good_F x))
    (by simpa using (mul_pos (sep3_pos hx) hx.2.2.2.2).ne')

theorem good_metric {x : X} (hx : Domain x) (i j : I) : definedAt x (metricExpr i j) := by
  unfold metricExpr
  split
  · exact good_baseX hx
  split
  · exact good_baseY hx
  split
  · exact good_fiber hx
  split
  · exact definedAt_mul (good_fiber hx) (good_shear hx)
  split
  · exact definedAt_add
      (definedAt_mul (definedAt_mul (good_fiber hx) (good_shear hx)) (good_shear hx))
      (good_transverse hx)
  · trivial

theorem good_inverse {x : X} (hx : Domain x) (i j : I) : definedAt x (inverseExpr i j) := by
  unfold inverseExpr
  split
  · exact definedAt_inv (good_baseX hx) (baseX_pos hx).ne'
  split
  · exact definedAt_inv (good_baseY hx) (baseY_pos hx).ne'
  split
  · exact definedAt_add (definedAt_inv (good_fiber hx) (fiber_pos hx).ne')
      (definedAt_div (definedAt_mul (good_shear hx) (good_shear hx))
        (good_transverse hx) (transverse_pos hx).ne')
  split
  · exact definedAt_div (definedAt_neg (good_shear hx))
      (good_transverse hx) (transverse_pos hx).ne'
  split
  · exact definedAt_inv (good_transverse hx) (transverse_pos hx).ne'
  · trivial

theorem metric_smooth {x : X} (hx : Domain x) (i j : I) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y => metric y i j) x := smooth (good_metric hx i j)

set_option maxHeartbeats 1800000 in
private theorem metric_mul_inverse {x : X} (hx : Domain x) : metric x * inverse x = 1 := by
  have hX := (baseX_pos hx).ne'
  have hY := (baseY_pos hx).ne'
  have hF := (fiber_pos hx).ne'
  have hT := (transverse_pos hx).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, metric,
      inverse, metricExpr, inverseExpr, eval_div, hX, hY] <;>
    field_simp [hF, hT] <;> ring

theorem metric_nonsing_inv {x : X} (hx : Domain x) : (metric x)⁻¹ = inverse x := by
  have h := metric_mul_inverse hx
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at he
  have hu : IsUnit (metric x).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (he.trans_ne one_ne_zero))
  calc
    (metric x)⁻¹ = (metric x)⁻¹ * (metric x * inverse x) := by rw [h, Matrix.mul_one]
    _ = inverse x := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

private theorem metric_form (x v : X) :
    dotProduct v (metric x *ᵥ v) =
      eval x baseX * (v 0)^2 + eval x baseY * (v 1)^2 +
        eval x fiber * (v 2 + eval x shear * v 3)^2 + eval x transverse * (v 3)^2 := by
  simp (disch := decide) [dotProduct, Matrix.mulVec, Fin.sum_univ_four, metric, metricExpr]
  ring

theorem metric_posDef {x : X} (hx : Domain x) : (metric x).PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [Matrix.conjTranspose_apply, metric, metricExpr]
  · intro v hv
    have hA := baseX_pos hx
    have hB := baseY_pos hx
    have hC := fiber_pos hx
    have hD := transverse_pos hx
    rw [show star v = v from star_trivial _, metric_form]
    by_contra! hn
    have nonneg (q : ℝ) {c : ℝ} (h : 0 < c) : 0 ≤ c * q^2 := mul_nonneg h.le (sq_nonneg q)
    have h₀ : v 0 = 0 := by
      by_contra h
      linarith only [mul_pos hA (sq_pos_of_ne_zero h), nonneg (v 1) hB,
        nonneg (v 2 + eval x shear * v 3) hC, nonneg (v 3) hD, hn]
    have h₁ : v 1 = 0 := by
      by_contra h
      linarith only [nonneg (v 0) hA, mul_pos hB (sq_pos_of_ne_zero h),
        nonneg (v 2 + eval x shear * v 3) hC, nonneg (v 3) hD, hn]
    have h₃ : v 3 = 0 := by
      by_contra h
      linarith only [nonneg (v 0) hA, nonneg (v 1) hB,
        nonneg (v 2 + eval x shear * v 3) hC, mul_pos hD (sq_pos_of_ne_zero h), hn]
    have h₂ : v 2 = 0 := by
      by_contra h
      rw [h₃, mul_zero, add_zero] at hn
      linarith only [nonneg (v 0) hA, nonneg (v 1) hB,
        mul_pos hC (sq_pos_of_ne_zero h), nonneg 0 hD, hn]
    apply hv
    funext i
    fin_cases i <;> assumption

def symbolExpr (k i j : I) : Expr :=
  Expr.sum (fun l => inverseExpr k l *
      (diff i (metricExpr j l) + diff j (metricExpr i l) - diff l (metricExpr i j))) / 2

theorem good_symbol {x : X} (hx : Domain x) (k i j : I) : definedAt x (symbolExpr k i j) :=
  definedAt_div (definedAt_sum fun l => definedAt_mul (good_inverse hx k l)
    (definedAt_sub (definedAt_add (definedAt_partial (good_metric hx j l) i)
      (definedAt_partial (good_metric hx i l) j)) (definedAt_partial (good_metric hx i j) l)))
    trivial (by change ((2 : ℚ) : ℝ) ≠ 0; norm_num)

theorem symbol_eq {x : X} (hx : Domain x) (k i j : I) :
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

theorem D_symbol_eq {x : X} (hx : Domain x) (m k i j : I) :
    D m (christoffelEntry metric k i j) x = eval x (diff m (symbolExpr k i j)) := by
  exact ((D_congr m ((domain_near hx).mono fun _ h => symbol_eq h k i j)).self_of_nhds).trans
    (D_eval (good_symbol hx k i j) m)

def curvatureExpr (a b c d : I) : Expr :=
  Expr.sum fun k => metricExpr c k *
    (diff a (symbolExpr k b d) - diff b (symbolExpr k a d) +
    (Expr.sum fun l => symbolExpr k a l * symbolExpr l b d -
      symbolExpr k b l * symbolExpr l a d))

theorem good_curvature {x : X} (hx : Domain x) (a b c d : I) :
    definedAt x (curvatureExpr a b c d) :=
  definedAt_sum fun k => definedAt_mul (good_metric hx c k)
    (definedAt_add (definedAt_sub (definedAt_partial (good_symbol hx k b d) a)
      (definedAt_partial (good_symbol hx k a d) b))
      (definedAt_sum fun l => definedAt_sub (definedAt_mul (good_symbol hx k a l) (good_symbol hx l b d))
        (definedAt_mul (good_symbol hx k b l) (good_symbol hx l a d))))

theorem curvature_eq {x : X} (hx : Domain x) (a b c d : I) :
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

theorem covDerivative_eq {x : X} (hx : Domain x) (m a b c d : I) :
    derivativeComponent metric m a b c d x = eval x (covDerivativeExpr m a b c d) := by
  have h := (D_congr m ((domain_near hx).mono fun _ h => curvature_eq h a b c d)).self_of_nhds
  rw [derivativeComponent, h, D_eval (good_curvature hx a b c d)]
  simp only [covDerivativeExpr, eval_sub, eval_sum, eval_add, eval_mul, symbol_eq hx, curvature_eq hx]


/-- The exact rational arrays used to construct the Jacobi certificate. -/
def metricQ (i j : I) : ℚ := eval pointQ (metricExpr i j)
def curvatureQ (a b c d : I) : ℚ := eval pointQ (curvatureExpr a b c d)
def derivativeQ (m a b c d : I) : ℚ := eval pointQ (covDerivativeExpr m a b c d)

theorem metric_at_point (i j : I) : metric point i j = (metricQ i j : ℝ) :=
  eval_real_rat _ _

theorem curvature_at_point (a b c d : I) :
    component metric a b c d point = (curvatureQ a b c d : ℝ) :=
  (curvature_eq point_domain a b c d).trans (eval_real_rat _ _)

theorem derivative_at_point (m a b c d : I) :
    derivativeComponent metric m a b c d point = (derivativeQ m a b c d : ℝ) :=
  (covDerivative_eq point_domain m a b c d).trans (eval_real_rat _ _)

end ChenTeo
