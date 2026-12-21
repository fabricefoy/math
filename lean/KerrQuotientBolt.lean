import KerrQuotientFlows

open Set
open scoped Matrix
open KKM KKM.Kerr KKM.CoordinateMetricJet

namespace KKM.KerrQuotient

private theorem eval_div' (x : X) (a b : Expr) :
    Expr.eval x (a / b) = Expr.eval x a / Expr.eval x b := by
  change Expr.eval x (a * b⁻¹) = _
  simp [div_eq_mul_inv]

/-- The metric coefficients depend only on r and x, so the tensor descends
through both angular identifications. -/
theorem metric_depends (x y : X) (hr : x 1 = y 1) (hx : x 2 = y 2) :
    metric x = metric y := by
  funext i j
  unfold metric metricExpr
  split_ifs <;> simp [eval_div', delta, sigma, radialBlock, radius, latitude, spin, band,
    Expr.eval, hr, hx]

theorem metric_descends (b d ω : ℝ) (x y : X) (h : project b d ω x = project b d ω y) :
    metric x = metric y := by
  obtain ⟨m, n, _, hr, hx, _⟩ := (project_eq_iff b d ω x y).mp h
  exact metric_depends x y hr hx

theorem metric_stationary (x : X) (s : ℝ) :
    metric (x + s • axis (0 : Fin 4)) = metric x := by
  apply metric_depends <;> simp [axis]

/-- The putative bolt in the radial coordinate, away from the rotation axis.
This algebra does not construct the completion. -/
noncomputable def boltPoint (x : ℝ) : X := ![0, rPlus, x, 0]

theorem delta_at_bolt (x : ℝ) : Expr.eval (boltPoint x) delta = 0 := by
  have h := boltQ_eq
  unfold boltQ at h
  norm_num [delta, radialBlock, radius, spin, Expr.eval, boltPoint, Matrix.cons_val_two]
  nlinarith

theorem bolt_null_generator (x : ℝ) (hx : 0 < 1 - x*x) :
    metric (boltPoint x) 0 3 - twist * metric (boltPoint x) 3 3 = 0 ∧
    metric (boltPoint x) 0 0 - 2 * twist * metric (boltPoint x) 0 3 +
      twist^2 * metric (boltPoint x) 3 3 = 0 := by
  have hd := delta_at_bolt x
  have hq : 0 < boltQ := by rw [boltQ_eq]; linarith [rPlus_gt]
  have hσ : boltQ + (1/2 : ℝ)^2 * (1 - x*x) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hq (mul_nonneg (sq_nonneg _) hx.le)).ne'
  have hd' : rPlus * rPlus - (1/2 : ℝ) * (1/2 : ℝ) - 2 * rPlus = 0 := by
    simpa [delta, radialBlock, radius, spin, Expr.eval, boltPoint] using hd
  have hq' : rPlus * rPlus - (1/2 : ℝ) * (1/2 : ℝ) = boltQ := by
    unfold boltQ
    ring
  have hrad : Expr.eval (boltPoint x) radialBlock = boltQ := by
    simpa [radialBlock, radius, spin, Expr.eval, boltPoint] using hq'
  have hs : Expr.eval (boltPoint x) sigma = boltQ + (1/2 : ℝ)^2 * (1 - x*x) := by
    simp [sigma, radialBlock, radius, spin, band, latitude, Expr.eval, boltPoint, hq',
      Matrix.cons_val_two]
    <;> unfold boltQ <;> ring
  have h00 : metric (boltPoint x) 0 0 =
      ((1/2 : ℝ)^2 * (1-x*x)) / (boltQ + (1/2 : ℝ)^2 * (1-x*x)) := by
    change Expr.eval (boltPoint x) ((delta + spin * spin * band) / sigma) = _
    rw [eval_div', Expr.eval_add, hd, hs]
    simp [spin, band, latitude, Expr.eval, boltPoint, Matrix.cons_val_two]
    <;> ring
  have h03 : metric (boltPoint x) 0 3 =
      ((1/2 : ℝ) * (1-x*x) * boltQ) / (boltQ + (1/2 : ℝ)^2 * (1-x*x)) := by
    change Expr.eval (boltPoint x) (spin * band * (radialBlock - delta) / sigma) = _
    rw [eval_div', Expr.eval_mul, Expr.eval_mul, Expr.eval_sub, hd, hrad, hs]
    simp [spin, band, latitude, Expr.eval, boltPoint, Matrix.cons_val_two]
  have h33 : metric (boltPoint x) 3 3 =
      ((1-x*x) * boltQ^2) / (boltQ + (1/2 : ℝ)^2 * (1-x*x)) := by
    change Expr.eval (boltPoint x) (band * (radialBlock * radialBlock +
      spin * spin * band * delta) / sigma) = _
    simp only [eval_div', Expr.eval_mul, Expr.eval_add, hrad, hd, hs]
    simp [spin, band, latitude, Expr.eval, boltPoint, Matrix.cons_val_two]
    <;> ring
  rw [h00, h03, h33]
  unfold twist
  constructor <;> field_simp <;> ring

/-- The period is the inverse surface-gravity factor times 2π. -/
theorem period_normalization : period * ((rPlus - 1) / boltQ) = 2 * Real.pi := by
  have hq : boltQ ≠ 0 := (by rw [boltQ_eq]; linarith [rPlus_gt] : 0 < boltQ).ne'
  have hr : rPlus - 1 ≠ 0 := (sub_pos.mpr rPlus_gt).ne'
  unfold period
  field_simp

#print axioms metric_descends
#print axioms metric_stationary
#print axioms bolt_null_generator
#print axioms period_normalization
end KKM.KerrQuotient
