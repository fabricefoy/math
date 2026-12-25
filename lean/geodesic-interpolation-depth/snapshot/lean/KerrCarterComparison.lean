import KerrChordContraction

/-! The orthonormal comparison with the oriented transverse chord tests. -/

open scoped BigOperators Matrix

namespace KKM.Kerr

open CoordinateMetricJet ShortGeodesicChart Certificate Expr

private def minor (a b : X) (i j : I) : ℝ := a i * b j - a j * b i

/-- The determinant of the four displayed vectors in the Carter orientation. -/
def carterVolume (n v u w : X) : ℝ :=
  minor n v 0 1 * minor u w 2 3 - minor n v 0 2 * minor u w 1 3 +
  minor n v 0 3 * minor u w 1 2 + minor n v 1 2 * minor u w 0 3 -
  minor n v 1 3 * minor u w 0 2 + minor n v 2 3 * minor u w 0 1

theorem continuous_carterVolume (v : X) :
    Continuous (fun p : X × X × X => carterVolume p.1 v p.2.1 p.2.2) := by
  unfold carterVolume minor
  fun_prop

private theorem carterVolume_add (n v u w w' : X) :
    carterVolume n v u (w + w') = carterVolume n v u w + carterVolume n v u w' := by
  simp only [carterVolume, minor, Pi.add_apply]
  ring

private theorem carterVolume_sub (n v u w w' : X) :
    carterVolume n v u (w - w') = carterVolume n v u w - carterVolume n v u w' := by
  simp only [carterVolume, minor, Pi.sub_apply]
  ring

private theorem carterVolume_smul (n v u w : X) (c : ℝ) :
    carterVolume n v u (c • w) = c * carterVolume n v u w := by
  simp only [carterVolume, minor, Pi.smul_apply, smul_eq_mul]
  ring

/-- Testing against the normal gives a repeated column. -/
theorem carterVolume_repeat_normal (n u w : X) : carterVolume n n u w = 0 := by
  unfold carterVolume minor
  ring

theorem carterVolume_sub_normal (n v u w : X) (r : ℝ) :
    carterVolume n (v - r • n) u w = carterVolume n v u w := by
  simp only [carterVolume, minor, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem standardJ_skew (s : Bool) (a b : X) :
    dotProduct a (standardJ s *ᵥ b) = -dotProduct (standardJ s *ᵥ a) b := by
  cases s <;> simp (disch := decide) [dotProduct, Matrix.mulVec, standardJ, Fin.sum_univ_four] <;> ring

/-- Hodge identity with the explicit orientation of the Carter frame.
The relative minus sign is the difference of the two chiralities. -/
private theorem carter_hodge_raw (s : Bool) (n v u : X) :
    dotProduct v (standardJ s *ᵥ u) * dotProduct n n =
      (if s then (1 : ℝ) else -1) * carterVolume n v u (standardJ s *ᵥ n) +
      dotProduct v n * dotProduct n (standardJ s *ᵥ u) -
      dotProduct u n * dotProduct n (standardJ s *ᵥ v) := by
  cases s <;>
    simp (disch := decide) [carterVolume, minor, standardJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

theorem carter_hodge (s : Bool) (n v u : X)
    (hn : dotProduct n n = 1) (hv : dotProduct v n = 0) (hu : dotProduct u n = 0) :
    dotProduct v (standardJ s *ᵥ u) =
      (if s then (1 : ℝ) else -1) * carterVolume n v u (standardJ s *ᵥ n) := by
  simpa only [hn, hv, hu, mul_one, zero_mul, add_zero, sub_zero] using carter_hodge_raw s n v u

/-- The two signed projectors in the first transverse test. The scalar
part of the Weyl compression drops out of the determinant. -/
noncomputable def axisProjector (q n u : X) : X :=
  let rp := standardJ true *ᵥ n
  let rm := standardJ false *ᵥ n
  (3 * alpha true q * dotProduct rp u) • rp - (3 * alpha false q * dotProduct rm u) • rm

/-- The actual curvature contraction equals the oriented Carter chord
test, with its scalar factor and the sign of each axis. -/
theorem carter_curvature_projectors {q : X} (hq : Domain q) (v n u : X)
    (hunit : dotProduct n n = 1) (hv : dotProduct v n = 0) (hn : dotProduct u n = 0) :
    metricPairing metric q (carter q *ᵥ n)
      (CovariantJacobi.curvature (metricChristoffel metric) q (carter q *ᵥ u) (carter q *ᵥ v)) =
      -(1 / 2 : ℝ) * carterVolume n v u (axisProjector q n u) := by
  rw [carter_chord_curvature hq v n u hv hn, carter_hodge true n v u hunit hv hn,
    carter_hodge false n v u hunit hv hn, standardJ_skew true n u, standardJ_skew false n u]
  simp only [axisProjector, carterVolume_sub, carterVolume_smul, if_true, if_false,
    Bool.false_eq_true]
  ring

/-- The non-scalar vector in the third-branch derivative of the compression. -/
noncomputable def thirdVector (q n : X) : X :=
  (-stationaryPair q (carter q *ᵥ n)) •
    ((3 * alpha true q / eval q (zExpr true)) • (standardJ true *ᵥ n) +
      (-(3 * alpha false q) / eval q (zExpr false)) • (standardJ false *ᵥ n))

/-- The exact third-branch derivative as an oriented chord test. Both
terms come from the actual covariant derivative on the Kerr chart. -/
theorem carter_third_projectors {q : X} (hq : Domain q) (v n u : X)
    (hunit : dotProduct n n = 1) (hv : dotProduct v n = 0) (hn : dotProduct u n = 0)
    (hu : dotProduct u u = 1) (hp : dotProduct n (standardJ true *ᵥ u) = 0)
    (hm : dotProduct n (standardJ false *ᵥ u) = 0) :
    chordDerivative q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) =
      -(1 / 2 : ℝ) * carterVolume n v u (thirdVector q n) := by
  rw [carter_third_branch hq v n u hv hn hu hp hm,
    carter_hodge true n v u hunit hv hn, carter_hodge false n v u hunit hv hn]
  simp only [thirdVector, carterVolume_smul, carterVolume_add, if_true, if_false, Bool.false_eq_true,
    div_eq_mul_inv]
  ring

/-- The conformal derivative of a principal structure in an orthonormal frame. -/
noncomputable def frameJD (s : Bool) (L u w : X) : X :=
  dotProduct L (standardJ s *ᵥ w) • u - dotProduct u (standardJ s *ᵥ w) • L -
    dotProduct L w • (standardJ s *ᵥ u) + dotProduct u w • (standardJ s *ᵥ L)

private theorem carter_omegaD_frame {q : X} (hq : Domain q) (s : Bool) (u v w : X) :
    contractedOmegaD s q (carter q *ᵥ u) (carter q *ᵥ v) (carter q *ᵥ w) =
      dotProduct v (frameJD s (carterLee s q) u w) := by
  rw [carter_omegaD hq]
  simp only [frameJD, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (carterLee s q) w]
  ring

set_option maxHeartbeats 1500000 in
private theorem frameJD_skew (s : Bool) (L u a b : X) :
    dotProduct a (frameJD s L u b) = -dotProduct (frameJD s L u a) b := by
  cases s <;>
    simp (disch := decide) [frameJD, standardJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 2500000 in
private theorem frameJD_hodge_raw (s : Bool) (L n v u : X) :
    dotProduct v (frameJD s L u u) * dotProduct n n =
      (if s then (1 : ℝ) else -1) * carterVolume n v u (frameJD s L u n) +
      dotProduct v n * dotProduct n (frameJD s L u u) -
      dotProduct u n * dotProduct n (frameJD s L u v) := by
  cases s <;>
    simp (disch := decide) [frameJD, carterVolume, minor, standardJ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

private theorem frameJD_hodge (s : Bool) (L n v u : X)
    (hunit : dotProduct n n = 1) (hv : dotProduct v n = 0) (hn : dotProduct u n = 0) :
    dotProduct v (frameJD s L u u) =
      (if s then (1 : ℝ) else -1) * carterVolume n v u (frameJD s L u n) := by
  simpa only [hunit, hv, hn, mul_one, zero_mul, add_zero, sub_zero] using
    frameJD_hodge_raw s L n v u

private noncomputable def projectorDTerm (s : Bool) (q n u : X) : X :=
  let r := standardJ s *ᵥ n
  let k := frameJD s (carterLee s q) u n
  (alphaD s q (carter q *ᵥ u) * dotProduct r u) • r +
    alpha s q • (dotProduct r u • k + dotProduct k u • r)

/-- The full differentiated signed projector in the Carter frame. -/
noncomputable def derivativeProjector (q n u : X) : X :=
  (3 : ℝ) • projectorDTerm true q n u - (3 : ℝ) • projectorDTerm false q n u

/-- The exact Carter-frame comparison for the actual covariant derivative,
including both gap derivatives and all four rank-one differentiation terms. -/
theorem carter_derivative_projectors {q : X} (hq : Domain q) (v n u : X)
    (hunit : dotProduct n n = 1) (hv : dotProduct v n = 0) (hn : dotProduct u n = 0) :
    chordDerivative q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) =
      -(1 / 2 : ℝ) * carterVolume n v u (derivativeProjector q n u) := by
  have h₁ : pair (metric q) (carter q *ᵥ v) (carter q *ᵥ n) = 0 := by
    rwa [pair_metric, carter_pairing hq.1]
  have h₂ : pair (metric q) (carter q *ᵥ u) (carter q *ᵥ n) = 0 := by
    rwa [pair_metric, carter_pairing hq.1]
  rw [local_chord_derivative hq _ _ _ h₁ h₂]
  have hpart (s : Bool) :
      differentiatedChiralTerm s q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) =
        -(if s then (1 : ℝ) else -1) * carterVolume n v u (projectorDTerm s q n u) := by
    simp only [differentiatedChiralTerm, carter_omega hq, carter_omegaD_frame hq,
      carter_hodge s n v u hunit hv hn, standardJ_skew s n u,
      frameJD_hodge s (carterLee s q) n v u hunit hv hn,
      frameJD_skew s (carterLee s q) u n u, projectorDTerm, carterVolume_add, carterVolume_smul]
    ring
  rw [hpart true, hpart false]
  norm_num [derivativeProjector, carterVolume_sub, carterVolume_smul]
  ring

theorem standardJ_branch (s : Bool) (v : X) :
    standardJ s *ᵥ v = KerrBranch.J (if s then 1 else -1) v := by
  funext i
  cases s <;> fin_cases i <;>
    simp (disch := decide) [standardJ, KerrBranch.J, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem frameJD_branch (s : Bool) (L u w : X) :
    frameJD s L u w = KerrBranch.changeAxis (if s then 1 else -1) L u w := by
  simp only [frameJD, KerrBranch.changeAxis, standardJ_branch]

/-- The actual differentiated projector is the same rank-one model used
by the checked axis tests. The scalar term is omitted in the determinant. -/
theorem derivativeProjector_branch (q n u : X) :
    derivativeProjector q n u = KerrBranch.changeB
      (3 * alpha true q) (-(3 * alpha false q))
      (3 * alphaD true q (carter q *ᵥ u)) (-(3 * alphaD false q (carter q *ᵥ u))) 0
      (carterLee true q) (carterLee false q) u n := by
  simp only [derivativeProjector, projectorDTerm, KerrBranch.changeB, standardJ_branch,
    frameJD_branch, if_true, Bool.false_eq_true, if_false, zero_smul, zero_add]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem eval_div_R (q : X) (a b : Expr) :
    eval q (a / b) = eval q a / eval q b := eval_mul q a b⁻¹

theorem test_z_plus : eval testPoint (zExpr true) = 15 / 4 := by
  norm_num [testPoint, testQ, zExpr, radius, spin, latitude, Expr.eval, Matrix.cons_val_two]

theorem test_z_minus : eval testPoint (zExpr false) = 17 / 4 := by
  norm_num [testPoint, testQ, zExpr, radius, spin, latitude, Expr.eval, Matrix.cons_val_two]

private theorem test_norms :
    eval testPoint (rawGramExpr 1) = 255 / 124 ∧ eval testPoint (rawGramExpr 2) = 255 / 12 := by
  rw [show rawGramExpr 1 = sigma / delta from rfl, show rawGramExpr 2 = sigma / band from rfl]
  norm_num [eval_div_R, testPoint, testQ, sigma, delta, radialBlock, radius,
    latitude, band, spin, Expr.eval, Matrix.cons_val_two]

/-- The Carter Lee vectors at the manuscript's testing point are exactly
the vectors used in the two checked axis component formulas. -/
theorem test_carter_lee (s : Bool) :
    carterLee s testPoint = KerrBranch.lee (if s then 1 else -1)
      (Real.sqrt (124 / 255)) (Real.sqrt (3 / 255)) (eval testPoint (zExpr s)) := by
  have hr : (rawNorm testPoint 1)⁻¹ = Real.sqrt (124 / 255) := by
    rw [rawNorm, test_norms.1, ← Real.sqrt_inv]
    norm_num
  have hs : (1 / 2 : ℝ) * (rawNorm testPoint 2)⁻¹ = Real.sqrt (3 / 255) := by
    rw [rawNorm, test_norms.2, ← Real.sqrt_inv,
      ← Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) by norm_num), ← Real.sqrt_mul (sq_nonneg _)]
    norm_num
  have hs' : (rawNorm testPoint 2)⁻¹ * (1 / 2 : ℝ) = Real.sqrt (1 / 85) := by
    calc
      _ = Real.sqrt (3 / 255) := by rwa [mul_comm]
      _ = _ := by norm_num
  funext i
  rw [carter_lee_components test_exterior]
  cases s <;> fin_cases i <;>
    simp (disch := decide) [rawLeeExpr, eval_div_R, eval_inv, spin, KerrBranch.lee,
      Matrix.cons_val_succ, div_eq_mul_inv, hr]
  all_goals (try ring)
  · linear_combination (eval testPoint (zExpr false))⁻¹ * hs'
  · linear_combination (eval testPoint (zExpr true))⁻¹ * hs' 

open KerrBranch (J normal crossAxis J_0 J_1 J_2 J_3 normal_0 normal_1 normal_2 normal_3
  crossAxis_0 crossAxis_1 crossAxis_2 crossAxis_3)

private theorem test_derivative_model (n u : X) :
    derivativeProjector testPoint n u = KerrBranch.changeB
      (3 / (15 / 4) ^ 3) (-(3 / (17 / 4) ^ 3))
      (3 * alphaD true testPoint (carter testPoint *ᵥ u))
      (-(3 * alphaD false testPoint (carter testPoint *ᵥ u))) 0
      (KerrBranch.lee 1 (Real.sqrt (124 / 255)) (Real.sqrt (3 / 255)) (15 / 4))
      (KerrBranch.lee (-1) (Real.sqrt (124 / 255)) (Real.sqrt (3 / 255)) (17 / 4)) u n := by
  rw [derivativeProjector_branch, test_carter_lee true, test_carter_lee false]
  simp only [alpha, alphaExpr, eval_mul, eval_inv, test_z_plus, test_z_minus, if_true, if_false,
    Bool.false_eq_true, pow_succ, pow_zero, one_mul, div_eq_mul_inv]

theorem balanced_dots (x y : ℝ) (h : 2 * (x ^ 2 + y ^ 2) = 1) :
    dotProduct (normal x y) (normal x y) = 1 ∧
    dotProduct (J 1 (normal x y)) (normal x y) = 0 ∧
    dotProduct (J (-1) (normal x y)) (normal x y) = 0 ∧
    dotProduct (crossAxis x y) (normal x y) = 0 := by
  simp only [dotProduct, Fin.sum_univ_four, J_0, J_1, J_2, J_3, normal_0, normal_1, normal_2, normal_3,
    crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h
  all_goals ring

set_option maxHeartbeats 900000 in
private theorem balanced_determinants (x y : ℝ) (w : X) (h : 2 * (x ^ 2 + y ^ 2) = 1) :
    let n := normal x y
    let b := crossAxis x y
    let rp := J 1 n
    let rm := J (-1) n
    carterVolume n b rp w = dotProduct rm w ∧
      carterVolume n rm rp w = -dotProduct b w ∧
      carterVolume n b rm w = -dotProduct rp w ∧
      carterVolume n rp rm w = dotProduct b w := by
  dsimp only
  have h₁ : carterVolume (normal x y) (crossAxis x y) (J 1 (normal x y)) w =
      (2 * (x ^ 2 + y ^ 2)) * dotProduct (J (-1) (normal x y)) w := by
    simp only [carterVolume, minor, dotProduct, Fin.sum_univ_four, J_0, J_1, J_2, J_3,
      normal_0, normal_1, normal_2, normal_3, crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3]
    ring
  have h₂ : carterVolume (normal x y) (J (-1) (normal x y)) (J 1 (normal x y)) w =
      -(2 * (x ^ 2 + y ^ 2)) * dotProduct (crossAxis x y) w := by
    simp only [carterVolume, minor, dotProduct, Fin.sum_univ_four, J_0, J_1, J_2, J_3,
      normal_0, normal_1, normal_2, normal_3, crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3]
    ring
  have h₃ : carterVolume (normal x y) (crossAxis x y) (J (-1) (normal x y)) w =
      -(2 * (x ^ 2 + y ^ 2)) * dotProduct (J 1 (normal x y)) w := by
    simp only [carterVolume, minor, dotProduct, Fin.sum_univ_four, J_0, J_1, J_2, J_3,
      normal_0, normal_1, normal_2, normal_3, crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3]
    ring
  have h₄ : carterVolume (normal x y) (J 1 (normal x y)) (J (-1) (normal x y)) w =
      (2 * (x ^ 2 + y ^ 2)) * dotProduct (crossAxis x y) w := by
    simp only [carterVolume, minor, dotProduct, Fin.sum_univ_four, J_0, J_1, J_2, J_3,
      normal_0, normal_1, normal_2, normal_3, crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3]
    ring
  simp only [h, one_mul, neg_one_mul] at h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- At the manuscript's base point each axis violates at least one
actual differentiated transverse chord test for every balanced unit normal. -/
theorem test_actual_axis_exclusions (x y : ℝ) (h : 2 * (x ^ 2 + y ^ 2) = 1) :
    let n := normal x y
    let rp := J 1 n
    let rm := J (-1) n
    let b := crossAxis x y
    let F := carter testPoint
    let D := fun v u => chordDerivative testPoint (F *ᵥ v) (F *ᵥ n) (F *ᵥ u)
    (D b rp ≠ 0 ∨ D rm rp ≠ 0) ∧ (D b rm ≠ 0 ∨ D rp rm ≠ 0) := by
  dsimp only
  let n := normal x y
  let rp := J 1 n
  let rm := J (-1) n
  let b := crossAxis x y
  let F := carter testPoint
  let D := fun v u => chordDerivative testPoint (F *ᵥ v) (F *ᵥ n) (F *ᵥ u)
  change (D b rp ≠ 0 ∨ D rm rp ≠ 0) ∧ (D b rm ≠ 0 ∨ D rp rm ≠ 0)
  obtain ⟨hn, hp, hm, hb⟩ := balanced_dots x y h
  have d (v u : X) (hv : dotProduct v n = 0) (hu : dotProduct u n = 0) :
      D v u = -(1 / 2 : ℝ) * carterVolume n v u (derivativeProjector testPoint n u) :=
    carter_derivative_projectors test_domain v n u hn hv hu
  obtain ⟨hp₁, hp₂, _, _⟩ := balanced_determinants x y (derivativeProjector testPoint n rp) h
  obtain ⟨_, _, hm₁, hm₂⟩ := balanced_determinants x y (derivativeProjector testPoint n rm) h
  rw [d b rp hb hp, d rm rp hm hp, d b rm hb hm, d rp rm hp hm, hp₁, hp₂, hm₁, hm₂]
  have hscale (a : ℝ) : (-(1 / 2 : ℝ) * a ≠ 0) ↔ a ≠ 0 := by
    rw [mul_ne_zero_iff]
    exact and_iff_right (by norm_num)
  simp only [hscale, neg_ne_zero]
  rw [test_derivative_model n rp, test_derivative_model n rm]
  exact ⟨(KerrBranch.testPoint_axis_exclusions x y _ _ _ h).1,
    (KerrBranch.testPoint_axis_exclusions x y _ _ _ h).2⟩

end KKM.Kerr

#print axioms KKM.Kerr.carter_curvature_projectors
#print axioms KKM.Kerr.carter_derivative_projectors
#print axioms KKM.Kerr.carter_third_projectors
#print axioms KKM.Kerr.test_actual_axis_exclusions
