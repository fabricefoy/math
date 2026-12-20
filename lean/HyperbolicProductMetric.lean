import HyperbolicProductChord
import MatrixPowerMeanCurvature
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Normed.Lp.ProdLp

open Matrix KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanCurvature
open scoped UpperHalfPlane

namespace KKM.HyperbolicProduct
noncomputable section

/-- The hyperboloid identification uses curvature minus one (no factor two). -/
theorem halfPlane_chordLength (z w : ℍ) :
    chordLength (halfPlaneMatrix z.re z.im) (halfPlaneMatrix w.re w.im) = dist z w := by
  have hd : dist (z : ℂ) (w : ℂ) ^ 2 =
      (z.re-w.re)^2 + (z.im-w.im)^2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  have hp := halfPlaneMatrix_pairing z.re w.re z.im_ne_zero w.im_ne_zero
  have he : ((halfPlaneMatrix z.re z.im + halfPlaneMatrix w.re w.im).det - 4)/4 =
      (dist (z : ℂ) (w : ℂ) / (2 * Real.sqrt (z.im*w.im)))^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg z.im_pos.le w.im_pos.le), hd]
    field_simp [z.im_ne_zero, w.im_ne_zero] at hp ⊢
    nlinarith only [hp]
  have hn : 0 ≤ dist (z : ℂ) (w : ℂ) / (2 * Real.sqrt (z.im*w.im)) := by positivity
  rw [chordLength, he, Real.sqrt_sq hn, UpperHalfPlane.dist_eq]

theorem halfPlaneMatrix_posDef (x y : ℝ) (hy : 0 < y) : (halfPlaneMatrix x y).PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [halfPlaneMatrix, Matrix.conjTranspose_apply]
  · intro v hv
    have he : dotProduct (star v) (halfPlaneMatrix x y *ᵥ v) =
        ((y*v 0)^2+(x*v 0+v 1)^2)/y := by
      simp [halfPlaneMatrix,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
      field_simp [hy.ne']
      ring
    rw [he]
    apply div_pos _ hy
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h
        apply hv
        ext i
        fin_cases i <;> simp [hv0,h]
      simpa [hv0] using sq_pos_of_ne_zero hv1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hy.ne' hv0)) (sq_nonneg _)

/-- The positive sheet, in the matrix representation used by the hull. -/
def Sheet := {P : Mat₂ // P.PosDef ∧ P.det = 1}

private theorem entry_pos (P : Sheet) : 0 < P.1 1 1 := by
  have hn : (![0,1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have ho := congrFun h (1 : Fin 2)
    norm_num at ho
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using P.2.1.2 _ hn

def toUpper (P : Sheet) : ℍ :=
  ⟨⟨(halfPlaneCoordinates P.1).1, (halfPlaneCoordinates P.1).2⟩,
    inv_pos.mpr (entry_pos P)⟩

theorem matrix_toUpper (P : Sheet) :
    halfPlaneMatrix (toUpper P).re (toUpper P).im = P.1 :=
  halfPlaneMatrix_coordinates P.2.1 P.2.2

theorem toUpper_injective : Function.Injective toUpper := by
  intro P Q h
  apply Subtype.ext
  rw [← matrix_toUpper P, ← matrix_toUpper Q, h]

theorem sheet_chordLength (P Q : Sheet) :
    chordLength P.1 Q.1 = dist (toUpper P) (toUpper Q) := by
  rw [← halfPlane_chordLength, matrix_toUpper, matrix_toUpper]

/-- The induced distance is the curvature minus one hyperbolic distance. -/
noncomputable instance : MetricSpace Sheet :=
  MetricSpace.induced toUpper toUpper_injective inferInstance

theorem sheet_dist (P Q : Sheet) : dist P Q = chordLength P.1 Q.1 :=
  (sheet_chordLength P Q).symm

theorem baseChord_sheet (P Q : Sheet) (t : ℝ) :
    (baseChord P.1 Q.1 t).PosDef ∧ (baseChord P.1 Q.1 t).det = 1 := by
  obtain ⟨G,hG,l,hP,hQ⟩ := unit_sheet_line P.2.1 Q.2.1 P.2.2 Q.2.2
  rw [hP,hQ,baseChord_unitLine G hG]
  exact unitLine_posDef_det G hG _

def sheetChord (P Q : Sheet) (t : ℝ) : Sheet :=
  ⟨baseChord P.1 Q.1 t, baseChord_sheet P Q t⟩

theorem sheetChord_dist (P Q : Sheet) (t u : ℝ) :
    dist (sheetChord P Q t) (sheetChord P Q u) = |t-u| * dist P Q := by
  rw [sheet_dist, sheet_dist]
  exact baseChord_distance_fraction P.2.1 Q.2.1 P.2.2 Q.2.2 t u

abbrev Product := WithLp 2 (Sheet × ℝ)

def productChord (P Q : Product) (t : ℝ) : Product :=
  (sheetChord P.1 Q.1 t, (1-t)*P.2+t*Q.2)

theorem product_dist (P Q : Product) :
    dist P Q = Real.sqrt ((dist P.1 Q.1)^2 + (P.2-Q.2)^2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp [Real.sqrt_eq_rpow, Real.dist_eq, sq_abs]

/-- The synchronized chord is a constant-speed minimizing metric segment
in the actual L² product, with its standard product metric. -/
theorem productChord_dist (P Q : Product) (t u : ℝ) :
    dist (productChord P Q t) (productChord P Q u) = |t-u| * dist P Q := by
  rw [product_dist, product_dist P Q]
  change Real.sqrt ((dist (sheetChord P.1 Q.1 t) (sheetChord P.1 Q.1 u))^2 +
      (((1-t)*P.2+t*Q.2)-((1-u)*P.2+u*Q.2))^2) = _
  rw [sheetChord_dist]
  have he : ((1-t)*P.2+t*Q.2)-((1-u)*P.2+u*Q.2) = (t-u)*(Q.2-P.2) := by ring
  rw [he, show (|t-u| * dist P.1 Q.1)^2 + ((t-u)*(Q.2-P.2))^2 =
    (t-u)^2 * ((dist P.1 Q.1)^2 + (P.2-Q.2)^2) by rw [mul_pow, sq_abs]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

#print axioms productChord_dist
#print axioms sheet_dist
#print axioms halfPlane_chordLength
end
end KKM.HyperbolicProduct
