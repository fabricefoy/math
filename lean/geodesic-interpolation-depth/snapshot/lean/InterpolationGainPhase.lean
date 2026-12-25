import InterpolationGainAffine

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

def coeff (t x y : ℝ) :=
  (Real.cos (mix t x y) - mix t (Real.cos x) (Real.cos y))/(y-x)

lemma coeff_zero (t x : ℝ) : coeff t x x = 0 := by simp [coeff]

lemma sin_line (x y z : ℝ) :
    HasDerivAt (fun u => Real.cos (mix u x y)) (-Real.sin (mix z x y)*(y-x)) z := by
  have hd : HasDerivAt (fun u => mix u x y) (y-x) z := by
    convert (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id' z)).mul_const x).add
      ((hasDerivAt_id' z).mul_const y) using 1
    ring
  exact hd.cos

lemma coeff_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℝ) :
    |coeff t x y| ≤ (1-t)*t*|y-x|/2 := by
  have h := arc_bound (C := (y-x)^2) ht ht' _ _ (fun z _ => sin_line x y z) (by
    intro z _
    rw [← sub_mul, abs_mul, neg_sub_neg,abs_sub_comm (Real.sin _)]
    apply (mul_le_mul_of_nonneg_right (sin_lip _ _) (abs_nonneg _)).trans
    rw [show mix z x y - mix t x y = (y-x)*(z-t) by unfold mix; ring, abs_mul]
    nlinarith only [show |y-x| *|z-t| *|y-x| = (y-x)^2*|z-t| by
      rw [mul_right_comm, ← sq, sq_abs]])
  rw [arc,show mix 0 x y = x by simp [mix], show mix 1 x y = y by simp [mix],
    abs_sub_comm] at h
  rcases eq_or_ne (y-x) 0 with hz|hz
  · simp [coeff,hz]
  rw [coeff,abs_div,div_le_iff₀ (abs_pos.mpr hz)]
  convert h using 1
  rw [div_mul_eq_mul_div, mul_assoc ((1-t)*t),← sq, sq_abs]

/-- Primitive of the affine sine integral. A vertical chord has constant phase. -/
def model (x y dy z : ℝ) :=
  if y-x = 0 then Real.sin x * dy * z else -(Real.cos (mix z x y) * (dy/(y-x)))

lemma model_deriv (x y dy z : ℝ) :
    HasDerivAt (model x y dy) (Real.sin (mix z x y)*dy) z := by
  unfold model
  by_cases he : y-x = 0
  · have h : mix z x y = x := by rw [sub_eq_zero.mp he]; unfold mix; ring
    simp only [he, if_true,h]
    simpa using (hasDerivAt_id' z).const_mul (Real.sin x * dy)
  simp only [he, if_false]
  convert ((sin_line x y z).mul_const (dy/(y-x))).neg using 1
  field_simp
  ring

lemma model_arc (x y dy t : ℝ) : arc t (model x y dy) = coeff t x y * dy := by
  by_cases he : y-x = 0
  · simp [arc,model,coeff,mix,he]; ring
  simp only [arc,model,coeff,he,if_false,show mix 0 x y = x by simp [mix],
    show mix 1 x y = y by simp [mix]]
  unfold mix
  ring

end Program
end Excursion
