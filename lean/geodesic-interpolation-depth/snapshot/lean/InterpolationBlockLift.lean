import InterpolationMarkPast

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

def dot (x y : Tensor) := ∑ i, x i * y i
def psi (x : Tensor) := √(1 + fnorm x ^ 2)
def grad (x : Tensor) := (psi x)⁻¹ • x
def gap (x y : Tensor) := psi x - psi y - dot (x-y) (grad y)

lemma nn (x : Tensor) : 0 ≤ fnorm x := sqrt_nonneg _
lemma psq (x : Tensor) : psi x ^ 2 = 1 + fnorm x ^ 2 := sq_sqrt (by positivity)
lemma pp (x : Tensor) : 0 < psi x := by unfold psi; positivity
lemma low (x : Tensor) : fnorm x ≤ psi x :=
  le_of_sq_le_sq (by rw [psq];linarith) (pp x).le
lemma high (x : Tensor) : psi x ≤ 1+fnorm x := by
  apply le_of_sq_le_sq _ (add_nonneg zero_le_one (nn _))
  rw [psq]
  linarith [nn x]
lemma dot_self (x : Tensor) : dot x x = fnorm x ^ 2 := by rw [norm_sq];simp [dot,pow_two]
lemma dot_le (x y : Tensor) : dot x y ≤ fnorm x * fnorm y :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _
lemma dot_swap (x y : Tensor) : dot x y = dot y x := by simp [dot,mul_comm]
lemma dot_diff (x y z : Tensor) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]
lemma dot_scale (c : ℝ) (x y : Tensor) : dot x (c • y) = c * dot x y := by
  simp [dot,mul_sum,mul_left_comm c]
lemma flat (x y : Tensor) :
    gap x y * psi y = psi x * psi y - (1 + dot x y) := by
  have h := pp y
  rw [gap,grad,dot_scale,dot_diff,dot_self,sub_mul,mul_right_comm (psi y)⁻¹, inv_mul_cancel₀ h.ne',one_mul]
  nlinarith only [psq y]

lemma dist_sq (x y : Tensor) :
    fnorm (x-y)^2 = fnorm x^2 + fnorm y^2 - 2*dot x y := by
  rw [norm_sq,norm_sq,norm_sq]
  simp only [dot,Pi.sub_apply,sub_sq,sum_sub_distrib,sum_add_distrib, mul_assoc,← mul_sum]
  ring

/-- The first summand is the squared difference of the leading coordinates. -/
theorem sphere (x y : Tensor) :
    gap x y = psi x * (((psi x)⁻¹ - (psi y)⁻¹)^2 + fnorm (grad x - grad y)^2)/2 := by
  have hx := pp x
  have hy := pp y
  apply mul_right_cancel₀ hy.ne'
  rw [flat,dist_sq,grad,grad,scale_norm,scale_norm,abs_of_pos (by positivity),
    abs_of_pos (by positivity),dot_scale,dot_swap ((psi x)⁻¹ • x) y,dot_scale,dot_swap y x]
  have eq (z : Tensor) : fnorm z ^ 2 = psi z^2-1 := by linarith [psq z]
  rw [mul_pow,mul_pow,eq x,eq y]
  field_simp
  ring

lemma gap_pos (x y : Tensor) : 0 ≤ gap x y := by rw [sphere]; have := pp x; positivity

lemma lip (x y : Tensor) : psi x ≤ psi y + fnorm (x-y) := by
  have h := gap_pos y x
  rw [gap,←neg_sub x y] at h
  have h' : dot (x-y) (grad x) ≤ fnorm (x-y) := by
    apply (dot_le _ _).trans
    apply mul_le_of_le_one_right (nn _)
    rw [grad,scale_norm,abs_of_pos (inv_pos.mpr (pp x)), inv_mul_le_iff₀ (pp _),mul_one]
    exact low _
  rw [show dot (-(x-y)) (grad x) = -dot (x-y) (grad x) by simp only [dot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]] at h
  linarith

/-- Rationalizing the two lifted vectors leaves a nonnegative Gram minor. -/
lemma rational (x y : Tensor) :
    fnorm (x-y)^2 ≤ 2 * psi x * psi y^2 * gap x y := by
  have minor : (dot x y)^2 ≤ (fnorm x*fnorm y)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (mul_nonneg (nn _) (nn _))]
    apply abs_le.mpr
    have h := dot_le x (-y)
    simp [dot,fnorm] at h
    exact ⟨by unfold dot fnorm; linarith, dot_le _ _⟩
  rw [dist_sq,show 2*psi x*psi y^2*gap x y = 2*psi x*psi y*(gap x y*psi y) by ring,flat]
  have eq : (psi x*psi y)^2 = (1+fnorm x^2)*(1+fnorm y^2) := by rw [mul_pow,psq,psq]
  nlinarith only [eq,minor,sq_nonneg (psi x*psi y - (1+dot x y))]
