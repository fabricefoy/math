import InterpolationBlockLift

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

open Graph
def L (M : ℝ) := √(1+M^2)
lemma Lpos (M : ℝ) : 0 < L M := by unfold L; positivity
lemma Lge (M : ℝ) : 1 ≤ L M := by
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
lemma psi_le {M : ℝ} {x : Tensor} (h : fnorm x ≤ M) : psi x ≤ L M :=
  Real.sqrt_le_sqrt (by gcongr; exact nn _)

lemma dist (x y z : Tensor) : fnorm (x-z) ≤ fnorm (x-y) + fnorm (y-z) := by
  simpa using tri (x-y) (y-z)
lemma flip (x y : Tensor) : fnorm (x-y) = fnorm (y-x) := by
  unfold fnorm
  simp [sub_sq_comm]
lemma clip_le {M : ℝ} (hm : 0 < M) (x : Tensor) :
    fnorm (clip M x) ≤ M := by
  unfold clip
  split
  · assumption
  · rename_i h
    have hp := hm.trans (lt_of_not_ge h)
    rw [scale_norm, abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']

lemma radial {M : ℝ} (hm : 0 < M) (x y : Tensor) :
    dot (clip M x - clip M y) (grad (clip M x)) ≤ dot (clip M x - clip M y) (grad x) := by
  by_cases hx : fnorm x ≤ M
  · rw [show clip M x = x from if_pos hx]
  have hx' := lt_of_not_ge hx
  have hp := hm.trans hx'
  let c := M / fnorm x
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one hp).mpr hx'.le
  have he : clip M x = c • x := if_neg hx
  have he' : c * fnorm x = M := div_mul_cancel₀ _ hp.ne'
  have hz : 0 ≤ dot (clip M x-clip M y) x := by
    rw [dot_diff, he,dot_swap _ x,dot_scale,dot_self]
    have hh := (dot_le (clip M y) x).trans (mul_le_mul_of_nonneg_right (clip_le hm _) hp.le)
    nlinarith only [hh, congrArg (· * fnorm x) he']
  have hh : c * psi x ≤ psi (clip M x) := by
    apply le_of_sq_le_sq _ (pp _).le
    rw [mul_pow,psq,psq,he,scale_norm,abs_of_pos hc,mul_pow]
    nlinarith only [mul_le_mul hc' hc' hc.le zero_le_one]
  rw [grad, grad,dot_scale,dot_scale]
  conv_lhs => rhs; rhs; rw [he]
  rw [dot_scale,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  rw [← div_eq_inv_mul,← one_div (psi x), div_le_div_iff₀ (pp _) (pp _),one_mul]
  exact hh

lemma strong {R : ℝ} {x y : Tensor} (hx : fnorm x ≤ R) (hy : fnorm y ≤ R) :
    fnorm (x-y)^2 ≤ 2 * L R^3 * gap x y := by
  have px := pp x
  have py := pp y
  apply (rational x y).trans
  rw [pow_succ (L R) 2, mul_comm (L R ^ 2)]
  have hz := gap_pos x y
  have := Lpos R
  rw [← mul_assoc 2]
  gcongr
  · exact psi_le hx
  · exact psi_le hy

theorem clipped {M : ℝ} (hm : 0 < M) (x y : Tensor) :
    fnorm (clip M x-clip M y) ≤ L M^3 * √(2*gap x y) := by
  let a := clip M x
  let b := clip M y
  have ha := clip_le hm x
  have hb := clip_le hm y
  have h := strong ha hb
  have h' := strong hb ha
  rw [flip (clip M y)] at h'
  have q : fnorm (a-b)^2 ≤ L M^3 * dot (a-b) (grad x-grad y) := by
    have eq (v : Tensor) : dot (b-a) v = - dot (a-b) v := by rw [dot_diff,dot_diff];ring
    have dr := radial hm y x
    change dot (b-a) (grad b) ≤ dot (b-a) (grad y) at dr
    rw [eq,eq] at dr
    have step : gap a b + gap b a ≤ dot (a-b) (grad x-grad y) := by
      rw [gap,gap,eq, dot_swap (a-b) (_-_),dot_diff _ _ (a-b),dot_swap (grad x),dot_swap (grad y)]
      linarith only [radial hm x y,dr]
    have hp := mul_le_mul_of_nonneg_left step (pow_nonneg (Lpos M).le 3)
    unfold a b at *
    linarith only [hp,h,h']
  have le (hpos : 0 < fnorm (a-b)) :
      fnorm (a-b) ≤ L M^3*fnorm (grad x-grad y) := by
    have hq := q.trans (mul_le_mul_of_nonneg_left (dot_le _ _) (pow_nonneg (Lpos M).le 3))
    exact le_of_mul_le_mul_right (by linarith only [hq]) hpos
  have hp := Lpos M
  have hd : fnorm (grad x-grad y) ≤ √(2*gap x y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sphere]
    have hx : 1 ≤ psi x := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left hx
      (add_nonneg (sq_nonneg ((psi x)⁻¹-(psi y)⁻¹)) (sq_nonneg (fnorm (grad x-grad y)))),
      sq_nonneg ((psi x)⁻¹-(psi y)⁻¹)]
  rcases (nn (a-b)).eq_or_lt with hh | hh
  · change fnorm (a-b) ≤ _
    rw [←hh]; positivity
  · exact (le hh).trans (mul_le_mul_of_nonneg_left hd (by positivity))

theorem recover {M : ℝ} {x y : Tensor} (hy : fnorm y ≤ M) :
    fnorm (x-y) ≤ 2*L M^3*(√(gap x y)+gap x y) := by
  have hr := Lge M
  have hg := gap_pos x y
  have ht := nn (x-y)
  have he : fnorm (x-y)^2 ≤ 2 * (L M + fnorm (x-y)) * (L M)^2 * gap x y := by
    have ha := pp x
    have hb := pp y
    apply (rational x y).trans
    gcongr
    · exact (lip x y).trans (add_le_add (psi_le hy) le_rfl)
    · exact psi_le hy
  have hr' : 1 ≤ L M^3 := one_le_pow₀ hr
  have hr2 : L M ^ 2 ≤ L M^3 := by nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (L M))]
  by_contra! bad
  have h1 : 2*L M^3*√(gap x y) < fnorm (x-y) - 2*L M^2*gap x y := by
    linarith only [bad,mul_le_mul_of_nonneg_right hr2 hg]
  have aux := mul_lt_mul_of_pos_right h1 (by linarith only [bad,mul_nonneg (show 0 ≤ 2*L M^3 by linarith) (add_nonneg (Real.sqrt_nonneg (gap x y)) hg)] : 0 < fnorm (x-y))
  have h2 : 2*L M^3*gap x y ≤ 2*L M^3*√(gap x y) * fnorm (x-y) := by
    have hu : √(gap x y) ≤ fnorm (x-y) := by
      nlinarith [mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg (gap x y)),
        mul_nonneg (show 0 ≤ L M^3 by linarith) hg]
    have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (gap x y)))
        (show 0 ≤ 2*L M^3 by linarith)
    rw [← pow_two,Real.sq_sqrt hg] at hk
    linarith only [hk]
  linarith only [he,aux,h2]
