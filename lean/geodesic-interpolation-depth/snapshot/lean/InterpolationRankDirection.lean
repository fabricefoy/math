import InterpolationBlockSelection

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}

namespace Launch

def proj (q x : Pt) := q false*x false + q true*x true
def slope (θ : ℝ) (q : Pt) := if θ ≤ |q true| then -q false/q true else 0

lemma coord (x : Pt) (i : Bool) : |x i| ≤ size x := by
  apply le_of_sq_le_sq _ (show 0 ≤ size x from sqrt_nonneg _)
  rw [sq_abs,size_sq]
  cases i <;> simp [sqr,sq_nonneg]

lemma proj_bound {q : Pt} (hq : sqr q = 1) (x : Pt) : |proj q x| ≤ size x := by
  apply le_of_sq_le_sq _ (show 0 ≤ size x from sqrt_nonneg _)
  rw [sq_abs,size_sq]
  unfold proj
  have h := congrArg (· * sqr x) hq
  unfold sqr at *
  dsimp only at h
  nlinarith only [h,sq_nonneg (q true*x false-q false*x true)]

lemma normalized {B : Tensor} {ell : ℝ} (h : ¬∀ x, ell*sqr x ≤ quad B x) :
    ∃ q, sqr q = 1 ∧ quad B q < ell := by
  push_neg at h
  obtain ⟨x,hx⟩ := h
  have hpos : 0 < sqr x := by
    by_contra! hn
    have hz : x = 0 := by
      unfold sqr at hn
      ext i;cases i <;> simp <;> nlinarith [sq_nonneg (x true),sq_nonneg (x false)]
    simp [hz,quad,sqr] at hx
  have hs : 0 < size x := sqrt_pos.mpr hpos
  refine ⟨(size x)⁻¹ • x,?_,?_⟩
  · simp only [sqr,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add,inv_pow]
    exact (show (size x ^ 2)⁻¹*sqr x = 1 by rw [size_sq,inv_mul_cancel₀ hpos.ne'])
  · have eq : quad B ((size x)⁻¹ • x) = (size x^2)⁻¹ * quad B x := by
      simp [quad,Fintype.sum_bool];ring
    rw [eq,size_sq,← div_eq_inv_mul,div_lt_iff₀ hpos]
    exact hx

lemma slope_bound {θ : ℝ} {q : Pt} (ht : 0 < θ) (hq : sqr q = 1) :
    |slope θ q| ≤ θ⁻¹ := by
  unfold slope
  split
  · rename_i hh
    rw [abs_div,abs_neg]
    have hl := coord q false
    rw [size,hq,sqrt_one] at hl
    exact (div_le_div₀ (by norm_num : (0:ℝ) ≤ 1) hl ht hh).trans (by simp)
  · simp [ht.le]

/-- The transverse direction is q. The long direction is (q_y,-q_x). -/
theorem residual {θ K τ : ℝ} {q : Pt} (x : Pt) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hq : sqr q = 1) (hw : 0 ≤ τ) (hk : |K| ≤ τ*|x false|/2) :
    |K*(x true-slope θ q*x false)| ≤
      θ*(τ*sqr x)/2 + θ⁻¹*(τ*size x*|proj q x|)/2 := by
  have hn : 0 ≤ size x := sqrt_nonneg _
  rw [abs_mul]
  unfold slope
  split
  · rename_i hy
    have hc : q true ≠ 0 := abs_pos.mp (ht.trans_le hy)
    rw [show x true- -q false/q true*x false = proj q x/q true by
      unfold proj;field_simp;ring,abs_div]
    have h := mul_le_mul (hk.trans (by gcongr;exact coord x false))
      (div_le_div_of_nonneg_left (abs_nonneg (proj q x)) ht hy)
      (by positivity) (show 0 ≤ τ*size x/2 by positivity)
    apply h.trans
    rw [← size_sq]
    have hh : 0 ≤ θ*(τ*size x^2)/2 := by positivity
    linarith only [hh,show τ*size x/2*(|proj q x|/θ) = θ⁻¹*(τ*size x*|proj q x|)/2 by ring]
  · rename_i hy
    rw [zero_mul,sub_zero]
    have h : |x false| ≤ θ * size x + |proj q x| := by
      have hid : x false = q true*(q true*x false-q false*x true)+q false*proj q x := by
        have hq' := congrArg (· * x false) hq
        unfold sqr at hq'
        dsimp only at hq'
        unfold proj
        linarith
      have ho : |q true*x false-q false*x true| ≤ size x := by
        apply le_of_sq_le_sq _ hn
        rw [sq_abs,size_sq]
        have h := congrArg (· * sqr x) hq
        unfold sqr at *
        dsimp only at h
        nlinarith only [h,sq_nonneg (q false*x false + q true*x true)]
      have hl := coord q false
      rw [size,hq,sqrt_one] at hl
      conv_lhs => rw [hid]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (not_le.mp hy).le ho (abs_nonneg _) ht.le)
        (mul_le_of_le_one_left (abs_nonneg _) hl)
    apply (mul_le_mul hk (coord x true) (abs_nonneg _) (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (by norm_num : (0:ℝ) ≤ 2)) hn).trans
    rw [← size_sq]
    have inv : 1 ≤ θ⁻¹ := one_le_inv₀ ht |>.mpr ht'
    linarith only [le_mul_of_one_le_left (show 0 ≤ τ*size x*|proj q x| by positivity) inv]
