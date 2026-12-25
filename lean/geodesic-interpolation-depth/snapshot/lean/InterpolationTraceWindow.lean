import InterpolationTraceSelect

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
namespace Program

variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

variable {R} {fan h b β br r θ E₁ u₀ : ℝ}

namespace Prepared
variable (D : R.Prepared a l s A P u C fan h)
include D


theorem early_scale (n j : ℕ) :
    R.graph.earlyCount n j ≤ allowance fan P C u A * (√(j:ℝ)+j/s) := by
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  have hc := D.budget.cap
  have hs := D.budget.scale
  have hk := D.floor_pos
  have hu' := margin_pos hu hp ha
  have l1 := margin_le hu hp ha
  have lk : launchFloor fan C ≤ 1 := min_le_left _ _
  obtain ⟨hd,he,hf,_⟩ := room_contains hp hc
  have hr : 0 < room P C := by linarith
  have hR := le_self_pow₀ hd (by norm_num : (2:ℕ)≠0)
  have lift : 2*room P C/launchFloor fan C ≤ 10^4*room P C^2/(launchFloor fan C*margin u P A) := by
    rw [div_le_div_iff₀ hk (by positivity)]
    have y := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ room P C*launchFloor fan C)
    linarith only [y,mul_le_mul_of_nonneg_right hR hk.le,mul_pos hr hk]
  have co : 8/(probFloor u P (P^2) A*lengthFloor u P A) * (2*room P C/launchFloor fan C) ≤
      allowance fan P C u A := by
    rw [show probFloor u P (P^2) A*lengthFloor u P A=100*margin u P A by unfold margin; ring]
    refine le_trans (mul_le_mul_of_nonneg_left lift (by positivity)) ?_
    rw [allowance,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < room P C^2*launchFloor fan C*margin u P A^2 by positivity]
  have hx : √(2*(j:ℝ)*(factor P*P^2/launchFloor fan C)) ≤
      2*room P C/launchFloor fan C * √(j:ℝ) := by
    rw [mul_comm (2:ℝ),mul_assoc,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm _ (√(j:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity)]
    have v := mul_le_mul_of_nonneg_right he hk.le
    rw [show 2*(factor P*P^2/launchFloor fan C)*launchFloor fan C^2=
       2*(factor P*P^2)*launchFloor fan C by field_simp; ring]
    linarith only [v,mul_le_of_le_one_right hr.le lk,hR,hr]
  have hz : 128*√3*P^2*j/(launchFloor fan C*s) ≤ 2*room P C/launchFloor fan C*(j/s) := by
    rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hf, mul_le_mul_of_nonneg_right (show √3 ≤ (2:ℝ) by rw [Real.sqrt_le_iff];norm_num) (sq_nonneg P)]
  refine (D.contacts n j).trans ?_
  have pn := D.coins_positive
  exact (mul_le_mul_of_nonneg_left (add_le_add hx hz) (by have hp₀ := pn.1;have hc₀ := pn.2;positivity)).trans
    (by rw [←mul_add,←mul_assoc]; exact mul_le_mul_of_nonneg_right co (by positivity))

end Prepared

end Program
end Excursion
