import InterpolationTraceGrowth
import InterpolationTraceLaunch

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset
namespace Program

variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

variable {R} {fan h b β br r θ E₁ u₀ : ℝ}

namespace Prepared
variable (D : R.Prepared a l s A P u C fan h)
include D


omit D in
lemma room_contains (hp : 1 ≤ P) (hc : 0 < C) :
    1 ≤ room P C ∧ factor P*P^2 ≤ room P C ∧ 128*P^2 ≤ room P C ∧
    64*P^2+2 ≤ room P C ∧ 8*C ≤ room P C ∧ C^2 ≤ room P C^2 := by
  have hp' : 0 < P := by linarith
  have e : (1+P)^4 ≥ 1+4*P+6*P^2+4*P^3 := by linarith only [show 0 ≤ P^4 by positivity]
  have j : buffer P ≤ room P C := le_mul_of_one_le_right (by unfold buffer;positivity) (by linarith)
  have d : 10^6*(1+4*P+6*P^2+4*P^3) ≤ room P C :=
    le_trans (mul_le_mul_of_nonneg_left e (by norm_num)) j
  have hc' : 8*C ≤ room P C := by
    refine (mul_le_mul (b := buffer P) ?_ (show C ≤ 1+C by linarith) hc.le (by unfold buffer;positivity))
    unfold buffer
    linarith only [e,hp',sq_nonneg P,show 0 ≤ P^3 by positivity]
  have g : C ≤ room P C := by linarith
  refine ⟨?_,?_,?_,?_,hc',pow_le_pow_left₀ hc.le g 2⟩ <;>
    try unfold factor
  all_goals linarith only [d,hp',sq_nonneg P,show 0 ≤ P^3 by positivity]

lemma terms (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A) :
    Terms A P u C fan (allowance fan P C u A) := by
  have hp := D.chart.radius
  have hu' := D.budget.fee
  have hC := D.budget.cap
  have hA := D.budget.mult
  have hk := D.floor_pos
  have hk' : launchFloor fan C ≤ 1 := min_le_left _ _
  have hg := margin_pos hu' hp hA
  have hg' := margin_le hu' hp hA
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := room_contains hp hC
  have hf := (show 0 < room P C by linarith)
  have hn : room P C^2 ≤ allowance fan P C u A := by
    rw [allowance,le_div_iff₀ (by positivity)]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤10^4))
      (mul_le_one₀ hk' (sq_nonneg _) (pow_le_one₀ hg.le hg')) (by positivity) (by positivity) |>.trans_eq (mul_one _)
  have hroom := (le_self_pow₀ h1 (by norm_num : (2:ℕ)≠0)).trans hn
  have big : room P C/launchFloor fan C ≤ allowance fan P C u A := by
    rw [allowance,div_le_div_iff₀ hk (by positivity)]
    have z := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hg.le hg') (mul_pos hf hk).le
    linarith only [z,mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by norm_num : (2:ℕ)≠0)) hk.le,mul_pos hf hk]
  refine ⟨h1.trans hroom,(div_le_div_of_nonneg_right h3 hk.le).trans big,
    (div_le_div_of_nonneg_right h2 hk.le).trans big,h4.trans hroom,h5.trans hroom,h6.trans hn,?_⟩
  have sm : margin u P A * A ≤ 1 := by
    have hx : probFloor u P (P^2) A * A ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA.le).trans ?_
      rw [show u^3/(P*P^2*A)*A=u^3/(P^3) by field_simp;ring]
      exact div_le_one_of_le₀ (pow_le_pow_left₀ hu'.le (hu.trans hp) 3) (by positivity)
    unfold margin
    have hb : 0 < probFloor u P (P^2) A := by unfold probFloor;positivity
    linarith only [hx,mul_le_mul_of_nonneg_left (show lengthFloor u P A ≤ 1 from min_le_left _ _) (mul_pos hb hA).le]
  have lim : A*(1+P/u) ≤ A*C := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith : P ≤ P^2) hu'.le)) hc
  refine lim.trans ?_
  rw [allowance,le_div_iff₀ (by positivity)]
  have zz := mul_le_mul_of_nonneg_left (mul_le_one₀ sm hg.le hg') hC.le
  have rr := mul_le_mul_of_nonneg_left hk' (show 0 ≤ A*C*margin u P A^2 by positivity)
  linarith only [zz,rr,h1,h5,le_self_pow₀ h1 (by norm_num : (2:ℕ)≠0)]

end Prepared

end Program
end Excursion
