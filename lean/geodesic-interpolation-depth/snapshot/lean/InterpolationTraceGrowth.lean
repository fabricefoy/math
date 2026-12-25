import InterpolationTraceContacts

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C fan h : ℝ}
variable {R}

def margin (u P A : ℝ) := probFloor u P (P^2) A * lengthFloor u P A / 100
def room (P C : ℝ) := buffer P * (1+C)
def allowance (fan P C u A : ℝ) :=
  10^4*room P C^2/(launchFloor fan C*margin u P A^2)

lemma margin_pos (hu : 0 < u) (hp : 1 ≤ P) (ha : 0 < A) : 0 < margin u P A := by
  unfold margin probFloor lengthFloor
  positivity

lemma margin_le (hu : 0 < u) (hp : 1 ≤ P) (ha : 0 < A) :
    margin u P A ≤ 1 := by
  have h := mul_le_mul (min_le_left (1/4 : ℝ) (u^3/(P*P^2*A)))
    (min_le_left 1 (u^2/(P*A))) (by positivity) (by norm_num)
  unfold margin probFloor lengthFloor
  linarith only [h]

theorem fourth_power (hu : 0 < u) (hp : 1 ≤ P) (ha : 1 ≤ A) (hf : 0 < fan) (hc : 0 < C) :
    allowance fan P C u A ≤ allowance fan P C u 1 * A^4 := by
  have hA : 0 < A := by linarith
  have hk : 0 < launchFloor fan C := by unfold launchFloor loadFloor;positivity
  have hm := margin_pos hu hp hA
  have h1 := margin_pos hu hp zero_lt_one
  have min_mul_of_nonneg_right (x y : ℝ) (_ : 0 ≤ A) : min x y * A = min (x*A) (y*A) := by
    rcases le_total x y with l | l
    · rw [min_eq_left l,min_eq_left (mul_le_mul_of_nonneg_right l hA.le)]
    rw [min_eq_right l,min_eq_right (mul_le_mul_of_nonneg_right l hA.le)]
  have down (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      min x (y/(P*A))*A ≥ min x (y/(P*1)) := by
    rw [min_mul_of_nonneg_right _ _ hA.le, show y/(P*A)*A=y/(P*1) by field_simp; ring]
    exact min_le_min (le_mul_of_one_le_right hx.le ha) le_rfl
  have hmin : margin u P 1 ≤ margin u P A * A^2 := by
    have hc' : lengthFloor u P 1 ≤ lengthFloor u P A * A := down 1 _ zero_lt_one (by positivity)
    have hb : probFloor u P (P^2) 1 ≤ probFloor u P (P^2) A * A := by
      unfold probFloor
      rw [min_mul_of_nonneg_right _ _ hA.le,show u^3/(P*P^2*A)*A = u^3/(P*P^2*1) by field_simp; ring]
      exact min_le_min (le_mul_of_one_le_right (by norm_num) ha) le_rfl
    unfold margin
    linarith only [mul_le_mul hb hc' (by unfold lengthFloor;positivity) (by unfold probFloor;positivity)]
  unfold allowance
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq := pow_le_pow_left₀ h1.le hmin 2
  linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 10^4*room P C^2*launchFloor fan C)]

end Program
end Excursion
