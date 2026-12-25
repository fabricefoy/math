import InterpolationTraceReserve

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

variable {R}

lemma levy_mean (R : Program N live G) (l : live → ℝ) (P t : ℝ) :
    R.graph.initial (R.levy l P t) = R.graph.initial (R.graph.costAt (R.squareFee l P)) +
      2*t*(2*√3*R.graph.initial (R.graph.costAt (R.branchFee l))) := by
  simp only [Graph.initial,levy,mul_add,sum_add_distrib,mul_left_comm (_ / _) (2*t),
    mul_left_comm (_ / _) (2*√3),←mul_sum]

theorem early (H : R.Bounds l s P) (B : R.Band l s A P E u C) (hr : R.unit*s ≤ 1)
    (hi : ∀ v, R.graph.incoming v ≤ R.graph.load v) {k : ℝ} (hk : 0 < k)
    (mass : k*s^2 ≤ R.graph.totalLoad) (T : R.Tests l s A P E u C)
    (nn : 0 < probFloor u P E A) (nc : 0 < lengthFloor u P A) (n j : ℕ) :
    R.graph.earlyCount n j ≤ 8/(probFloor u P E A*lengthFloor u P A) *
      (√(2*(j:ℝ)*(factor P*E/k))+128*√3*E*j/(k*s)) := by
  have hs := B.scale
  have hu := B.energyPos
  have hp := H.radius
  have he : 0 < factor P := by unfold factor; positivity
  by_cases hz : j = 0
  · simp [hz,Graph.earlyCount]
  let t := √(2*(j:ℝ)*(factor P*E/k))
  have ht : 0 < t := by unfold t; positivity
  have ha := R.graph.live_cost (R.levy l P t) (by simp [levy,Graph.costAt])
    (R.levy_pos l P t hp ht.le) (R.graph.subinvariant hi) n j (R.lens t)
    (2*t*rent u P E A) (by
      intro g
      change R.lift3 t g.val g.val = 0
      simp [lift3,d3_zero,square])
    (scan_step H hr nn.le T ht.le n)
  rw [levy_mean] at ha
  have h := H.prices B hr hi hk mass
  have hh := ha.trans (mul_le_mul_of_nonneg_left (add_le_add h.1
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 (by positivity)) (by positivity))) (by positivity))
  have sq : t^2 = 2*(j:ℝ)*(factor P*E/k) := Real.sq_sqrt (by positivity)
  change _ ≤ _ * (t+_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  unfold rent at hh
  rw [show (128*√3*E*(j:ℝ)/(k*s))=4*√3*(j:ℝ)*(32*E/k/s) by ring]
  linarith only [hh,R.lens_floor n j t,sq]

end Program
end Excursion
