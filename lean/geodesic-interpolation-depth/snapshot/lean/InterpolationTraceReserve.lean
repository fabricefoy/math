import InterpolationTraceScan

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

namespace Bounds
variable (H : R.Bounds l s P) (B : R.Band l s A P E u C) (hr : R.unit*s ≤ 1)
    (hi : ∀ v, R.graph.incoming v ≤ R.graph.load v)
include H B hr hi

lemma prices {k : ℝ} (hk : 0 < k) (mass : k*s^2 ≤ R.graph.totalLoad) :
    R.graph.initial (R.graph.costAt (R.squareFee l P)) ≤ factor P*E/k ∧
    R.graph.initial (R.graph.costAt (R.branchFee l)) ≤ 32*E/k/s := by
  have hs := B.scale
  have he := B.energyPos
  have hv := H.radius
  have hu := R.hu
  have pay (f : Option G → ℝ) {d : ℝ} (hp : 0 ≤ d)
      (hh : R.graph.totalLoad*R.graph.initial f ≤ d*s^2) : R.graph.initial f ≤ d/k := by
    rw [le_div_iff₀ hk]
    apply le_of_mul_le_mul_right _ R.graph.positive
    linarith only [mul_le_mul_of_nonneg_left mass hp,mul_le_mul_of_nonneg_right hh hk.le]
  constructor
  · apply pay _ (by unfold factor;positivity)
    exact (R.mean_charge B hi (show 0 ≤ factor P by unfold factor;positivity)).trans_eq
      (mul_assoc _ _ _).symm
  rw [le_div_iff₀ hs]
  have hf := R.mean_charge B hi (show 0 ≤ 32*R.unit by positivity)
  have hh := mul_le_mul_of_nonneg_right hr (mul_pos he (sq_pos_of_pos hs)).le
  have hf' := mul_le_mul_of_nonneg_right hf hs.le
  rw [mul_assoc] at hf'
  have hz := R.graph.positive
  rw [le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ hz
  unfold branchFee
  linarith only [mul_le_mul_of_nonneg_left mass (mul_pos (by norm_num : (0:ℝ)<32) he).le,
    mul_le_mul_of_nonneg_right hh (by linarith only [hk] : 0 ≤ 32*k),
    mul_le_mul_of_nonneg_right hf' hk.le]

lemma box {k : ℝ} (hk : 0 < k) (mass : k*s^2 ≤ R.graph.totalLoad) (n : ℕ) {B₁ : ℝ} (hb : 0 < B₁) :
    let exit := R.graph.escaped (fun g v => R.square v g.val) (B₁^2/4)
    (R.graph.law n).mass (fun x => exit x ∨ exit x.swap) ≤ 8*n*(factor P*E/k)/B₁^2 := by
  have hp := H.radius
  refine le_trans (R.graph.pair_box n (fun g v => R.square v g.val) (B₁^2/4) _ (by positivity)
    (fun g => by simp [square]) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (R.graph.costAt (R.squareFee l P)) rfl
    (R.graph.pay_pos _ (R.ticket_nn (by unfold factor;positivity)))
    (fun g => square_step H hr g.val) (R.graph.subinvariant hi) (H.prices B hr hi hk mass).1) (le_of_eq (by ring))

end Bounds

end Program
end Excursion
