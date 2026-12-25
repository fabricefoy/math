import InterpolationTraceMass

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

lemma avg_kernel (R : Program N live G) (f : Option G → ℝ) (t : ℝ)
    (h : ∀ g : G, f (some g) ≤ t*R.graph.bill (R.ticket l a) g) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (B : R.Band l s A P E u C)
    (hi : ∀ v, R.graph.incoming v ≤ R.graph.load v) :
    R.graph.totalLoad*R.graph.initial f ≤ t*(a*(E*s^2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (R.mean_charge B hi ha) ht)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ R.graph.positive.le
  rw [Graph.initial,Graph.initial,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h g) (div_nonneg (R.positive _).le R.graph.positive.le)

lemma load_ceiling (R : Program N live G) (B : R.Band l s A P E u C)
    (hw : ∀ j : ↥live, j.val ∈ G → R.visits j.val*s ≤ 1+P/u) :
    R.graph.totalLoad ≤ A*(1+P/u)*s^2 := by
  have hs := B.scale
  have he := B.fee
  have hp := B.pairPos
  apply le_of_mul_le_mul_right _ hs
  rw [Graph.totalLoad,sum_mul]
  apply le_trans (b:=∑ _g : G, (1+P/u))
  · exact sum_le_sum fun g _ => hw (R.selectedGate g) g.property
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  have h := (Nat.cast_le.mpr (card_le_card R.selected) : (G.card:ℝ) ≤ live.card)
  linarith only [mul_le_mul_of_nonneg_right (h.trans B.count) (by positivity : 0 ≤ 1+P/u)]

namespace Bounds
variable (H : R.Bounds l s P) (B : R.Band l s A P E u C) (hr : R.unit*s ≤ 1)
    (hi : ∀ v, R.graph.incoming v ≤ R.graph.load v)
include H

include hr hi B
lemma moments {k : ℝ} (hk : 0 < k) (mass : k*s^2 ≤ R.graph.totalLoad) :
    R.graph.jumpLaw.E (fun x => x^2) ≤ factor P*E/k ∧
    R.graph.initial R.graph.full ≤ (64*E/k)/s ∧
    R.graph.launch.E (R.graph.mismatch (R.witnessSignal R.Kgood)) ≤ (128*E/k)/s := by
  have hs := B.scale
  have he := B.energyPos
  have ht := R.graph.positive
  have hu := R.hu
  have hp := H.radius
  have hf : 0 ≤ factor P := by unfold factor; positivity
  have move (x y : ℝ) (hy : 0 ≤ y) (hxy : R.graph.totalLoad*x ≤ y*s^2) : x ≤ y/k := by
    rw [le_div_iff₀ hk]
    apply le_of_mul_le_mul_right _ ht
    have hh := mul_le_mul_of_nonneg_left mass hy
    linarith only [hh,mul_le_mul_of_nonneg_right hxy hk.le]
  refine ⟨?_,?_,?_⟩
  · rw [Graph.initial_sum]
    apply move _ _ (by positivity)
    have h := avg_kernel R (fun v => ∑ i, R.graph.kernel v i * R.graph.jump v i^2) 1 (fun g => (H.jump_bound hr g).trans_eq (one_mul _).symm)
      zero_le_one hf B hi
    linarith only [h]
  · rw [le_div_iff₀ hs]
    apply move _ _ (by positivity)
    have h := avg_kernel R R.graph.full 2 (fun g => R.drift_step H (some g)) (by norm_num)
      (show 0 ≤ 32*R.unit by positivity) B hi
    linarith only [mul_le_mul_of_nonneg_right h hs.le,
      mul_le_mul_of_nonneg_right hr (mul_pos he (sq_pos_of_pos hs)).le]
  · rw [le_div_iff₀ hs]
    apply move _ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (H.branch_launch hr B R.Kgood hi) hs.le]

end Bounds

end Program
end Excursion
