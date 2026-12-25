import InterpolationGainSquare

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

namespace Source
variable {R} {a s A P E u C : ℝ} {l : ↥live → ℝ}
variable (D : R.Source a l) (B : R.Band l s A P E u C)
include D

lemma locate (g : live) :
    R.visits g.val * |R.defect (R.corrected a) g| ≤
      R.momentum a l g + R.visits g.val*|(D.chord g).sine| := by
  have hd := (D.chord g).heightEq
  rw [hd]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (R.positive g.val).le).trans
  rw [mul_add,abs_mul]
  apply add_le_add _ le_rfl
  have hw := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (D.chord g).shift (abs_nonneg
      (R.corrected a (R.parent g true)-R.corrected a (R.parent g false)))) (R.positive g.val).le
  unfold momentum linear
  linarith only [hw]

include B

lemma total_defect (ht : R.unit ≤ 1) :
    (∑ g : live, R.visits g.val * |R.defect (R.corrected a) g|) ≤
      (∑ g, R.momentum a l g) + 64*E*s^2 := by
  apply le_trans _ (add_le_add le_rfl
    (show 64*(∑ g, R.cost l g) ≤ 64*E*s^2 by linarith only [B.energy]))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  exact (D.locate g).trans (add_le_add le_rfl (by
    unfold cost linear
    linarith only [mul_le_mul_of_nonneg_left ((D.chord g).rough (B.length _) ht)
      (R.positive g.val).le]))

/-- The momentum estimate precedes all selection. D₁ is the trapping radius
factor and U the all-vertex height cap in units aT³. -/
theorem global_momentum {D₁ : ℝ}
    (hd : 1 ≤ D₁) (energy : E = D₁^2)
    (hr : R.unit*s ≤ 1)
    (hF : ∀ v, |R.corrected a v| ≤ (100*E+1)*s^2) (hs : 1 ≤ s) :
    (∑ g, R.momentum a l g) ≤
      16*D₁*(32*D₁+2)*(100*E+1)*(R.unit*s)*s^2 := by
  let U := (100*E+1)*s^2
  let V := ∑ g, R.squareCost a g
  let M := ∑ g, R.momentum a l g
  have ht := R.hu
  have he := B.energyPos
  have hs' := B.scale
  have hd' : 0 < D₁ := by linarith
  have hu : 0 < U := by unfold U; positivity
  have ht' : R.unit ≤ 1 := by nlinarith
  have H : V ≤ U^2 + 2*U*(M + 64*E*s^2) := (D.square_budget hF).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.total_defect B ht') (by positivity)))
  have hv : V ≤ ((32*D₁+2)*U)^2 := by
    have hm : 128*U*E*s^2 ≤ 2*U^2 := by
      have hi : 64*E*s^2 ≤ U := by unfold U; nlinarith [mul_nonneg he.le (sq_nonneg s)]
      linarith only [mul_le_mul_of_nonneg_left hi hu.le]
    have hpair := B.dual a (32*U*R.unit)
    have hy : (32*U*R.unit)^2*(E*s^2) ≤ (32*U)^2*E := by
      have Hrs := pow_le_pow_left₀ (mul_nonneg ht.le hs'.le) hr 2
      linarith only [mul_le_mul_of_nonneg_left Hrs (mul_nonneg (sq_nonneg (32*U)) he.le)]
    have hp : 2*(32*U)*M ≤ 16*(V+(32*U)^2*E) := by
      refine le_of_mul_le_mul_left ?_ ht
      linarith only [hpair,mul_le_mul_of_nonneg_left hy ht.le]
    rw [energy] at hp
    nlinarith only [H,hm,hp,mul_le_mul_of_nonneg_right hd (sq_nonneg U)]
  let Q := (32*D₁+2)*U
  have hq : 0 < Q := by unfold Q; positivity
  have Hq := B.dual a (Q/(D₁*s))
  rw [energy,show (Q/(D₁*s))^2*(D₁^2*s^2)=Q^2 by field_simp; ring] at Hq
  have hqm : 2*(Q/(D₁*s))*M ≤ 16*R.unit*(Q^2+Q^2) :=
    Hq.trans (mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) (by positivity))
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hqm
  have final : M ≤ 16*R.unit*Q*D₁*s := by
    refine le_of_mul_le_mul_left ?_ hq
    linarith only [hqm]
  unfold Q U at final
  linarith only [final]

end Source
end Program
end Excursion
