import InterpolationGainSine
import InterpolationGainCut

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

variable {R} {a s A P E u C : ℝ} {l : ↥live → ℝ}

def squareCost (R : Program N live G) (a : ℝ) (g : live) :=
  R.visits g.val * R.variance g *
    (R.corrected a (R.parent g true)-R.corrected a (R.parent g false))^2

def momentum (R : Program N live G) (a : ℝ) (l : ↥live → ℝ) (g : live) :=
  16*R.unit*R.linear l g*|R.corrected a (R.parent g true)-R.corrected a (R.parent g false)|

lemma momentum_nn (g : live) (hl : 0 ≤ l g) : 0 ≤ R.momentum a l g := by
  have := R.positive g.val
  have := R.hu
  have := R.variance_nn g
  unfold momentum linear
  positivity

/-- Weighted square completion, with a free multiplier. -/
theorem Band.dual (B : R.Band l s A P E u C) (a q : ℝ) :
    2*q*(∑ g, R.momentum a l g) ≤
      16*R.unit*((∑ g, R.squareCost a g) + q^2*(E*s^2)) := by
  have hT := R.hu
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left B.energy (sq_nonneg q))) (by positivity))
  rw [mul_sum,mul_sum _ _ (q^2),← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro g _
  have hn := mul_nonneg (mul_nonneg (show 0 ≤ 16*R.unit by positivity)
    (R.positive g.val).le) (R.variance_nn g)
  have h := mul_nonneg hn (sq_nonneg
    (|R.corrected a (R.parent g true)-R.corrected a (R.parent g false)|-q*l g))
  rw [sub_sq,sq_abs] at h
  unfold momentum squareCost cost linear
  linarith only [h]

variable (R)
structure Source (a : ℝ) (l : ↥live → ℝ) where
  out : Fin N
  balance : ∀ v, R.visits v = (if v = out then 1 else 0) + R.graph.incoming v
  generator : ∀ v ∉ live, R.height v = 0
  chord : ∀ g, R.Chord a l g

namespace Source
variable {R} (D : R.Source a l)
include D

lemma boundary (f : Fin N → ℝ) (hf : ∀ v ∉ live, f v ≤ 1/4) :
    (∑ g : live, R.visits g.val * R.defect f g) ≥ f D.out-1/4 := by
  rw [R.edge_balance _ D.balance]
  have h := R.edge_balance _ D.balance (fun _ => 1)
  simp [defect] at h
  have h' := sum_le_sum (s := liveᶜ) (f := fun v => R.visits v*f v)
    (g := fun v => R.visits v*(1/4)) (fun v hv =>
      mul_le_mul_of_nonneg_left (hf v (mem_compl.mp hv)) (R.positive v).le)
  rw [← sum_mul] at h'
  linarith

lemma height_floor :
    R.height D.out / (a*R.unit^3) - 1/2 ≤
      ∑ g : live, R.visits g.val * R.defect (R.corrected a) g := by
  have h := D.boundary (R.corrected a) (by
    intro v hv
    rw [corrected,D.generator v hv,zero_div,zero_add]
    linarith [Real.cos_le_one (2*(R.coord v false / R.unit))])
  unfold corrected at h ⊢
  linarith [Real.neg_one_le_cos (2*(R.coord D.out false / R.unit))]

lemma square_budget {U : ℝ}
    (hF : ∀ v, |R.corrected a v| ≤ U) :
    (∑ g : live, R.squareCost a g) ≤ U^2 +
      2*U*∑ g : live, R.visits g.val * |R.defect (R.corrected a) g| := by
  have h₁ := sum_le_sum (s := univ) (f := R.squareCost a)
    (g := fun g : ↥live => -(R.visits g.val*R.defect (fun v => (R.corrected a v)^2) g) +
      2*U*(R.visits g.val*|R.defect (R.corrected a) g|)) (by
        intro g _
        dsimp only
        rw [squareCost,mul_assoc,R.variance_step]
        have hi := le_trans (le_abs_self (R.corrected a g.val * R.defect (R.corrected a) g))
          ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hF g.val) (abs_nonneg _)))
        linarith only [mul_le_mul_of_nonneg_left hi (R.positive g.val).le,
          mul_nonneg (R.positive g.val).le (sq_nonneg (R.defect (R.corrected a) g))])
  rw [sum_add_distrib,sum_neg_distrib,← mul_sum] at h₁
  have h₂ := R.edge_balance _ D.balance (fun v => (R.corrected a v)^2)
  have ht := sum_le_sum (s := liveᶜ) (f := fun v => R.visits v*(R.corrected a v)^2)
    (g := fun v => R.visits v*U^2) (fun v _ => mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hF v) 2) (R.positive v).le)
  have hw := R.edge_balance _ D.balance (fun _ => 1)
  simp [defect] at hw
  rw [← sum_mul] at ht
  rw [show ∑ v ∈ liveᶜ, R.visits v = 1 by linarith] at ht
  linarith only [h₁,h₂,ht,sq_nonneg (R.corrected a D.out)]

end Source
end Program
end Excursion
