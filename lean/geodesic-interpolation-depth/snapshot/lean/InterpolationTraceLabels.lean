import InterpolationTraceMoment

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

lemma drift_face (g : G) (b i : Bool) (K : G → ℝ) :
    (R.graph.prob g b • (R.witnessSignal K).xi g b - R.graph.firstVec g b) i =
      -(∑ m, R.graph.kernel (some g) m * R.micro (fun v => R.graph.base v i) g b m) := by
  simp only [Graph.prob,Graph.nextLaw,Block.Avg.finite,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Graph.firstVec,sum_apply,sum_mul,←sum_sub_distrib,←sum_neg_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hh : (R.witnessSignal K).xi g b i =
      R.graph.base (R.parent (R.selectedGate g) b) i - R.graph.base g.val i := by
    simp [graph,witnessSignal,mul_sub]
  rw [hh]
  by_cases hj : R.graph.edges m ∈ R.graph.book g
  · simp only [micro,Graph.delta,if_pos hj]
    split <;> simp; ring
  have he : R.graph.kernel (some g) m = 0 := by
    cases m with
    | none => rfl
    | some m => simp [Graph.edges] at hj; simp [Graph.kernel,hj]
  simp [he]

variable {R}

lemma size_rect (x : Pt) {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, |x i| ≤ B) :
    size x ≤ 2*B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold sqr
  nlinarith only [sq_le_sq.mpr ((h true).trans (le_abs_self _)),
    sq_le_sq.mpr ((h false).trans (le_abs_self _)),sq_nonneg B]

namespace Bounds
variable (H : R.Bounds l s P)
include H
lemma signed_micro (g : G) (b : Bool) (i : Fin 3) :
    |∑ m, R.graph.kernel (some g) m * R.micro (R.Z i) g b m| ≤ R.graph.bill (R.branchFee l) g :=
  R.signed_fee _ (by have := R.hu; positivity) (H.center i) g b

lemma branch_cost (K : G → ℝ) (g : G) :
    R.graph.mismatch (R.witnessSignal K) g ≤ 4*R.graph.bill (R.branchFee l) g := by
  have hu := R.hu
  have hn : 0 ≤ R.graph.bill (R.branchFee l) g :=
    R.graph.pay_pos _ (R.ticket_nn (by positivity)) (some g)
  have h (b : Bool) : size (R.graph.prob g b • (R.witnessSignal K).xi g b - R.graph.firstVec g b) ≤
      2*R.graph.bill (R.branchFee l) g := by
    apply size_rect _ hn
    intro i
    rw [R.drift_face,abs_neg]
    cases i
    · simpa [Z] using H.signed_micro g b 0
    simpa [Z] using H.signed_micro g b 1
  rw [Graph.mismatch,Fintype.sum_bool]
  linarith only [h true,h false]

lemma branch_launch (hr : R.unit*s ≤ 1) (B : R.Band l s A P E u C) (K : G → ℝ) (hi : ∀ v, R.graph.incoming v ≤ R.graph.load v) :
    R.graph.totalLoad*R.graph.launch.E (R.graph.mismatch (R.witnessSignal K)) ≤ 128*E*s := by
  have hu := R.hu
  have he := B.energyPos
  have hs := B.scale
  have hf := R.mean_charge B hi (show 0 ≤ 32*R.unit by positivity)
  change R.graph.totalLoad * (∑ g : G, R.graph.load g.val / R.graph.totalLoad *
    R.graph.mismatch (R.witnessSignal K) g) ≤ _
  refine le_trans (b := 4*(R.graph.totalLoad * R.graph.initial (R.graph.costAt (R.branchFee l)))) ?_ ?_
  · rw [mul_left_comm,Graph.initial]
    apply mul_le_mul_of_nonneg_left _ R.graph.positive.le
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_

    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (H.branch_cost K i) (div_nonneg (R.graph.pos _).le R.graph.positive.le)
  have hh := mul_le_mul_of_nonneg_right (show R.unit*s ≤ 1 from by assumption) (mul_pos he hs).le
  unfold branchFee
  linarith only [hh,hf]
end Bounds

end Program
end Excursion
