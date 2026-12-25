import InterpolationTraceBudget
import InterpolationTraceVector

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

lemma triangle3 (R : Program N live G) (x y z) :
    R.d3 x z ≤ R.d3 x y + R.d3 y z := by
  let D := fun i (b : Bool) => if b then R.Z i x-R.Z i y else R.Z i y-R.Z i z
  have h (i) : |(∑ b, (1:ℝ)*D i b)-1*(R.Z i x-R.Z i z)| ≤ 0 := by
    simp [D,Fintype.sum_bool]
  simpa [D,Fintype.sum_bool,d3,square] using vector_charge (fun _ => 1) (fun _ => zero_le_one)
    D (fun i => R.Z i x-R.Z i z) 1 0 h

def rent (u P E A : ℝ) := probFloor u P E A * lengthFloor u P A / 8

lemma departure (H : R.Bounds l s P) (nn : 0 ≤ probFloor u P E A) (T : R.Tests l s A P E u C) (g : G) :
    rent u P E A ≤ (∑ m, R.graph.kernel (some g) m * R.d3 (R.graph.tip g m) g.val) +
      2*√3*R.graph.bill (R.branchFee l) g := by
  let v := R.selectedGate g
  let K := probFloor u P E A
  have coins := T.coins v g.property
  have hh := R.graph.prob_add g
  rw [R.prob_right] at hh
  have cl : K ≤ R.graph.prob g false := by linarith only [hh,coins.2]
  have cr : K ≤ R.graph.prob g true := by rw [R.prob_right];exact coins.1
  have h := add_le_add ((mul_le_mul_of_nonneg_right cr (R.d3_nn _ _)).trans (H.side g true))
    ((mul_le_mul_of_nonneg_right cl (R.d3_nn _ _)).trans (H.side g false))

  rw [←mul_add,add_add_add_comm,←sum_add_distrib] at h
  simp only [←mul_add] at h
  have plus (m : R.graph.Mark) (d : ℝ) :
      (if R.graph.tag g (some m)=true then d else 0)+(if R.graph.tag g (some m)=false then d else 0) = d := by
    cases R.graph.tag g (some m) <;> simp
  simp only [plus] at h
  have gap := (gap_size H T g).trans ((R.triangle3 _ _ _).trans_eq
    (congrArg (_ + ·) (R.d3_comm g.val (R.parent v false))))
  unfold rent
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left gap nn).trans (h.trans_eq (by ring))

end Program
end Excursion
