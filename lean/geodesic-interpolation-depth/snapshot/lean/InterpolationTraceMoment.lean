import InterpolationTraceLocal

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
def branchFee (R : Program N live G) (l : ↥live → ℝ) := R.ticket l (32*R.unit)
def squareFee (R : Program N live G) (l : ↥live → ℝ) (P : ℝ) := R.ticket l (factor P)

namespace Bounds
variable (H : R.Bounds l s P) (hr : R.unit*s ≤ 1)
include H

lemma endpoint (g : G) (go : List (Label live) → Prop) (go0 : go []) (i) :
    |R.graph.cutMean g go (R.Z i) - R.Z i g.val| ≤ R.graph.bill (R.branchFee l) g := by
  have h := R.hu
  have hs (d : ℝ) (hd : |d| = 1) :
      d*(R.graph.cutMean g go (R.Z i)-R.Z i g.val) ≤ R.graph.bill (R.branchFee l) g := by
    let F := fun v => d * R.Z i v
    have st : ∀ v, R.graph.stepBound F (R.branchFee l) v := by
      apply R.check_step
      intro j
      rw [show -R.defect F j = -d*R.defect (R.Z i) j by unfold F defect; ring]
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_neg,hd,one_mul]
      exact H.center i j
    have ht := R.graph.end_bound g _ (R.ticket_nn (by positivity)) go go0 F st
    simp only [Graph.cutMean,F,mul_sub,sum_sub_distrib,← sum_mul,R.graph.complete,
      mul_one,mul_left_comm d,← mul_sum] at ht ⊢
    rw [one_mul] at ht
    simp only [mul_sum,mul_left_comm d]
    exact ht
  exact abs_le.mpr ⟨by linarith only [hs (-1) (by norm_num)],by linarith only [hs 1 (by norm_num)]⟩

include hr
lemma stopped_energy (g : G) (go : List (Label live) → Prop) :
    R.graph.cutMean g go (fun v => R.square v g.val) ≤
       R.graph.bill (R.squareFee l P) g := by
  have hp := H.radius
  have hh := R.graph.test_bound g (R.squareFee l P)
    (R.ticket_nn (by unfold factor; positivity)) go (fun v => R.square v g.val)
    (R.check_step _ (H.local_square hr g.val))
  simpa only [square,sub_self,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    sum_const_zero,zero_add] using hh

lemma jump_bound (g : G) :
    ∑ i, R.graph.kernel (some g) i * R.graph.jump (some g) i ^2 ≤
        R.graph.bill (R.squareFee l P) g := by
  have hf (i) (hi : R.graph.edges i ∈ R.graph.book g) :
      R.graph.jump (some g) i ^2 = R.square (R.graph.tip g i) g.val := by
    rw [Graph.jump,if_pos hi,Graph.delta,if_pos hi,square_formula]
    exact Real.sq_sqrt (add_nonneg (sqr_nonneg _) (sq_nonneg _))
  have hp := H.radius
  have hh := R.graph.book_lim g (fun v => R.square v g.val) _ (R.squareFee l P)
    hf (R.ticket_nn (by unfold factor; positivity)) (R.check_step _ (H.local_square hr g.val))
  simpa [square] using hh

end Bounds

lemma drift_step (R : Program N live G) (H : R.Bounds l s P) (x : Option G) :
    R.graph.full x ≤ 2 * R.graph.costAt (R.branchFee l) x := by
  cases x with
  | none => simp [Graph.full,Graph.delta,Graph.costAt,size,sqr]
  | some g =>
    have h := R.hu
    have hp := R.graph.pay_pos (R.branchFee l) (R.ticket_nn (by positivity)) (some g)
    have bd (i : Fin 3) : |∑ m, R.graph.kernel (some g) m *
        (R.Z i (R.graph.tip g m) - R.Z i g.val)| ≤ R.graph.bill (R.branchFee l) g := by
      have t := H.endpoint g (fun _ => True) trivial i
      simp only [Graph.cutMean,Graph.all_path,← R.graph.kernel_test g
        (fun l => R.Z i (R.graph.dest g.val l))] at t
      simp only [mul_sub,sum_sub_distrib,← sum_mul,Graph.kernel_total,one_mul,Graph.tip]
      exact t
    have coord (i : Bool) : |(∑ j, R.graph.kernel (some g) j • R.graph.delta (some g) j) i| ≤
        R.graph.bill (R.branchFee l) g := by
      rw [sum_apply]
      have he (j) : R.graph.kernel (some g) j * R.graph.delta (some g) j i =
          R.graph.kernel (some g) j*(R.graph.base (R.graph.tip g j) i-R.graph.base g.val i) := by
        rw [Graph.delta]
        split
        · rfl
        rename_i hj
        cases j with
        | none => simp [Graph.kernel]
        | some j => simp [Graph.edges] at hj; simp [Graph.kernel,hj]
      simp only [Pi.smul_apply,smul_eq_mul,he]
      cases i
      · simpa only [Z,show (0 : Fin 3) ≠ 2 by decide,if_false,show decide ((0 : Fin 3)=1) = false by decide] using bd 0
      simpa only [Z,show (1 : Fin 3) ≠ 2 by decide,if_false,decide_true] using bd 1
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) hp,?_⟩
    change _ ≤ (2*R.graph.bill (R.branchFee l) g)^2
    unfold sqr
    nlinarith only [sq_le_sq.mpr ((coord true).trans (le_abs_self _)),
      sq_le_sq.mpr ((coord false).trans (le_abs_self _)),sq_nonneg (R.graph.bill (R.branchFee l) g)]

end Program
end Excursion
