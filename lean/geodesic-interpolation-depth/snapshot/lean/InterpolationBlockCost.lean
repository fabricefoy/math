import InterpolationBlockChoice

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)

def fee (f : ℝ → ℝ) (v : Option G) := (A.nextLaw v).E (fun i => f (A.jump v i))

lemma fee_nn {f : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ f x) (v : Option G) :
    0 ≤ A.fee f v := (A.nextLaw v).nnE fun i => h _ (A.jump_nn _ i)

lemma path_charge (hd : A.dominated) {m : ℕ} (hm : 0 < m) (n n' : ℕ) (rho : ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) (hp : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hdiff : ∀ v, fnorm (A.pastQ n rho v - A.pastQ n' rho v) ≤ A.fee f v) :
    (A.history m).E (fun z => fnorm (piece (A.seqQ n rho (some z.1) z.2) m 0 -
      piece (A.seqQ n' rho (some z.1) z.2) m 0)) ≤ A.jumpLaw.E f := by
  let F := A.fee f
  have eq (k : ℕ) (v : Option G) :
      (A.words k v).E (fun w => ∑ i ∈ range k, F ((w.take i).foldl A.advance v)) = A.visit F k v := by
    induction k generalizing v with
    | zero => simp [words,visit,Avg.unit]
    | succ k ih =>
      rw [draw_eq,visit]
      simp only [sum_range_succ',List.take_zero,List.foldl_nil,List.take_succ_cons,
        List.foldl_cons, Avg.add,Avg.scalar,ih, mul_add,sum_add_distrib,← sum_mul,A.kernel_total,one_mul,
        add_comm (F v)]
  have hz : F none = 0 := by simp [F,fee,nextLaw,Avg.finite,jump,hf]
  have hs := A.charge_iter F hz (A.fee_nn hp) hd m
  have hh : A.inLaw (A.visit F m) ≤ (m:ℝ)*A.jumpLaw.E f := by
    change (∑ g : G, A.load g.val/A.totalLoad * A.visit F m (some g)) ≤
      (m:ℝ)*(∑ g : G, A.load g.val/A.totalLoad * F (some g))
    simp only [div_mul_eq_mul_div,← Finset.sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs A.positive.le
  rw [← one_mul (A.jumpLaw.E f),← inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0), mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (m:ℝ)⁻¹))
  have ident : A.inLaw (A.visit F m) = (A.history m).E
      (fun z => ∑ i ∈ range m, F ((z.2.take i).foldl A.advance (some z.1))) :=
    congrArg A.launch.E (funext fun g => (eq m (some g)).symm)
  rw [ident, ← Avg.mul]
  apply Avg.mono
  intro z
  simp only [piece,zero_mul,zero_add,← smul_sub,← sum_sub_distrib,scale_norm,abs_of_pos (by positivity : 0 < (m:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((total_norm _ _).trans
    (sum_le_sum fun i _ => hdiff _)) (by positivity)
