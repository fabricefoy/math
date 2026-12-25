import InterpolationRankSquare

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

open Launch
namespace Graph
variable (A : Graph G E)

variable (S : Signal (G := G)) {b β br r : ℝ} (U : A.Selected b β br r)

def costQ (g : G) := A.mismatch S g + A.lost U.level (some g)

lemma transverse (g : G) (q : Pt) (hq : sqr q = 1) {C : ℝ}
    (hc : ∀ a, size (S.xi g a) ≤ C) :
    A.tau g * Launch.proj q (diffV S g)^2 ≤
      quad (A.Q U.level (some g)) q + 2*C*A.costQ S U g := by
  apply (A.binary_dom S g q).trans
  have hb := add_le_add (A.one_bit S U g q hq true (hc true))
    (A.one_bit S U g q hq false (hc false))
  rw [Fintype.sum_bool]
  apply hb.trans
  rw [add_add_add_comm,← mul_add,add_add_add_comm (size _),← Avg.add,← Avg.add,moment]
  have id1 (i : A.Mark) :
      A.sample U g q true i ^ 2 + A.sample U g q false i ^ 2 =
        Launch.proj q (A.retained U (some g) i)^2 := by
    unfold sample
    cases A.tag g (some i) <;> simp
  have id2 (i : A.Mark) :
      A.removed U g true i + A.removed U g false i =
        (if A.jump (some g) i ≤ U.rho*√(U.n:ℝ) then 0 else A.jump (some g) i) := by
    unfold removed
    cases A.tag g (some i) <;> simp
  simp only [id1,id2,costQ,mismatch,Fintype.sum_bool]
  exact le_rfl

lemma degenerate (v : Option G) (q : Pt) :
    0 ≤ quad (A.Q U.level v) q := by
  rw [moment]
  exact Avg.nnE _ fun _ => sq_nonneg _

lemma zero_Q (H : Level (G := G)) : A.Q H none = 0 := by
  apply sum_eq_zero
  intro i _
  ext; simp [outer,delta]

lemma cost_pos (g : G) : 0 ≤ A.costQ S U g := by
  apply add_nonneg (sum_nonneg fun _ _ => sqrt_nonneg _)
  unfold lost
  exact sum_nonneg fun i _ => mul_nonneg (A.kernel_pos _ _) (by split; exact le_rfl; exact A.jump_nn _ _)

lemma avg_q (n : ℕ) (rho : ℝ) (v : Option G) :
    fnorm (A.pastQ n rho v) ≤ A.fee (fun x => x^2) v := by
  unfold pastQ
  apply (total_norm _ _).trans
  change _ ≤ ∑ i, A.kernel v i * A.jump v i ^ 2
  refine sum_le_sum fun i _ => ?_
  rw [scale_norm,abs_of_nonneg (A.kernel_pos _ _),outer_size]
  refine mul_le_mul_of_nonneg_left ?_ (A.kernel_pos _ _)
  split
  · rw [← size_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (A.base_le _ _) 2
  · simp [sqr,sq_nonneg]
