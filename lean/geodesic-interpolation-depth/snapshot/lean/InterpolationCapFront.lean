import InterpolationOwnerProgram
import InterpolationWitnessRate

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

variable (S : R.Source a l)

def paid (k : ℕ) (v : Fin N) :=
  (if v = S.out then (1:ℝ) else 0) +
    ∑ e : Label live, if e.1.val.val < k ∧ R.child e = v then R.edgeLoad e else 0

/-- Before tick k, expanded gates have zero stock. Generators keep their arrivals. -/
def stock (k : ℕ) (v : Fin N) :=
  if v ∈ live ∧ v.val < k then 0 else paid S k v

lemma paid_exact (k : ℕ) (v : Fin N) (hv : v.val ≤ k) : paid S k v = R.visits v := by
  unfold paid
  rw [S.balance v,Graph.incoming, sum_filter]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  have h : R.child e = v → e.1.val.val < k := fun h =>
    lt_of_lt_of_le (show e.1.val.val < v.val by rw [←h]; exact R.later e.1 e.2) hv
  simp only [Program.graph,and_iff_right_of_imp h]

lemma stock_pos (k : ℕ) (v : Fin N) : 0 ≤ stock S k v := by
  unfold stock paid
  split
  · exact le_rfl
  apply add_nonneg (by split <;> norm_num)
  exact sum_nonneg fun e _ => by split; exact R.graph.nonneg e;exact le_rfl

lemma at_gate (j : live) : stock S j.val.val j.val = R.visits j.val := by
  rw [stock,if_neg (by simp),paid_exact S _ _ le_rfl]

def stageSum (k : ℕ) (f : live → ℝ) :=
  ∑ g : live, if g.val.val < k then f g else 0

lemma stock_test (k : ℕ) (f : Fin N → ℝ) :
    (∑ v, stock S k v * f v) = f S.out - stageSum k (fun g => R.visits g.val*R.defect f g) := by
  have h (v : Fin N) :
      stock S k v * f v = paid S k v*f v -
        (if v ∈ live ∧ v.val < k then R.visits v * f v else 0) := by
    unfold stock
    split
    · rename_i hv; rw [paid_exact S _ _ hv.2.le];ring
    ring
  have debit : (∑ v : Fin N, if v ∈ live ∧ v.val < k then R.visits v*f v else 0) =
      ∑ j : live, if j.val.val < k then R.visits j.val*f j.val else 0 := by
    rw [← sum_subtype live (fun _ => Iff.rfl) (fun v => if v.val < k then R.visits v*f v else 0),←sum_filter]
    simp only [sum_filter,mem_univ,true_and,ite_and]
    rw [←sum_filter (p:=fun v => v ∈ live) (s:=univ)]
    simp
  have arr : (∑ v, paid S k v * f v) = f S.out +
      ∑ e : Label live, if e.1.val.val < k then R.edgeLoad e*f (R.child e) else 0 := by
    simp only [paid,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_mul,ite_and]
    rw [sum_comm (s := (univ : Finset (Fin N))) (t:= (univ : Finset (Label live)))]
    simp only [←ite_sum_zero, sum_ite_eq, mem_univ,if_true]
    simp
  simp only [h,sum_sub_distrib]
  rw [debit,arr,Fintype.sum_prod_type]
  unfold stageSum
  rw [add_sub_assoc,←sum_sub_distrib,sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg (f S.out + ·)
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val.val < k
  · simp only [hj,if_true,Fintype.sum_bool,edgeLoad,child,defect,Bool.false_eq_true,if_false]
    ring
  simp only [hj,if_false,sum_const_zero,neg_zero,sub_zero]

end Excursion.Program.Prepared
