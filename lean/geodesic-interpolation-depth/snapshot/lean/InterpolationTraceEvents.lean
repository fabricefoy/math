import InterpolationTraceConstants
import InterpolationTraceLaunch
import InterpolationTraceStopped

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset

namespace Graph
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

def common (n j : ℕ) (x : A.Team) := ∑ k ∈ range j, A.tickMass ((A.law n).observe k x)

theorem common_markov (n j : ℕ) (h : j ≤ 2*n) (L : ℝ) :
    (A.law n).mass (fun x => L < A.common n j x)*L ≤ A.earlyCount n j := by
  let P := A.law n
  have sm (f : A.Team → ℝ) (k : ℕ) (x : A.Team) :
      P.run k x f * L = P.run k x (fun z => f z*L) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp only [Law.run,Law.next,sum_mul,mul_assoc,ih]
  have z : P.mass (fun x => L < A.common n j x)*L ≤ P.mean (2*P.cap) (A.common n j) := by
    unfold Law.mass Law.mean
    rw [sum_mul]
    apply sum_le_sum
    intro g _
    rw [mul_assoc,sm]
    apply mul_le_mul_of_nonneg_left _ (P.pos g)
    apply P.run_le
    intro x
    split
    · rw [one_mul]; exact le_of_lt (by assumption)
    rw [zero_mul]
    unfold common
    exact sum_nonneg fun i _ => by unfold tickMass; split <;> norm_num
  refine z.trans_eq ?_
  clear z
  induction j with
  | zero => simp only [show A.common n 0 = fun _ => 0 by funext x;simp [common],earlyCount,range_zero,sum_empty,Law.mean,P.run_const,mul_zero,sum_const_zero]
  | succ j ih =>
    have ht := A.contact_tick n j (by omega)
    rw [earlyCount,sum_range_succ,← ht]
    unfold common
    simp only [sum_range_succ]
    rw [P.mean_add]
    simpa only [earlyCount,common,sameGate,tickMass,Law.mass] using congrArg (· + P.mass (fun y => A.sameGate (P.observe j y))) (ih (by omega))

end Graph
namespace Program

variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

variable {R} {fan h b β br r θ E₁ u₀ : ℝ}

namespace Prepared
variable (D : R.Prepared a l s A P u C fan h)
include D


lemma coins_positive :
    0 < probFloor u P (P^2) A ∧ 0 < lengthFloor u P A := by
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  unfold probFloor lengthFloor
  constructor <;> positivity

theorem reject (n j : ℕ) (hj : j ≤ 2*n) (L : ℝ) (hl : 0 < L) :
    (R.graph.law n).mass (fun x => L < R.graph.common n j x) ≤
       8/(probFloor u P (P^2) A*lengthFloor u P A) *
      (√(2*(j:ℝ)*(factor P*P^2/launchFloor fan C))+128*√3*P^2*j/(launchFloor fan C*s))/L :=
  (le_div_iff₀ hl).mpr ((R.graph.common_markov n j hj L).trans (D.contacts n j))

end Prepared

end Program
end Excursion
