import InterpolationBlockBands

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

/-- The unnormalised tail cost V'_j and the large-jump count U_j. -/
def adverse (J m : ℕ) (rho : ℝ) :=
  A.jumpLaw.E (excess rho √((J*m:ℕ):ℝ))

lemma adverse_eq {J m : ℕ} (hj : 0 < J) (hm : 0 < m) {rho ell : ℝ}
    (hr : 0 < rho) (hl : 0 < ell) (M : ℝ) :
    A.adverse J m rho = √((J*m:ℕ):ℝ) *
      A.initial (A.lost (A.atScale (J*m) (Nat.mul_pos hj hm) rho M ell hr.le hl)) := by
  unfold adverse
  rw [A.initial_sum]
  unfold initial lost
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = √((J*m:ℕ):ℝ)*(A.kernel (some g) i *
    if A.jump (some g) i ≤ rho * √((J*m:ℕ):ℝ) then 0 else A.jump (some g) i)
  unfold excess
  split <;> ring

def largeCost (J m : ℕ) (rho : ℝ) :=
  A.jumpLaw.E (miss rho √((J*m:ℕ):ℝ))

lemma charges_nn (rho a b : ℝ) (ha : 0 ≤ a) :
    0 ≤ A.jumpLaw.E (band rho a b) ∧ 0 ≤ A.jumpLaw.E (miss rho a) ∧
    0 ≤ A.jumpLaw.E (excess rho a) := by
  refine ⟨A.jumpLaw.nnE (by intro x; unfold band; split <;> positivity),
    A.jumpLaw.nnE (by intro x; unfold miss; split <;> positivity), ?_⟩
  apply A.launch.nnE
  intro g
  apply (A.nextLaw (some g)).nnE
  intro i
  have := A.jump_nn (some g) i
  change 0 ≤ excess rho a (A.jump (some g) i)
  unfold excess
  split <;> positivity
