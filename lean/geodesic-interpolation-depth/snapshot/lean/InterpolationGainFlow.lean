import InterpolationRankFork

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

/-- Corrected height is measured in units of aT³. The input coordinates are
physical and graph.base divides the two base coordinates by T. -/
def corrected (a : ℝ) (i : Fin N) :=
  R.height i / (a*R.unit^3) + Real.cos (2*(R.coord i false / R.unit))/4

def defect (f : Fin N → ℝ) (g : live) :=
  f g.val - ((1-R.frac g)*f (R.parent g false) + R.frac g*f (R.parent g true))

def variance (g : live) := (1-R.frac g)*R.frac g

lemma variance_nn (g : live) : 0 ≤ R.variance g :=
  mul_nonneg (sub_nonneg.mpr (R.hi g)) (R.lo g)

lemma variance_cap (g : live) : R.variance g ≤ 1/4 := by
  unfold variance
  nlinarith [sq_nonneg (R.frac g - 1/2)]

/-- Each edge is charged once, with its original branch label. -/
theorem edge_balance (out : Fin N)
    (balance : ∀ v, R.visits v = (if v = out then 1 else 0) + R.graph.incoming v)
    (f : Fin N → ℝ) :
    (∑ g : live, R.visits g.val * R.defect f g) =
      f out - ∑ v ∈ liveᶜ, R.visits v * f v := by
  have hin : (∑ v, R.graph.incoming v * f v) =
      ∑ e : Label live, R.edgeLoad e * f (R.child e) := by
    simp only [Graph.incoming, sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp [graph]
  have htot : (∑ v, R.visits v * f v) =
      f out + ∑ e : Label live, R.edgeLoad e * f (R.child e) := by
    conv_lhs => arg 2; ext v; rw [balance v, add_mul]
    rw [sum_add_distrib,hin]
    simp
  rw [← sum_add_sum_compl live, sum_subtype live (fun _ => Iff.rfl),
    Fintype.sum_prod_type] at htot
  simp only [defect, mul_sub, sum_sub_distrib]
  suffices (∑ g : live, R.visits g.val *
        ((1-R.frac g)*f (R.parent g false)+R.frac g*f (R.parent g true))) =
      ∑ g : live, ∑ i : Bool, R.edgeLoad (g,i) * f (R.child (g,i)) by linarith
  apply sum_congr rfl
  intro g _
  simp only [Fintype.sum_bool, edgeLoad, child, if_true, Bool.false_eq_true, if_false]
  ring

lemma variance_step (f : Fin N → ℝ) (g : live) :
    R.variance g * (f (R.parent g true)-f (R.parent g false))^2 =
      -R.defect (fun v => (f v)^2) g + 2*f g.val*R.defect f g - (R.defect f g)^2 := by
  unfold variance defect
  ring

end Program
end Excursion
