import InterpolationTraceConstants
import InterpolationTraceLaunch
import InterpolationTraceMetric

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

variable {R} {fan h b β br r θ E₁ u₀ : ℝ}

namespace Prepared
variable (D : R.Prepared a l s A P u C fan h)
include D


theorem labels
    (go : G → List (Label live) → Prop) (e : (Label live)) :
    (∑ g : G, R.graph.load g.val * ∑ l ∈ R.graph.book g, R.graph.wt l * (@List.count (Label live) instBEqOfDecidableEq e (Graph.cutPath (go g) l):ℝ))
      ≤ R.graph.flow e := R.graph.labelled D.S.launch_flow.1 go e

theorem tests (go : G → List (Label live) → Prop) (go0 : ∀ g, go g []) :
    (∀ g i, |R.graph.cutMean g (go g) (R.Z i) - R.Z i g.val| ≤ R.graph.bill (R.branchFee l) g) ∧
    (∀ g b i, |∑ m, R.graph.kernel (some g) m * R.micro (R.Z i) g b m| ≤
        R.graph.bill (R.branchFee l) g) ∧
    (∀ g, R.graph.cutMean g (go g) (fun v => R.square v g.val) ≤ R.graph.bill (R.squareFee l P) g) ∧
    R.graph.initial (R.graph.costAt (R.squareFee l P)) ≤ factor P*P^2/launchFloor fan C ∧
    R.graph.initial (R.graph.costAt (R.branchFee l)) ≤ 32*P^2/launchFloor fan C/s :=
  ⟨fun g => D.chart.endpoint g (go g) (go0 g),D.chart.signed_micro,
    fun g => D.chart.stopped_energy D.short g (go g),
    D.chart.prices D.budget D.short D.S.launch_flow.1 D.floor_pos D.mass⟩

theorem contacts (n j : ℕ) :
    R.graph.earlyCount n j ≤ 8/(probFloor u P (P^2) A*lengthFloor u P A) *
      (√(2*(j:ℝ)*(factor P*P^2/launchFloor fan C))+128*√3*P^2*j/(launchFloor fan C*s)) := by
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  exact early D.chart D.budget D.short D.S.launch_flow.1 D.floor_pos D.mass D.cuts
    (by unfold probFloor; positivity) (by unfold lengthFloor; positivity) n j

theorem escape (n : ℕ) {B₁ : ℝ} (hb : 0 < B₁) :
    let exit := R.graph.escaped (fun g v => R.square v g.val) (B₁^2/4)
    (R.graph.law n).mass (fun x => exit x ∨ exit x.swap) ≤
      8*n*(factor P*P^2/launchFloor fan C)/B₁^2 :=
  D.chart.box D.budget D.short D.S.launch_flow.1 D.floor_pos D.mass n hb

end Prepared

end Program
end Excursion
