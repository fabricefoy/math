import InterpolationTraceApply
import InterpolationTraceWitness
import InterpolationBlockSelection

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
namespace Program

variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

variable {R} {fan h b β br r θ E₁ u₀ : ℝ}

namespace Prepared
variable (D : R.Prepared a l s A P u C fan h)
include D


/-- The same stopped law provides the moment, drift and original-edge balance
used at block selection. -/
theorem choose (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A)
    {J L : ℕ} (hj : 0 < J) (hP : 0 < L) (m : ℕ → ℕ)
    (hm : ∀ i, 0 < m i) {rho d M e ell p : ℝ} (b β br r t : ℝ)
    (hr : 0 < rho)
    (hJ : 2 ≤ J) (next : ∀ i, m (i+1) = J*m i+J*m i)
    (budget : 2*(1+(allowance fan P C u A)+(1+2/rho^2+2/rho)*(allowance fan P C u A)) ≤ (L:ℝ)*d)
    (hl : 0 < ell) (hM : 4 ≤ M) (he : e ≤ 1) (hp : 0 < e)
    (hf : 16*(M+1) ≤ (J:ℝ)*e)
    (hsq : d ≤ (p*e/(4*Graph.CM M))^2) (hlin : d ≤ p*e/(4*Graph.CM M))
    (hW : ∀ i < L, ((J*m i:ℕ):ℝ)/R.graph.totalLoad ≤ p/2)
    (horizon : ∀ i < L, √((J*m i:ℕ):ℝ)*((allowance fan P C u A)/s) ≤ t/2)
    (hd : d ≤ t/2)
    (accuracy : e ≤ ell*br/8)
    (prefixLoss : p ≤ b*β*(1/64)/8)
    (tailLoss : t ≤ b*β*(1/64)*ell*br/(32*rho))
    (rangeCut : rho ≤ √ell/2 * min (r^3/10^8) (min (r/4) (√br/2))) :
    ∃ i < L, ∃ U : R.graph.Selected b β br r, U.n = J*m i ∧ U.M = M ∧ U.rho = rho ∧
      U.ell = ell ∧ U.e = e ∧ U.p = p ∧ U.c = (allowance fan P C u A) ∧ U.s = s ∧ U.t = t ∧
      U.level.target = R.graph.sigma (J*m i) rho M ∧ R.graph.prefixRisk U.level M e ≤ p ∧
      R.graph.score hj (m i) rho + R.graph.largeCost J (m i) rho + R.graph.adverse J (m i) rho ≤ d := by
  have terms := D.terms hc hu ha
  obtain ⟨jump,drift,_⟩ := D.chart.moments (k:=launchFloor fan C) D.budget D.short
    D.S.launch_flow.1 D.floor_pos D.mass
  have cent : 64*P^2/launchFloor fan C ≤ allowance fan P C u A :=
    (div_le_div_of_nonneg_right (by linarith only [sq_nonneg P]) D.floor_pos.le).trans terms.drift
  exact R.graph.select_blocks hj hP m hm b β br r _ s t hr (jump.trans terms.moment)
    hJ next budget hl hM he hp hf D.S.launch_flow.1 D.S.launch_flow.2 hsq hlin hW
    (drift.trans (div_le_div_of_nonneg_right cent D.budget.scale.le))
    horizon hd accuracy prefixLoss tailLoss rangeCut

end Prepared

end Program
end Excursion
