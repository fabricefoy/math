import InterpolationTraceParents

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

/-- Geometric estimates in the units of the actual program. -/
structure Prepared (R : Program N live G) (a : ℝ) (l : ↥live → ℝ) (s A P u C fan h : ℝ) where
  S : R.Source a l
  chords : Witness.Segments R a l
  chart : R.Bounds l s P
  cuts : R.Tests l s A P (P^2) u C
  budget : R.Band l s A P (P^2) u C
  short : R.unit*s ≤ 1
  height : ∀ v, |R.corrected a v| ≤ (100*P^2+1)*s^2
  edge : ∀ j : live, R.unit*l j ≤ 1
  high : fan*s^2/2 ≤ R.height S.out / (a*R.unit^3)
  small : 8 ≤ fan*s^2
  radius : 16*P*(32*P+2)*(100*P^2+1)*(R.unit*s) ≤ fan/16
  scale : 1600*(1+C)*P^2 ≤ fan*s
  fee : 64*(5*u) ≤ h
  upper : h ≤ fan/8
  pos : 0 < h

abbrev launchFloor (fan C : ℝ) := loadFloor (min 1 (fan/16)) C

structure Terms (A P u C fan M : ℝ) : Prop where
  base : 1 ≤ M
  drift : 128*P^2/launchFloor fan C ≤ M
  moment : factor P*P^2/launchFloor fan C ≤ M
  fee : 64*P^2+2 ≤ M
  length : 8*C ≤ M
  cap : C^2 ≤ M
  count : A*(1+P/u) ≤ M


end Program
end Excursion
