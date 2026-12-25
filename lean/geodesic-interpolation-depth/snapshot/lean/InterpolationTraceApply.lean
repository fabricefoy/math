import InterpolationTraceConstants
import InterpolationTraceLaunch
import InterpolationTraceEvents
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


theorem trace_mass :
    launchFloor fan C ≤ R.graph.totalLoad/s^2 ∧
    R.graph.launch.E (R.graph.mismatch (R.witnessSignal R.Kgood)) ≤
       (128*P^2/launchFloor fan C)/s ∧
    R.graph.jumpLaw.E (fun x => x^2) ≤ factor P*P^2/launchFloor fan C := by
  have hh := D.chart.moments (k := launchFloor fan C) D.budget D.short D.S.launch_flow.1 D.floor_pos D.mass
  exact ⟨(le_div_iff₀ (sq_pos_of_pos D.budget.scale)).mpr D.mass,hh.2.2,hh.1⟩

theorem losses (U : R.graph.Selected b β br r)
    {B₁ L : ℝ} (hb : 0 < B₁) (hl : 0 < L) (j : ℕ) (hj : j ≤ 2*U.n)
    (F : Law.Losses G R.graph.Mark)
    (early : ∀ x, F.early x → L < R.graph.common U.n j x)
    (box : ∀ x, F.box x →
      R.graph.escaped (fun g v => R.square v g.val) (B₁^2/4) x ∨
      R.graph.escaped (fun g v => R.square v g.val) (B₁^2/4) x.swap)
    (cost : 8/(probFloor u P (P^2) A*lengthFloor u P A) *
      (√(2*(j:ℝ)*(factor P*P^2/launchFloor fan C))+128*√3*P^2*j/(launchFloor fan C*s))/L ≤ b*β/16)
    (width : 8*U.n*(factor P*P^2/launchFloor fan C)/B₁^2 ≤ b*β/16) :
    (R.graph.law U.n).mass F.early ≤ b*β/16 ∧ (R.graph.law U.n).mass F.box ≤ b*β/16 := by
  exact ⟨((R.graph.law U.n).mass_le early).trans ((D.reject U.n j hj L hl).trans cost),
    ((R.graph.law U.n).mass_le box).trans ((D.escape U.n hb).trans width)⟩

theorem from_program (U : R.graph.Selected b β br r) (same : s = U.s)
    (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A)
    (size : U.c = allowance fan P C u A)
    (feeOne : 4 ≤ E₁)
    (theta : 0 < θ)
    (small : θ ≤ 1/4)
    (angle : θ*(1+4*P^2) ≤ h/16)
    (discard : θ⁻¹*(1+E₁)*(5*u) ≤ h/32)
    (minorPos : 0 < u₀)
    (transverse : 4096*(θ⁻¹)^2*(1+4*P^2)*u₀ ≤ h^2)
    (rank : 64*U.c^2*b ≤ h)
    (ceiling : 4 ≤ U.M)
    (ceilingFee : 128*U.c^3 ≤ h*U.M)
    (floor : 8*U.c*U.ell ≤ u₀)
    (epos : 0 < U.e)
    (accuracy : U.e ≤ u₀/(8*U.c))
    (exception : U.p ≤ u₀/(8*U.c^2))
    (cutoff : U.t ≤ u₀/(16*U.c^2))
    (horizon : 64*θ⁻¹*U.c ≤ (U.n:ℝ)*h)
    (deficit : U.c^2*((U.n:ℝ)/R.graph.totalLoad) ≤ h/128)
    (spatial : 32*θ⁻¹*U.c ≤ h*U.s) :
    R.graph.LaunchData (R.witnessSignal R.Kgood) U θ h (4*P^2) E₁ (5*u) u₀ := by
  have T := D.terms hc hu ha
  rw [← size] at T
  exact D.data U same T feeOne theta small angle discard minorPos transverse rank ceiling
    ceilingFee floor epos accuracy exception cutoff horizon deficit spatial

end Prepared

end Program
end Excursion
