import InterpolationGainLaunch

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

variable {R} {a A P E C b β br r θ h E₀ E₁ η u fan D₁ : ℝ} {l : ↥live → ℝ}

/-- Skipping one original gate charges both labelled moves. This local
bound is separate from the excursion accounting in LaunchData.cosine. -/
lemma skipped_move (g : live) (speed : |R.dx g| ≤ 2*l g) :
    (1-R.frac g)*|R.frac g*R.dx g| + R.frac g*|(1-R.frac g)*R.dx g| ≤
      4*R.variance g*l g := by
  rw [abs_mul,abs_mul,abs_of_nonneg (R.lo g),abs_of_nonneg (sub_nonneg.mpr (R.hi g))]
  have hh := mul_le_mul_of_nonneg_left speed (R.variance_nn g)
  unfold variance at *
  linarith

namespace Source
variable (D : R.Source a l) (U : R.graph.Selected b β br r)
variable (B : R.Band l U.s A P E (η/5) C)
include D

lemma launch_flow : (∀ v, R.graph.incoming v ≤ R.graph.load v) ∧
    ∑ v, (R.graph.load v-R.graph.incoming v) ≤ 1 := by
  have H (v : Fin N) : R.graph.load v-R.graph.incoming v = if v = D.out then 1 else 0 := by
    change R.visits v - _ = _
    rw [D.balance,add_sub_cancel_right]
  constructor
  · intro v; have hv := H v; split at hv <;> linarith
  · simp [H]

include B

/-- This constructor takes the horizontal estimate separately. The signed
inequality and the actual phase and coefficient bounds are derived here. -/
theorem launch_data
    (hd : 1 ≤ D₁) (hE : E = D₁^2)
    (hr : R.unit*U.s ≤ 1)
    (hF : ∀ v, |R.corrected a v| ≤ (100*E+1)*U.s^2)
    (hl : ∀ g : ↥live, R.unit*l g ≤ 1)
    (hc : ∀ g : ↥live, g.val ∈ G → l g ≤ C)
    (output : fan*U.s^2/2 ≤ R.height D.out / (a*R.unit^3))
    (hs : 1 ≤ U.s) (hsmall : 8 ≤ fan*U.s^2)
    (radius : 16*D₁*(32*D₁+2)*(100*E+1)*(R.unit*U.s) ≤ fan/16)
    (scale : 1600*(1+C)*E ≤ fan*U.s)
    (fee : 64*η ≤ h) (target : h ≤ fan/8)
    (jump2 : R.graph.jumpLaw.E (fun x => x^2) ≤ U.c)
    (branch : R.graph.launch.E (R.graph.mismatch (R.witnessSignal R.Kgood)) ≤ U.c/U.s)
    (parents : ∀ g i, size ((R.witnessSignal R.Kgood).xi g i) ≤ U.c)
    (cap : ∀ g, R.graph.energyV (R.witnessSignal R.Kgood) g ≤ U.c)
    (lim : ∀ g, |Graph.signalY (R.witnessSignal R.Kgood) g| ≤ U.c)
    (second : (R.graph.totalLoad/U.s^2)*R.graph.launch.E (R.graph.energyV (R.witnessSignal R.Kgood)) ≤ E₀)
    (cosine : (R.graph.totalLoad/U.s^2)*R.graph.launch.E (R.graph.phaseErr (R.witnessSignal R.Kgood)) ≤
      4*η+64*E/U.s+2/U.s^2)
    (feeOne : 4 ≤ E₁) (feeC : 64*E+2 ≤ U.c)
    (hpos : 0 < h)
    (theta : 0 < θ)
    (small : θ ≤ 1/4)
    (base : 1 ≤ U.c)
    (wgt : R.graph.totalLoad ≤ U.c*U.s^2)
    (energy : 0 ≤ E₀)
    (Epos : 0 ≤ E₁)
    (angle : θ*(1+E₀) ≤ h/16)
    (discard : θ⁻¹*(1+E₁)*η ≤ h/32)
    (eta : 0 ≤ η)
    (minorPos : 0 < u)
    (transverse : 4096*(θ⁻¹)^2*(1+E₀)*u ≤ h^2)
    (rank : 64*U.c^2*b ≤ h)
    (ceiling : 4 ≤ U.M)
    (ceilingFee : 128*U.c^3 ≤ h*U.M)
    (floor : 8*U.c*U.ell ≤ u)
    (epos : 0 < U.e)
    (accuracy : U.e ≤ u/(8*U.c))
    (exception : U.p ≤ u/(8*U.c^2))
    (cutoff : U.t ≤ u/(16*U.c^2))
    (horizon : 64*θ⁻¹*U.c ≤ (U.n:ℝ)*h)
    (deficit : U.c^2*((U.n:ℝ)/R.graph.totalLoad) ≤ h/128)
    (spatial : 32*θ⁻¹*U.c ≤ h*U.s) :
    R.graph.LaunchData (R.witnessSignal R.Kgood) U θ h E₀ E₁ η u := by
  have flow := D.launch_flow
  have gain := D.launch_gain B hd hE hr hF hl hc output hs hsmall radius scale
    (show 64*(5*(η/5)) ≤ h by linarith) target
  have skipped := mul_le_mul_of_nonneg_right feeOne eta
  have hsp := B.scale
  have drift : 64*E/U.s + 2/U.s^2 ≤ U.c/U.s := by
    have ht : 2/U.s^2 ≤ 2/U.s := by
      exact div_le_div_of_nonneg_left (by norm_num) hsp (by nlinarith)
    apply (add_le_add le_rfl ht).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right feeC hsp.le
  have horizontal := cosine.trans (show 4*η+64*E/U.s+2/U.s^2 ≤ E₁*η + U.c/U.s
    by linarith only [skipped,drift])
  exact ⟨flow.1, flow.2, jump2, branch, parents, cap, lim,
    R.cosine_cap R.Kgood, R.phase_coeff, gain, second, horizontal, hpos, theta, small, base, B.scale, wgt, energy,
    Epos, angle, discard, eta, minorPos, transverse, rank, ceiling, ceilingFee, floor, epos,
    accuracy, exception, cutoff, horizon, deficit, spatial⟩

end Source
end Program
end Excursion
