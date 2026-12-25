import InterpolationRankData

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

variable [Fintype V]

variable {θ h E₀ E₁ η u : ℝ}
variable (H : A.LaunchData S U θ h E₀ E₁ η u)
include H

lemma height_transfer :
    A.launch.E (signalY S) ≤ (A.clockLaw U.hn).E (fun z => ext0 (signalY S) (A.now z)) +
      2*U.c*((U.n:ℝ)/A.totalLoad) := by
  rw [A.clock_tick U.hn (ext0 (signalY S))]
  exact A.tick_lower (A.subinvariant H.liveFlow) (A.exit_one H.liveFlow H.source)
    U.hn (ext0 (signalY S)) rfl (by linarith [H.base] : 0 < U.c)
      (fun v => by
        cases v
        · change |(0:ℝ)| ≤ U.c
          rw [abs_zero];linarith [H.base]
        · exact H.lim _)

lemma tick_phase :
    (A.clockLaw U.hn).E (fun z => ext0 (A.phaseErr S) (A.now z)) ≤
      A.launch.E (A.phaseErr S) := by
  rw [A.clock_tick U.hn (ext0 (A.phaseErr S))]
  exact A.tick_le (A.subinvariant H.liveFlow) U.hn _ rfl (by
    intro v; cases v
    · exact le_rfl
    · exact abs_nonneg _)

/-- The root event and the slope stay fixed along the scan. Only the
directional second moment pays the prefix failure cost. -/
theorem height_bound {a : ℝ} (ha : 0 < a) :
    A.launch.E (signalY S) ≤
      (θ/2+a)*A.launch.E (A.energyV S) +
      ((θ⁻¹)^2/(16*a))*(U.ell + U.e + U.c*U.p + 2*U.c*U.t) +
      θ⁻¹*A.launch.E (A.phaseErr S) + 2*θ⁻¹*1/(U.n:ℝ) +
      U.c*(A.yesMass U.level + 2*U.c/U.M + (U.n:ℝ)/A.totalLoad) +
      2*U.c*((U.n:ℝ)/A.totalLoad) := by
  obtain ⟨q,hq,dir⟩ := A.choose_axes U
  have hθ := H.theta
  have hd := A.subinvariant H.liveFlow
  have key := (A.clockLaw U.hn).mono (A.ray_estimate S U hθ
    (by linarith [H.small]) ha q hq H.coeff)
  simp only [Avg.add,Avg.mul] at key
  have hy := A.live_energy S U hd (A.energy_nn S)
  unfold liveTick at hy
  rw [← A.clock_tick U.hn] at hy
  have hq' := A.transverse_mean S U hd q hq dir H.base H.epos H.parents H.cap H.branch
  have hp' := A.frozen_phase S U le_rfl H.phase hθ q hq
  refine (A.height_transfer S U H).trans (add_le_add (key.trans ?_) le_rfl)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hy (by positivity))
    (mul_le_mul_of_nonneg_left hq' (by positivity)))
    (mul_le_mul_of_nonneg_left (A.tick_phase S U H) (by positivity))) hp') (A.charged S U H)
