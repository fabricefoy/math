import InterpolationTraceFields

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

lemma floor_pos : 0 < launchFloor fan C := by
  have hc := D.budget.cap
  have ht := D.upper
  have hh := D.pos
  have hF : 0 < fan := by linarith
  unfold launchFloor loadFloor
  positivity

lemma mass : launchFloor fan C*s^2 ≤ R.graph.totalLoad := by
  have hp := D.chart.radius
  have hg := D.S.launch_gain D.budget hp rfl D.short D.height D.edge D.cuts.upper D.high
    D.chart.scale D.small D.radius D.scale (h := max h (2*min 1 (fan/16)))
    (D.fee.trans (le_max_left _ _)) (max_le D.upper (by linarith [min_le_right 1 (fan/16)]))
  exact Bounds.mass_floor D.budget D.chords ((le_max_right _ _).trans hg) D.cuts.upper

theorem data (U : R.graph.Selected b β br r) (same : s = U.s)
    (T : Terms A P u C fan U.c)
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
  subst s
  have pos := D.budget.fee
  have hu := D.budget.scale
  have B : R.Band l U.s A P (P^2) (5*u/5) C := by rw [show 5*u/5 = u by ring]; exact D.budget
  have z := D.chart.moments (k := launchFloor fan C) D.budget D.short D.S.launch_flow.1 D.floor_pos D.mass
  have j := z.1.trans T.moment
  have m := z.2.2.trans (div_le_div_of_nonneg_right T.drift D.budget.scale.le)
  have upper := D.cuts.upper
  have sqe := relaunch D.budget _ (signal_energy D.chords) (by norm_num)
  have wc := (R.load_ceiling D.budget D.cuts.load).trans (mul_le_mul_of_nonneg_right T.count (sq_nonneg _))
  refine D.S.launch_data U B D.chart.radius rfl D.short D.height D.edge upper D.high D.chart.scale
      D.small D.radius D.scale D.fee D.upper j m ?_ ?_ ?_ sqe ?_ feeOne T.fee D.pos theta small
      T.base wc (by positivity) (by linarith) angle discard (by positivity) minorPos transverse rank
      ceiling ceilingFee floor epos accuracy exception cutoff horizon deficit spatial
  · exact fun g b => (parent_size D.chords D.budget D.cuts g b).trans T.length
  · exact fun g => (peak D.chart D.chords D.budget D.cuts g).1.trans T.cap
  · exact fun g => (peak D.chart D.chords D.budget D.cuts g).2.trans T.cap
  exact D.S.launch_cosine D.budget D.chords.speed D.chords.center D.short
end Prepared

end Program
end Excursion
