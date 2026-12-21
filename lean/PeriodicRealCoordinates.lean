import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Instances.AddCircle

open Filter
open scoped Topology
noncomputable section
namespace KKM.PeriodicCoordinates

def angle (x : ℝ) : ℝ := 2 * Real.pi * x

def cutoff (x : ℝ) : ℝ := Real.smoothTransition (4 * Real.cos (angle x) - 2)

def localCoord (x : ℝ) : ℝ :=
  cutoff x * (Real.arcsin (Real.sin (angle x)) / (2 * Real.pi))

theorem angle_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) angle := by
  exact contDiff_const.mul contDiff_id

theorem cutoff_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) cutoff := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_cos.comp angle_contDiff)).sub contDiff_const)

theorem localCoord_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) localCoord := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hc : 0 < Real.cos (angle x)
  · have hs := Real.sin_sq_add_cos_sq (angle x)
    have hp : 0 < Real.cos (angle x)^2 := sq_pos_of_pos hc
    have h1 : Real.sin (angle x) ≠ 1 := by
      intro h
      rw [h] at hs
      nlinarith
    have hm : Real.sin (angle x) ≠ -1 := by
      intro h
      rw [h] at hs
      nlinarith
    have hsin : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun y => Real.sin (angle y)) x :=
      (Real.contDiff_sin.comp angle_contDiff).contDiffAt
    exact cutoff_contDiff.contDiffAt.mul
      (((Real.contDiffAt_arcsin hm h1).comp x hsin).div_const _)
  · have hc' : Real.cos (angle x) < 1/2 := by linarith
    have hnear : ∀ᶠ y in 𝓝 x, Real.cos (angle y) < 1/2 :=
      ((Real.contDiff_cos.comp angle_contDiff).continuous.continuousAt).eventually_lt
        continuousAt_const hc'
    have he : localCoord =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hnear] with y hy
      have hz : 4 * Real.cos (angle y) - 2 ≤ 0 := by linarith
      simp [localCoord, cutoff, Real.smoothTransition.zero_of_nonpos hz]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem angle_add_one (x : ℝ) : angle (x+1) = angle x + 2 * Real.pi := by
  unfold angle
  ring

theorem cutoff_periodic : Function.Periodic cutoff 1 := by
  intro x
  simp only [cutoff, angle_add_one, Real.cos_add_two_pi]

theorem localCoord_periodic : Function.Periodic localCoord 1 := by
  intro x
  simp only [localCoord, cutoff_periodic x, angle_add_one, Real.sin_add_two_pi]

def circleCutoff : UnitAddCircle → ℝ := cutoff_periodic.lift

def circleCoordinate : UnitAddCircle → ℝ := localCoord_periodic.lift

@[simp] theorem circleCutoff_coe (x : ℝ) : circleCutoff (x : UnitAddCircle) = cutoff x :=
  cutoff_periodic.lift_coe x

@[simp] theorem circleCoordinate_coe (x : ℝ) :
    circleCoordinate (x : UnitAddCircle) = localCoord x :=
  localCoord_periodic.lift_coe x

theorem localCoord_eventually_id : localCoord =ᶠ[𝓝 (0 : ℝ)] id := by
  have hc : ∀ᶠ x in 𝓝 (0 : ℝ), 3/4 < Real.cos (angle x) := by
    apply continuousAt_const.eventually_lt
      ((Real.contDiff_cos.comp angle_contDiff).continuous.continuousAt)
    norm_num [angle]
  have hl : ∀ᶠ x in 𝓝 (0 : ℝ), -(Real.pi/2) < angle x := by
    apply continuousAt_const.eventually_lt angle_contDiff.continuous.continuousAt
    simp [angle, Real.pi_pos]
  have hu : ∀ᶠ x in 𝓝 (0 : ℝ), angle x < Real.pi/2 := by
    apply angle_contDiff.continuous.continuousAt.eventually_lt continuousAt_const
    simp [angle, Real.pi_pos]
  filter_upwards [hc, hl, hu] with x hx hxl hxu
  have hcut : cutoff x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp only [localCoord, hcut, one_mul, Real.arcsin_sin hxl.le hxu.le, id_eq]
  unfold angle
  field_simp

end KKM.PeriodicCoordinates
