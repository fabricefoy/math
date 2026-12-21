import ManifoldPathMetric
import Mathlib.Topology.Order.ProjIcc

open Set Filter Metric
open scoped Topology

namespace KKM.RegularMetricCompletion

/-- Bound endpoint distance by integrating an upper bound for the local
right metric speed. This requires no differentiable structure on the target. -/
theorem dist_le_integral_of_right_speed {Y : Type*} [MetricSpace Y]
    (γ : ℝ → Y) (speed : ℝ → ℝ) (hγ : ContinuousOn γ (Icc 0 1))
    (hspeed : ContinuousOn speed (Icc 0 1))
    (hbound : ∀ t ∈ Ico (0 : ℝ) 1, ∀ r > speed t,
      ∀ᶠ u in 𝓝[>] t, dist (γ t) (γ u) / (u-t) < r) :
    dist (γ 0) (γ 1) ≤ ∫ u in (0 : ℝ)..1, speed u := by
  let v := IccExtend (show (0 : ℝ) ≤ 1 by norm_num) (fun t : Icc (0 : ℝ) 1 => speed t)
  have hv : Continuous v := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hspeed)
  have hve (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : v t = speed t :=
    IccExtend_of_mem zero_le_one _ ht
  let B t := ∫ u in (0 : ℝ)..t, v u
  let f t := dist (γ 0) (γ t)
  have hB (t : ℝ) : HasDerivAt B (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have hf : ContinuousOn f (Icc 0 1) := (continuous_const.dist continuous_id).comp_continuousOn hγ
  have hf0 : f 0 ≤ B 0 := by simp [f,B]
  have hle := image_le_of_liminf_slope_right_le_deriv_boundary hf hf0
    (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt (s := Ici t)) ?_
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  · change dist (γ 0) (γ 1) ≤ ∫ u in (0 : ℝ)..1, v u at hle
    refine hle.trans_eq (intervalIntegral.integral_congr ?_)
    intro t ht
    exact hve t (by simpa only [uIcc_of_le zero_le_one] using ht)
  · intro t ht r hr
    rw [hve t ⟨ht.1,ht.2.le⟩] at hr
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, hbound t ht r hr] with u hu hs
    have hh : f u - f t ≤ dist (γ t) (γ u) := by
      dsimp [f]
      linarith [dist_triangle (γ 0) (γ t) (γ u)]
    rw [slope_def_field]
    exact (div_le_div_of_nonneg_right hh (sub_nonneg.mpr ((show t < u from hu).le))).trans_lt hs

#print axioms dist_le_integral_of_right_speed

end KKM.RegularMetricCompletion
