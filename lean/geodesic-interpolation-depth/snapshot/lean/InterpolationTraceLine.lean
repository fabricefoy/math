import InterpolationTraceVertical
import InterpolationTraceLocal
import OscillatorySharpStability

open scoped Classical
open Real Filter
open scoped Topology
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open Set MeasureTheory
open scoped Interval
local notation "I₀" => Set.Icc (0:ℝ) 1

open KKM KKM.OscillatoryMetric KKM.OscillatoryCollarSplit KKM.OscillatorySplitMinimization
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.GaussLemma KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.OscillatoryChordHeight KKM.ClippedChordHeight
open private eq_at_zero_of_deriv_zero from GaussLemma
open private conn from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit

open private coord_norm_sq from OscillatorySplitMinimization
open KKM.OscillatorySharpStability Metric KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open private small_ball_coordinates coordinate_dist_upper_local from OscillatorySharpStability
open private straight speed_upper_global ycoord le_curveLength met from OscillatoryHadamard
open private metric_continuous from OscillatorySplitMinimization
open private length_nonneg from AmbientChartDistance
open scoped unitInterval
local notation "J" => Set.Icc (0:ℝ) 1
lemma quick_line {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (p q : Domain) (hp : 1/2 ≤ ycoord p) (hq : 1/2 ≤ ycoord q) :
    lengthDist a δ p q ≤ 8*dist (p : XE) q := by
  have hp₀ : 0 < ycoord p := p.2
  let P := straight a δ p q
  have hpy (t : ℝ) (ht : t ∈ J) : 1/2 ≤ ycoord (P.pos t) := by
    change 1/2 ≤ ycoord ((p : XE)+t • ((q : XE)-(p : XE)))
    simp only [ycoord,map_add,map_smul,map_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    unfold ycoord at hp hq
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hq),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp)]
  let F (t : ℝ) := √(met a δ (P.pos t) (P.vel t) (P.vel t))
  have hF : ContinuousOn F J := by
    apply ContinuousOn.sqrt
    exact (((metric_continuous a δ).comp (fun t ht => (P.deriv t ht).continuousWithinAt)
      P.mem).clm_apply P.vel_cont).clm_apply P.vel_cont
  have HF (t : ℝ) (ht : t ∈ J) : F t ≤ 8*dist (p : XE) q := by
    have H := speed_upper_global ha hδ (P.mem ht) (P.vel t)
    refine H.trans ?_
    have hvel : ‖P.vel t‖ = dist (p : XE) q := by
      change ‖(q : XE)-(p : XE)‖ = dist (p : XE) q
      rw [dist_comm,dist_eq_norm]
    rw [hvel]
    calc
      _ ≤ 4*dist (p : XE) q/(1/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpy t ht)
      _ = _ := by ring
  apply (le_curveLength P).trans
  change (∫ t in (0:ℝ)..1, F t) ≤ _
  have H := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hF.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const HF
  simpa using H
end Witness
end Excursion
