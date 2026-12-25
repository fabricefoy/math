import InterpolationTraceLine
import InterpolationTraceMoment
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

open private W from InterpolationGeoHeight

variable {a δ ell : ℝ} {q v : ℝ → X}
namespace ArcData
variable (H : ArcData a δ ell q v)
include H


lemma planar_step (i : Fin 3) (hi : i=0 ∨ i=1) :
    |q 1 i-q 0 i| ≤ (5/4)*ell := by
  have h := movement (H.dq i) (B := (5/4)*ell) (by
    intro r hr
    obtain ⟨_,_,sp,_⟩ := H.data
    have h := H.plate r hr
    unfold radiusSq at h
    have hu := mul_le_mul_of_nonneg_right (show q r 1 ≤ 5/4 by nlinarith [sq_nonneg (q r 0)]) H.len
    rcases hi with rfl|rfl
    · exact (sp r hr).1.trans hu
    exact (sp r hr).2.trans hu) 1 ⟨zero_le_one,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
  simpa using h
end ArcData
end Witness
end Excursion
