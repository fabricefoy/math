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

lemma all_center (ha1 : a ≤ 1) (htiny : δ ≤ 1/2) (i : Fin 3) (t) (ht : t ∈ I₀) :
    |q t i-Program.mix t (q 0 i) (q 1 i)| ≤ 32*((1-t)*t)*ell^2 := by
  by_cases h : i=0 ∨ i=1
  · exact (H.accel_interpolation _ h _ ht).1.trans (by
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg ell)])
  have hz : i=2 := by omega
  subst i
  let B := 16*ell^2
  have h₀ : (0:ℝ) ∈ I₀ := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ I₀ := ⟨zero_le_one,le_rfl⟩
  have hi := slope_error (B := B) (by unfold B; positivity) (H.dq 2)
    (movement (H.dv 2) (fun r hr => (H.normal_motion ha1 htiny r hr).2))
  have low := hi 0 h₀ t ht
  have high := hi 1 h₁ t ht
  rw [zero_sub,abs_neg,abs_of_nonneg ht.1] at low
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at high
  obtain ⟨hL,hL'⟩ := abs_le.mp low
  obtain ⟨hR,hR'⟩ := abs_le.mp high
  have L := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht.2)
  have L' := mul_le_mul_of_nonneg_left hL' (sub_nonneg.mpr ht.2)
  have U := mul_le_mul_of_nonneg_left hR ht.1
  have U' := mul_le_mul_of_nonneg_left hR' ht.1
  unfold B at *
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg ell)
  unfold Program.mix
  apply abs_le.mpr
  constructor <;> linarith only [L,L',U,U',hn]
end ArcData

end Witness
end Excursion
