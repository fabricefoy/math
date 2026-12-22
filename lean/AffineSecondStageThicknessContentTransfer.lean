import AffineSecondStageThicknessContent
import SprayContent3

/-! Transfer a projected physical box to Hausdorff content on the stage. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace KKM.AffineSecondStageThickness

open QuarticFinslerThickness

/-- A locally Lipschitz projection suffices: it need only be Lipschitz on
the stage under consideration. -/
theorem content_lower_of_thinBox_on {E : Type*} [MetricSpace E]
    {π : E → Ambient} {L : ℝ≥0} {S : Set E} (hπ : LipschitzOnWith L π S) (hL : 0 < L)
    {p : Ambient} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hbox : thinBox p ρ r ⊆ π '' S) :
    ENNReal.ofReal (8 * ρ^3 * r^5) / (8 * (L : ℝ≥0∞)^3) ≤ SprayContent3.content S := by
  have hv : volume (π '' S) / 8 ≤ SprayContent3.content (π '' S) := by
    have h := volume_projection_div_le_content (π := id) (L := 1) LipschitzWith.id
      (by norm_num) (π '' S)
    simpa [content3, SprayContent3.content] using h
  have hn : (8 * (L : ℝ≥0∞)^3) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hL.ne'))
  have ht : (8 * (L : ℝ≥0∞)^3) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  apply (ENNReal.div_le_iff hn ht).2
  calc
    ENNReal.ofReal (8 * ρ^3 * r^5) = volume (thinBox p ρ r) :=
      (thinBox_volume p hρ hr).symm
    _ ≤ volume (π '' S) := measure_mono hbox
    _ ≤ 8 * SprayContent3.content (π '' S) := by
      simpa only [mul_comm] using (ENNReal.div_le_iff (by norm_num : (8 : ℝ≥0∞) ≠ 0)
        (by norm_num : (8 : ℝ≥0∞) ≠ ∞)).1 hv
    _ ≤ 8 * ((L : ℝ≥0∞)^3 * SprayContent3.content S) :=
      mul_le_mul' le_rfl (SprayContent3.content_image_le hL hπ)
    _ = SprayContent3.content S * (8 * (L : ℝ≥0∞)^3) := by ac_rfl

/-- The same box gives a lower bound for the Hausdorff measure. -/
theorem hausdorff_lower_of_thinBox_on {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {π : E → Ambient} {L : ℝ≥0} {S : Set E}
    (hπ : LipschitzOnWith L π S) (hL : 0 < L) {p : Ambient} {ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hbox : thinBox p ρ r ⊆ π '' S) :
    ENNReal.ofReal (8 * ρ^3 * r^5) / (8 * (L : ℝ≥0∞)^3) ≤ μH[3] S :=
  (content_lower_of_thinBox_on hπ hL hρ hr hbox).trans
    (SprayContent3.content_le_hausdorffMeasure S)

end KKM.AffineSecondStageThickness
