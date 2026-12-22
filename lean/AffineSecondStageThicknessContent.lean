import QuarticFinslerThickness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The content estimate from a projected box of widths of orders r, r, r³. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace KKM.AffineSecondStageThickness

open QuarticFinslerThickness

/-- Unnormalized three-dimensional Hausdorff content. -/
def content3 {E : Type*} [PseudoEMetricSpace E] (S : Set E) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set E) (_ : S ⊆ ⋃ j, U j), ∑' j, (EMetric.diam (U j)) ^ 3

private theorem volume_le_cube (S : Set Ambient) :
    volume S ≤ 8 * (EMetric.diam S)^3 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  by_cases hd : EMetric.diam S = ⊤
  · simp [hd]
  let d := (EMetric.diam S).toReal
  have hsub : S ⊆ closedBall p d := by
    intro q hq
    exact mem_closedBall.mpr (Metric.dist_le_diam_of_mem' hd hq hp)
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_pi_closedBall _ ENNReal.toReal_nonneg, Fin.prod_univ_three]
  simp only [Real.volume_closedBall]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : ENNReal.ofReal d = EMetric.diam S := ENNReal.ofReal_toReal hd
  simp only [he, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_toReal hd]
  ring

/-- A Lipschitz projection bounds the volume of its image by the content. -/
theorem volume_projection_div_le_content {E : Type*} [PseudoEMetricSpace E]
    {π : E → Ambient} {L : ℝ≥0} (hπ : LipschitzWith L π) (hL : 0 < L) (S : Set E) :
    volume (π '' S) / (8 * (L : ℝ≥0∞)^3) ≤ content3 S := by
  unfold content3
  refine le_iInf fun U => le_iInf fun hU => ?_
  apply (ENNReal.div_le_iff
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast ne_of_gt hL)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top))).2
  have hsub : π '' S ⊆ ⋃ j, π '' U j := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hU hx)
    exact mem_iUnion.mpr ⟨j, x, hj, rfl⟩
  calc
    volume (π '' S) ≤ ∑' j, volume (π '' U j) :=
      (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' j, 8 * ((L : ℝ≥0∞) * EMetric.diam (U j))^3 :=
      ENNReal.tsum_le_tsum (fun j => (volume_le_cube _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (hπ.ediam_image_le _) _) (by positivity)))
    _ = (∑' j, EMetric.diam (U j)^3) * (8 * (L : ℝ≥0∞)^3) := by
      simp only [mul_pow, ← mul_assoc, ENNReal.tsum_mul_left]
      ac_rfl

/-- A box whose first two widths are proportional to r and third to r³. -/
def thinBox (p : Ambient) (ρ r : ℝ) : Set Ambient :=
  pi univ (fun i => Icc (p i - (![ρ*r, ρ*r, ρ*r^3] : Ambient) i)
    (p i + (![ρ*r, ρ*r, ρ*r^3] : Ambient) i))

theorem thinBox_volume (p : Ambient) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    volume (thinBox p ρ r) = ENNReal.ofReal (8 * ρ^3 * r^5) := by
  rw [thinBox, volume_pi_pi, Fin.prod_univ_three]
  simp only [Real.volume_Icc]
  have h₁ : 0 ≤ ρ*r := mul_nonneg hρ hr
  have h₂ : 0 ≤ ρ*r^3 := mul_nonneg hρ (pow_nonneg hr _)
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ ρ*r + ρ*r),
    ← ENNReal.ofReal_mul (by nlinarith [mul_nonneg h₁ h₁] :
      0 ≤ (ρ*r + ρ*r) * (ρ*r + ρ*r))]
  congr 1
  ring

/-- The projected box yields the required fifth power in content. -/
theorem content3_lower_of_thinBox {E : Type*} [PseudoEMetricSpace E]
    {π : E → Ambient} {L : ℝ≥0} (hπ : LipschitzWith L π) (hL : 0 < L)
    {S : Set E} {p : Ambient} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hbox : thinBox p ρ r ⊆ π '' S) :
    ENNReal.ofReal (8 * ρ^3 * r^5) / (8 * (L : ℝ≥0∞)^3) ≤ content3 S := by
  rw [← thinBox_volume p hρ hr]
  exact (ENNReal.div_le_div_right (measure_mono hbox) _).trans
    (volume_projection_div_le_content hπ hL S)

end KKM.AffineSecondStageThickness
