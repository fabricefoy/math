import WeightedAnchor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic

open Filter MeasureTheory
open scoped Topology ContDiff
open KKM.PeriodicDecay KKM.PeriodicCoordinates KKM.RealFourier
noncomputable section
namespace KKM.FourierRegularity
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def bump (i : ι) (z : UnitAddTorus ι) : ℝ := 1 - circleCutoff (z i)

private theorem bump_continuous (i : ι) : Continuous (bump i) :=
  continuous_const.sub (circleCutoff_continuous.comp (continuous_apply i))

private theorem bump_nonneg (i : ι) (z : UnitAddTorus ι) : 0 ≤ bump i z := by
  obtain ⟨x, hx⟩ := projection_surjective z
  rw [← hx]
  simp only [bump, projection, circleCutoff_coe, cutoff, sub_nonneg]
  exact Real.smoothTransition.le_one _

private theorem bump_mean_pos (i : ι) : 0 < ∫ z, bump i z := by
  apply (bump_continuous i).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := projection (fun _ : ι => (1/2 : ℝ))) (HasCompactSupport.of_compactSpace _)
    (bump_nonneg i)
  simp only [bump, projection, circleCutoff_coe]
  have he : angle (1/2) = Real.pi := by unfold angle; ring
  rw [cutoff_eq_zero (x := 1/2) (by rw [he, Real.cos_pi]; norm_num)]
  norm_num

/-- Mean-one anchor vanishing near the origin, encoded at any fixed order. -/
theorem exists_weighted_harmonic_anchor (m : ℕ) (i : ι) :
    ∃ β : Coeff (ι → ℤ), β 0 = 1 ∧
      (∀ z : UnitAddTorus ι, (valueCLM z (unweight m β)).im = 0) ∧
      (fun x : ι → ℝ => valueCLM (projection x) (unweight m β)) =ᶠ[𝓝 0] (fun _ => 0) := by
  let f : C(UnitAddTorus ι, ℂ) :=
    ⟨fun z => ((bump i z / ∫ y, bump i y : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((bump_continuous i).div_const _)⟩
  have hf : ContDiff ℝ ∞ (f ∘ projection) := by
    change ContDiff ℝ ∞ (fun x : ι → ℝ => ((bump i (projection x) / ∫ y, bump i y : ℝ) : ℂ))
    simp only [bump, projection, circleCutoff_coe]
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub (cutoff_contDiff.comp (contDiff_apply ℝ ℝ i))).div_const _)
  obtain ⟨β, hb, hv⟩ := exists_weighted_coefficients m f hf
  have h0 : UnitAddTorus.mFourierCoeff f 0 = 1 := by
    have h := bump_mean_pos i
    simp only [UnitAddTorus.mFourierCoeff, neg_zero, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, one_smul, f, ContinuousMap.coe_mk]
    rw [integral_complex_ofReal, integral_div, div_self h.ne']
    norm_num
  have hb0 : β 0 = 1 := by
    have he := hb 0
    simpa only [unweight_apply, weight_zero, Complex.ofReal_one, inv_one, one_mul, h0] using he
  refine ⟨β, hb0, fun z => ?_, ?_⟩
  · rw [hv]
    exact Complex.ofReal_im _
  · have h : Tendsto (fun x : ι → ℝ => x i) (𝓝 0) (𝓝 0) := (continuous_apply i).continuousAt
    filter_upwards [h.eventually cutoff_eventually_one.eventually] with x hx
    simp [hv, f, bump, projection, hx]

end KKM.FourierRegularity
