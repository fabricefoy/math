import PeriodicTorusCoordinates
import FourierPeriodicSmall
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic

open Filter MeasureTheory
open scoped Topology ContDiff
open KKM.PeriodicDecay KKM.RealFourier

noncomputable section
namespace KKM.PeriodicCoordinates

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def anchorBump (i : ι) (z : UnitAddTorus ι) : ℝ :=
  1 - circleCutoff (z i)

omit [Fintype ι] [DecidableEq ι] in
private theorem anchorBump_continuous (i : ι) : Continuous (anchorBump i) :=
  continuous_const.sub (circleCutoff_continuous.comp (continuous_apply i))

omit [Fintype ι] [DecidableEq ι] in
private theorem anchorBump_nonneg (i : ι) (z : UnitAddTorus ι) : 0 ≤ anchorBump i z := by
  obtain ⟨x, hx⟩ := projection_surjective z
  rw [← hx]
  simp only [anchorBump, projection, circleCutoff_coe, cutoff, sub_nonneg]
  exact Real.smoothTransition.le_one _

omit [DecidableEq ι] in
private theorem anchorBump_mean_pos (i : ι) : 0 < ∫ z, anchorBump i z := by
  have h := anchorBump_continuous i
  apply h.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := projection (fun _ : ι => (1/2 : ℝ)))
    (HasCompactSupport.of_compactSpace _) (anchorBump_nonneg i)
  simp only [anchorBump, projection, circleCutoff_coe]
  have he : angle (1/2) = Real.pi := by unfold angle; ring
  rw [cutoff_eq_zero (x := 1/2) (by rw [he, Real.cos_pi]; norm_num)]
  norm_num

private def anchorFunction (i : ι) : C(UnitAddTorus ι, ℂ) :=
  ⟨fun z => ((anchorBump i z / ∫ y, anchorBump i y : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((anchorBump_continuous i).div_const _)⟩

omit [DecidableEq ι] in
private theorem anchorFunction_lift_smooth (i : ι) :
    ContDiff ℝ ∞ (anchorFunction i ∘ projection) := by
  change ContDiff ℝ ∞ (fun x : ι → ℝ =>
    ((anchorBump i (projection x) / ∫ y, anchorBump i y : ℝ) : ℂ))
  simp only [anchorBump, projection, circleCutoff_coe]
  exact Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.sub (cutoff_contDiff.comp (contDiff_apply ℝ ℝ i))).div_const _)

omit [DecidableEq ι] in
private theorem anchorFunction_zeroMode (i : ι) :
    UnitAddTorus.mFourierCoeff (anchorFunction i) 0 = 1 := by
  have h := anchorBump_mean_pos i
  simp only [UnitAddTorus.mFourierCoeff, neg_zero, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_smul, anchorFunction, ContinuousMap.coe_mk]
  rw [integral_complex_ofReal, integral_div, div_self h.ne']
  norm_num

/-- A real mean-one coefficient supported away from a neighborhood of the center. -/
theorem exists_harmonic_anchor (i : ι) :
    ∃ β : Coeff (ι → ℤ), β 0 = 1 ∧
      (∀ z : UnitAddTorus ι, (valueCLM z β).im = 0) ∧
      (fun x : ι → ℝ => valueCLM (projection x) β) =ᶠ[𝓝 0] (fun _ => 0) := by
  let f := anchorFunction i
  have hsmooth := anchorFunction_lift_smooth i
  have hs : ContDiff ℝ (↑(2 * Fintype.card ι) : WithTop ℕ∞) (f ∘ projection) :=
    hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)
  let K : Set (ι → ℝ) := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  have hK' : K.Nonempty := ⟨0, le_refl 0, zero_le_one⟩
  obtain ⟨M, hM⟩ := (isCompact_range (f.continuous.norm)).bddAbove
  have hderiv (j : ι) : Continuous
      (coordinateIter j (2 * Fintype.card ι) (f ∘ projection)) :=
    (coordinateIter_smooth j _ _ 0 (by simpa using hs)).continuous
  choose x hx hbound using fun j : ι =>
    hK.exists_isMaxOn hK' (hderiv j).norm.continuousOn
  let C := max M (∑ j : ι, ‖coordinateIter j (2 * Fintype.card ι) (f ∘ projection) (x j)‖)
  have hb (z : UnitAddTorus ι) : ‖f z‖ ≤ C :=
    (hM (Set.mem_range_self z)).trans (le_max_left _ _)
  have hd (j : ι) (z : ι → ℝ) :
      ‖coordinateIter j (2 * Fintype.card ι) (f ∘ projection) z‖ ≤ C := by
    obtain ⟨y, hy, he⟩ := projection_unitCube (projection z)
    rw [coordinateIter_projection_eq j _ f he.symm]
    exact (hbound j hy).trans ((Finset.single_le_sum (fun k _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (le_max_right _ _))
  let β := coefficients f hs C hb hd
  have heq z : valueCLM z β = f z := value_coefficients f hs C hb hd z
  refine ⟨β, anchorFunction_zeroMode i, fun z => ?_, ?_⟩
  · rw [heq]
    exact Complex.ofReal_im _
  · have h : Tendsto (fun x : ι → ℝ => x i) (𝓝 0) (𝓝 0) :=
      (continuous_apply i).continuousAt
    filter_upwards [h.eventually cutoff_eventually_one.eventually] with x hx
    simp [heq, f, anchorFunction, anchorBump, projection, hx]

end KKM.PeriodicCoordinates
