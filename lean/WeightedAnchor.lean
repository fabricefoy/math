import WeightedRealCoefficients
import PeriodicHarmonicAnchor

open Filter
open scoped Topology ContDiff
open KKM.PeriodicDecay KKM.RealFourier KKM.PeriodicCoordinates
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Encode the Fourier series of a torus function with a smooth lift. -/
theorem exists_weighted_coefficients (m : ℕ) (f : C(UnitAddTorus ι, ℂ))
    (hf : ContDiff ℝ ∞ (f ∘ projection)) :
    ∃ c : Coeff (ι → ℤ), (∀ n, unweight m c n = UnitAddTorus.mFourierCoeff f n) ∧
      ∀ z, valueCLM z (unweight m c) = f z := by
  let d := 2 * Fintype.card ι + m
  let K : Set (ι → ℝ) := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  have hK' : K.Nonempty := ⟨0, le_refl _, zero_le_one⟩
  obtain ⟨M, hM⟩ := (isCompact_range f.continuous.norm).bddAbove
  have hderiv (j : ι) : Continuous (coordinateIter j d (f ∘ projection)) :=
    (coordinateIter_smooth j _ _ 0 (hf.of_le (WithTop.coe_le_coe.mpr le_top))).continuous
  choose x hx hbound using fun j : ι => hK.exists_isMaxOn hK' (hderiv j).norm.continuousOn
  let C := max M (∑ j : ι, ‖coordinateIter j d (f ∘ projection) (x j)‖)
  have hb (z : UnitAddTorus ι) : ‖f z‖ ≤ C :=
    (hM (Set.mem_range_self z)).trans (le_max_left _ _)
  have hd (j : ι) (z : ι → ℝ) : ‖coordinateIter j d (f ∘ projection) z‖ ≤ C := by
    obtain ⟨y, hy, he⟩ := projection_unitCube (projection z)
    rw [coordinateIter_projection_eq j _ f he.symm]
    exact (hbound j hy).trans ((Finset.single_le_sum (fun k _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (le_max_right _ _))
  have hs : ContDiff ℝ (d : WithTop ℕ∞) (f ∘ projection) :=
    hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsm : HasMoment m (UnitAddTorus.mFourierCoeff f) := by
    simpa only [HasMoment, weight, mul_comm] using
      summable_weighted_coeff f f.continuous m C hb hs hd
  let c := encode m _ hsm
  have he (n : ι → ℤ) : unweight m c n = UnitAddTorus.mFourierCoeff f n := unweight_encode m _ hsm n
  refine ⟨c, he, fun z => ?_⟩
  rw [valueCLM_apply]
  unfold KKM.PeriodicInverse.evaluated
  simp only [he]
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (Summable.of_norm (moment_summable hsm)) z).tsum_eq

end KKM.FourierRegularity
