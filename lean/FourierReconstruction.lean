import FourierBounds

open scoped BigOperators
open MeasureTheory KKM.PeriodicDecay KKM.PeriodicWeighted
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coefficient_bound_of_sup (f : UnitAddTorus ι → ℂ) (M : ℝ)
    (hM : ∀ x, ‖f x‖ ≤ M) (n : ι → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ M := by
  exact KKM.PeriodicDecay.coefficient_bound n M hM

/-- Uniform bound with a single bound for the function and the pure
coordinate derivatives of order 2d+m. -/
theorem weighted_coefficient_bound (f : UnitAddTorus ι → ℂ) (hf : Continuous f)
    (m : ℕ) (M : ℝ) (h0 : ∀ x, ‖f x‖ ≤ M)
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f ∘ projection))
    (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι + m) (f ∘ projection) x‖ ≤ M) (n : ι → ℤ) :
    (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff f n‖ ≤ M * ∏ i, decay (n i) := by
  have h := coefficient_majorant f hf m M hs hd n
  rw [max_eq_left (coefficient_bound_of_sup f M h0 0)] at h
  exact h

theorem summable_weighted_coeff (f : UnitAddTorus ι → ℂ) (hf : Continuous f)
    (m : ℕ) (M : ℝ) (h0 : ∀ x, ‖f x‖ ≤ M)
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f ∘ projection))
    (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι + m) (f ∘ projection) x‖ ≤ M) :
    Summable (fun n : ι → ℤ => (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff f n‖) := by
  apply Summable.of_nonneg_of_le (fun n => by unfold radius; positivity)
    (weighted_coefficient_bound f hf m M h0 hs hd)
  exact (product_summable ι).mul_left M

theorem weighted_coeff_tsum_le (f : UnitAddTorus ι → ℂ) (hf : Continuous f)
    (m : ℕ) (M : ℝ) (h0 : ∀ x, ‖f x‖ ≤ M)
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f ∘ projection))
    (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι + m) (f ∘ projection) x‖ ≤ M) :
    (∑' n : ι → ℤ, (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff f n‖) ≤
      M * (∑' n : ι → ℤ, ∏ i, decay (n i)) := by
  rw [← tsum_mul_left]
  exact (summable_weighted_coeff f hf m M h0 hs hd).tsum_le_tsum
    (weighted_coefficient_bound f hf m M h0 hs hd) ((product_summable ι).mul_left M)

private theorem summable_coeff (f : UnitAddTorus ι → ℂ) (hf : Continuous f)
    (M : ℝ) (h0 : ∀ x, ‖f x‖ ≤ M)
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι) : WithTop ℕ∞) (f ∘ projection))
    (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι) (f ∘ projection) x‖ ≤ M) :
    Summable (fun n => ‖UnitAddTorus.mFourierCoeff f n‖) := by
  simpa using summable_weighted_coeff f hf 0 M h0 (by simpa using hs) (by simpa using hd)

def coefficients (f : C(UnitAddTorus ι, ℂ))
    (hf : ContDiff ℝ (↑(2 * Fintype.card ι) : WithTop ℕ∞) (f ∘ projection))
    (M : ℝ) (h0 : ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι) (f ∘ projection) x‖ ≤ M) :
    Coeff (ι → ℤ) :=
  ofSummable (UnitAddTorus.mFourierCoeff f) (summable_coeff f f.continuous M h0 hf hd)

@[simp] theorem coefficients_apply (f : C(UnitAddTorus ι, ℂ)) hf M h0 hd (n : ι → ℤ) :
    coefficients f hf M h0 hd n = UnitAddTorus.mFourierCoeff f n := rfl

theorem value_coefficients (f : C(UnitAddTorus ι, ℂ)) hf M h0 hd (x : UnitAddTorus ι) :
    valueCLM x (coefficients f hf M h0 hd) = f x := by
  have hs := summable_coeff f f.continuous M h0 hf hd
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (Summable.of_norm hs) x).tsum_eq

theorem norm_coefficients_le (f : C(UnitAddTorus ι, ℂ)) hf M h0 hd :
    ‖coefficients f hf M h0 hd‖ ≤ M * (∑' n : ι → ℤ, ∏ i, decay (n i)) := by
  have h := weighted_coeff_tsum_le f f.continuous 0 M h0 (by simpa using hf) (by simpa using hd)
  rw [← (hasSum_norm (coefficients f hf M h0 hd)).tsum_eq]
  simpa only [pow_zero, one_mul, coefficients_apply] using h

end KKM.RealFourier
