import FourierFlatInverse

open scoped BigOperators
open KKM.PeriodicInverse
noncomputable section
namespace KKM.RealFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def source (β : Coeff (ι → ℤ)) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  ContinuousLinearMap.id ℂ _ - (coordinate 0).smulRight β

@[simp] theorem source_apply (β f : Coeff (ι → ℤ)) (n : ι → ℤ) :
    source β f n = f n - f 0 * β n := rfl

theorem norm_source_apply_le (β f : Coeff (ι → ℤ)) :
    ‖source β f‖ ≤ (1 + ‖β‖) * ‖f‖ := by
  calc
    _ ≤ ‖f‖ + ‖f 0‖ * ‖β‖ := by
      change ‖f - f 0 • β‖ ≤ _
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ _ := by
      have h := lp.norm_apply_le_norm (p := 1) (by norm_num) f 0
      nlinarith [norm_nonneg β, norm_nonneg f]

def firstSymbol (i : ι) (n : ι → ℤ) : ℂ := ((n i : ℝ) / symbol n : ℝ)
def secondSymbol (i j : ι) (n : ι → ℤ) : ℂ :=
  (((n i : ℝ) * (n j : ℝ)) / symbol n : ℝ)

theorem firstSymbol_bound (i : ι) (n : ι → ℤ) :
    ‖firstSymbol i n‖ ≤ (4 * Real.pi^2)⁻¹ := by
  by_cases hn : n = 0
  · simp [firstSymbol, hn, zero_symbol]
    positivity
  · simpa only [firstSymbol, Complex.norm_real, Real.norm_eq_abs] using first_multiplier_bound hn i

theorem secondSymbol_bound (i j : ι) (n : ι → ℤ) :
    ‖secondSymbol i j n‖ ≤ (4 * Real.pi^2)⁻¹ := by
  by_cases hn : n = 0
  · simp [secondSymbol, hn, zero_symbol]
    positivity
  · simpa only [secondSymbol, Complex.norm_real, Real.norm_eq_abs] using derivative_multiplier_bound hn i j

/-- First frequency multiplier of the anchored inverse, omitting the factor 2πi. -/
def firstInverse (β : Coeff (ι → ℤ)) (i : ι) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  (diagonalCLM (firstSymbol i) _ (by positivity) (firstSymbol_bound i)).comp (source β)

/-- Second frequency multiplier of the anchored inverse, omitting the factor (2πi)². -/
def secondInverse (β : Coeff (ι → ℤ)) (i j : ι) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  (diagonalCLM (secondSymbol i j) _ (by positivity) (secondSymbol_bound i j)).comp (source β)

theorem norm_firstInverse_le (β : Coeff (ι → ℤ)) (i : ι) :
    ‖firstInverse β i‖ ≤ (4 * Real.pi^2)⁻¹ * (1 + ‖β‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  calc
    _ ≤ (4 * Real.pi^2)⁻¹ * ‖source β f‖ :=
      norm_diagonal_le _ _ (by positivity) (firstSymbol_bound i) _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_source_apply_le β f) (by positivity)

theorem norm_secondInverse_le (β : Coeff (ι → ℤ)) (i j : ι) :
    ‖secondInverse β i j‖ ≤ (4 * Real.pi^2)⁻¹ * (1 + ‖β‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  calc
    _ ≤ (4 * Real.pi^2)⁻¹ * ‖source β f‖ :=
      norm_diagonal_le _ _ (by positivity) (secondSymbol_bound i j) _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_source_apply_le β f) (by positivity)

theorem firstInverse_apply (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) (i : ι)
    (n : ι → ℤ) :
    firstInverse β i f n = (n i : ℂ) * flatInverse β a f n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [firstInverse, firstSymbol, zero_symbol]
  · rw [flatInverse_apply, solution_nonzero hn]
    change firstSymbol i n * (f n - f 0 * β n) = _
    simp only [firstSymbol, vCoeff, inverseCoeff, Complex.ofReal_div, Complex.ofReal_intCast]
    ring

theorem secondInverse_apply (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) (i j : ι)
    (n : ι → ℤ) :
    secondInverse β i j f n = (n i : ℂ) * (n j : ℂ) * flatInverse β a f n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [secondInverse, secondSymbol, zero_symbol]
  · rw [flatInverse_apply, solution_nonzero hn]
    change secondSymbol i j n * (f n - f 0 * β n) = _
    simp only [secondSymbol, vCoeff, inverseCoeff, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    ring

end KKM.RealFourier
