import WeightedHarmonicAnchor

open scoped BigOperators
open KKM.RealFourier
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_unweight_le (m : ℕ) (f : Coeff (ι → ℤ)) : ‖unweight m f‖ ≤ ‖f‖ := by
  have h : ‖unweight (ι := ι) m‖ ≤ 1 := norm_diagonalCLM_le _ _ _ _
  simpa using (ContinuousLinearMap.le_opNorm (unweight m) f).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg f))

end KKM.FourierRegularity
