import RealVariableFourier

open scoped BigOperators
open KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_correctedRhs_le (β : Coeff (ι → ℤ)) (A : ι → ι → Coeff (ι → ℤ))
    (b : ι → Coeff (ι → ℤ)) (h : ‖differentialPerturbation β A b‖ < 1)
    (hh : ‖differentialPerturbation β A b‖ ≤ 1/2) (f : Coeff (ι → ℤ)) :
    ‖correctedRhs β A b h f‖ ≤ 2 * ‖f‖ := by
  let P := differentialPerturbation β A b
  let z := correctedRhs β A b h f
  have he : z + P z = f := smallInverse_spec P h f
  have hn : ‖z‖ ≤ ‖f‖ + ‖P‖ * ‖z‖ := by
    calc
      ‖z‖ = ‖f - P z‖ := by rw [← he, add_sub_cancel_right]
      _ ≤ ‖f‖ + ‖P z‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact P.le_opNorm z
  have hp : ‖P‖ ≤ (1:ℝ)/2 := hh
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  change ‖z‖ ≤ 2 * ‖f‖
  nlinarith

def gradientConstant (β : Coeff (ι → ℤ)) : ℝ :=
  ‖frequencyFactor‖ * ((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) * 2

theorem gradientConstant_nonneg (β : Coeff (ι → ℤ)) : 0 ≤ gradientConstant β := by
  unfold gradientConstant
  positivity

theorem realSolution_partial_bound (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1)
    (hh : ‖differentialPerturbation β A b‖ ≤ 1/2) (f : Coeff (ι → ℤ))
    (x : ι → ℝ) (i : ι) :
    |(fderiv ℝ (realSolution β a A b h f) x) (Pi.single i 1)| ≤ gradientConstant β * ‖f‖ := by
  let u := variableSolution β a A b h f
  let z := correctedRhs β A b h f
  have hu : ContDiff ℝ 2 u := variableSolution_contDiff_two _ _ _ _ _ _
  have hd : fderiv ℝ (realSolution β a A b h f) x =
      Complex.reCLM.comp (fderiv ℝ u x) := re_fderiv u hu x
  have h1 : (fderiv ℝ u x) (Pi.single i 1) =
      frequencyFactor * valueCLM (torus x) (firstInverse β i z) :=
    flatInverse_first β z (torus a) x i
  calc
    _ = |(frequencyFactor * valueCLM (torus x) (firstInverse β i z)).re| := by
      rw [hd, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, h1]
    _ ≤ ‖frequencyFactor * valueCLM (torus x) (firstInverse β i z)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖frequencyFactor‖ * ‖firstInverse β i z‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (value_bound _ _) (norm_nonneg _)
    _ ≤ ‖frequencyFactor‖ * (((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((firstInverse β i).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (norm_firstInverse_le β i) (norm_nonneg _))
    _ ≤ gradientConstant β * ‖f‖ := by
      have hz := norm_correctedRhs_le β A b h hh f
      unfold gradientConstant
      calc
        _ ≤ ‖frequencyFactor‖ * (((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) * (2 * ‖f‖)) := by
          gcongr
        _ = _ := by ring

end KKM.RealFourier
