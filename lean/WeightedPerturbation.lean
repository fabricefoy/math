import WeightedInverse

open scoped BigOperators
open KKM.RealFourier KKM.PeriodicLift
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_weightedConvolutionCLM_le (m : ℕ) (f : Coeff (ι → ℤ)) :
    ‖weightedConvolutionCLM m f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  simpa only [weightedConvolutionCLM_apply] using norm_weightedConvolution_le m f g

/-- Perturbation in the encoded polynomially weighted Wiener space. -/
def weightedPerturbation (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) :
    Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  (∑ i, ∑ j, (weightedConvolutionCLM m (A i j)).comp (secondInverse β i j)) +
    ∑ i, (weightedConvolutionCLM m (b i)).comp (firstInverse β i)

theorem norm_weightedPerturbation_le (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) :
    ‖weightedPerturbation m β A b‖ ≤ ((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) *
      ((∑ i, ∑ j, ‖A i j‖) + ∑ i, ‖b i‖) := by
  let K := (4 * Real.pi^2)⁻¹ * (1 + ‖β‖)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h₂ (i j : ι) : ‖(weightedConvolutionCLM m (A i j)).comp (secondInverse β i j)‖ ≤ ‖A i j‖ * K :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_weightedConvolutionCLM_le m _) (norm_secondInverse_le _ _ _)
        (norm_nonneg _) (norm_nonneg _))
  have h₁ (i : ι) : ‖(weightedConvolutionCLM m (b i)).comp (firstInverse β i)‖ ≤ ‖b i‖ * K :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_weightedConvolutionCLM_le m _) (norm_firstInverse_le _ _)
        (norm_nonneg _) (norm_nonneg _))
  change ‖_ + _‖ ≤ K * _
  calc
    _ ≤ ‖∑ i, ∑ j, (weightedConvolutionCLM m (A i j)).comp (secondInverse β i j)‖ +
        ‖∑ i, (weightedConvolutionCLM m (b i)).comp (firstInverse β i)‖ := norm_add_le _ _
    _ ≤ (∑ i, ∑ j, ‖A i j‖ * K) + ∑ i, ‖b i‖ * K := by
      apply add_le_add
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h₂ i j))
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₁ i)
    _ = _ := by simp only [← Finset.sum_mul]; ring

theorem unweight_weightedPerturbation (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) (f : Coeff (ι → ℤ)) :
    unweight m (weightedPerturbation m β A b f) =
      perturbation (unweight m β) (fun i j => unweight m (A i j)) (fun i => unweight m (b i))
        (unweight m f) := by
  simp only [weightedPerturbation, perturbation, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, map_add, map_sum,
    weightedConvolutionCLM_apply, convolutionCLM_apply, unweight_weightedConvolution,
    unweight_firstInverse, unweight_secondInverse]

def weightedDifferentialPerturbation (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) :
    Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  weightedPerturbation m β (fun i j => frequencyFactor ^ 2 • A i j) (fun i => frequencyFactor • b i)

theorem norm_weightedDifferentialPerturbation_le (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) :
    ‖weightedDifferentialPerturbation m β A b‖ ≤ ((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) *
      (‖frequencyFactor ^ 2‖ * (∑ i, ∑ j, ‖A i j‖) + ‖frequencyFactor‖ * ∑ i, ‖b i‖) := by
  simpa only [weightedDifferentialPerturbation, norm_smul, Finset.mul_sum] using
    norm_weightedPerturbation_le m β (fun i j => frequencyFactor ^ 2 • A i j)
      (fun i => frequencyFactor • b i)

theorem unweight_weightedDifferentialPerturbation (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) (f : Coeff (ι → ℤ)) :
    unweight m (weightedDifferentialPerturbation m β A b f) =
      differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
        (fun i => unweight m (b i)) (unweight m f) := by
  simpa only [weightedDifferentialPerturbation, differentialPerturbation, map_smul] using
    unweight_weightedPerturbation m β (fun i j => frequencyFactor ^ 2 • A i j)
      (fun i => frequencyFactor • b i) f

private theorem smallInverse_left (P : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ)) (h : ‖P‖ < 1)
    (f : Coeff (ι → ℤ)) : smallInverse P h ((1+P) f) = f := by
  have hu := isUnit_one_sub_of_norm_lt_one (x := -P) (by simpa using h)
  have he : smallInverse P h * (1+P) = 1 := by
    unfold smallInverse
    simpa only [sub_neg_eq_add, hu.unit_spec] using (Units.inv_mul hu.unit)
  exact congrArg (fun L : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) => L f) he

theorem unweight_smallInverse (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (hw : ‖weightedDifferentialPerturbation m β A b‖ < 1)
    (h : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
      (fun i => unweight m (b i))‖ < 1) (f : Coeff (ι → ℤ)) :
    unweight m (smallInverse (weightedDifferentialPerturbation m β A b) hw f) =
      smallInverse (differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
        (fun i => unweight m (b i))) h (unweight m f) := by
  let P := weightedDifferentialPerturbation m β A b
  let Q := differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
    (fun i => unweight m (b i))
  let z := smallInverse P hw f
  have hz : z + P z = f := smallInverse_spec P hw f
  have he : (1+Q) (unweight m z) = unweight m f := by
    change unweight m z + Q (unweight m z) = _
    rw [← unweight_weightedDifferentialPerturbation]
    exact (map_add (unweight m) z (P z)).symm.trans (congrArg (unweight m) hz)
  change unweight m z = smallInverse Q h (unweight m f)
  rw [← he, smallInverse_left]

/-- The original corrected solution has the same polynomial moment as the
encoded forcing when both perturbations are invertible. -/
theorem hasMoment_corrected_solution (m : ℕ) (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (hw : ‖weightedDifferentialPerturbation m β A b‖ < 1)
    (h : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
      (fun i => unweight m (b i))‖ < 1) (a : UnitAddTorus ι) (f : Coeff (ι → ℤ)) :
    HasMoment m (fun n => flatInverse (unweight m β) a
      (smallInverse (differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
        (fun i => unweight m (b i))) h (unweight m f)) n) := by
  let z := smallInverse (weightedDifferentialPerturbation m β A b) hw f
  have he := unweight_weightedFlatInverse m β z a
  rw [unweight_smallInverse m β A b hw h f] at he
  rw [← he]
  exact hasMoment_unweight m _

end KKM.FourierRegularity
