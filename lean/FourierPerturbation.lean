import FourierSynthesis

open scoped BigOperators
noncomputable section
namespace KKM.RealFourier

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

theorem norm_convolutionCLM_le (f : Coeff Γ) : ‖convolutionCLM f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact norm_convolution_le f

section Perturbation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Perturbation after composition with the anchored inverse. The
coefficients here include the Fourier differentiation factors. -/
def perturbation (β : Coeff (ι → ℤ)) (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) :
    Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  (∑ i, ∑ j, (convolutionCLM (A i j)).comp (secondInverse β i j)) +
    ∑ i, (convolutionCLM (b i)).comp (firstInverse β i)

theorem norm_perturbation_le (β : Coeff (ι → ℤ)) (A : ι → ι → Coeff (ι → ℤ))
    (b : ι → Coeff (ι → ℤ)) :
    ‖perturbation β A b‖ ≤ ((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) *
      ((∑ i, ∑ j, ‖A i j‖) + ∑ i, ‖b i‖) := by
  let K := (4 * Real.pi^2)⁻¹ * (1 + ‖β‖)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h₂ (i j : ι) : ‖(convolutionCLM (A i j)).comp (secondInverse β i j)‖ ≤ ‖A i j‖ * K :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_convolutionCLM_le _) (norm_secondInverse_le _ _ _)
        (norm_nonneg _) (norm_nonneg _))
  have h₁ (i : ι) : ‖(convolutionCLM (b i)).comp (firstInverse β i)‖ ≤ ‖b i‖ * K :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_convolutionCLM_le _) (norm_firstInverse_le _ _)
        (norm_nonneg _) (norm_nonneg _))
  change ‖_ + _‖ ≤ K * _
  calc
    _ ≤ ‖∑ i, ∑ j, (convolutionCLM (A i j)).comp (secondInverse β i j)‖ +
        ‖∑ i, (convolutionCLM (b i)).comp (firstInverse β i)‖ := norm_add_le _ _
    _ ≤ (∑ i, ∑ j, ‖A i j‖ * K) + ∑ i, ‖b i‖ * K := by
      apply add_le_add
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h₂ i j))
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₁ i)
    _ = _ := by simp only [← Finset.sum_mul]; ring

/-- Invert the identity plus a strictly contractive bounded perturbation. -/
def smallInverse (P : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ)) (h : ‖P‖ < 1) :
    Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  ↑((isUnit_one_sub_of_norm_lt_one (x := -P) (by simpa using h)).unit⁻¹)

theorem smallInverse_spec (P : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ)) (h : ‖P‖ < 1)
    (f : Coeff (ι → ℤ)) : (1 + P) (smallInverse P h f) = f := by
  have hu := isUnit_one_sub_of_norm_lt_one (x := -P) (by simpa using h)
  have he : (1 + P) * smallInverse P h = 1 := by
    unfold smallInverse
    simpa only [sub_neg_eq_add, hu.unit_spec] using (Units.mul_inv hu.unit)
  exact congrArg (fun L : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) => L f) he

def perturbedInverse (β : Coeff (ι → ℤ)) (a : UnitAddTorus ι)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖perturbation β A b‖ < 1) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  (flatInverse β a).comp (smallInverse (perturbation β A b) h)

theorem perturbedInverse_spec (β : Coeff (ι → ℤ)) (a : UnitAddTorus ι)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖perturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) :
    let z := smallInverse (perturbation β A b) h f
    z + perturbation β A b z = f ∧ perturbedInverse β a A b h f = flatInverse β a z := by
  dsimp only
  exact ⟨smallInverse_spec _ h f, rfl⟩

end Perturbation
end KKM.RealFourier
