import FourierDifferentiation

open scoped BigOperators
open KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem liftSeries_eq_value (f : Coeff (ι → ℤ)) (x : ι → ℝ) :
    liftSeries (fun n => f n) x = valueCLM (torus x) f := liftSeries_evaluated _ _

theorem value_perturbation (β : Coeff (ι → ℤ)) (A : ι → ι → Coeff (ι → ℤ))
    (b : ι → Coeff (ι → ℤ)) (z : Coeff (ι → ℤ)) (x : ι → ℝ) :
    valueCLM (torus x) (perturbation β A b z) =
      (∑ i, ∑ j, valueCLM (torus x) (A i j) * valueCLM (torus x) (secondInverse β i j z)) +
      ∑ i, valueCLM (torus x) (b i) * valueCLM (torus x) (firstInverse β i z) := by
  simp only [perturbation, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sum, convolutionCLM_apply, value_convolution]

def differentialPerturbation (β : Coeff (ι → ℤ)) (A : ι → ι → Coeff (ι → ℤ))
    (b : ι → Coeff (ι → ℤ)) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  perturbation β (fun i j => frequencyFactor ^ 2 • A i j) (fun i => frequencyFactor • b i)

theorem norm_differentialPerturbation_le (β : Coeff (ι → ℤ))
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ)) :
    ‖differentialPerturbation β A b‖ ≤ ((4 * Real.pi^2)⁻¹ * (1 + ‖β‖)) *
      (‖frequencyFactor ^ 2‖ * (∑ i, ∑ j, ‖A i j‖) + ‖frequencyFactor‖ * ∑ i, ‖b i‖) := by
  simpa only [differentialPerturbation, norm_smul, Finset.mul_sum] using
    norm_perturbation_le β (fun i j => frequencyFactor ^ 2 • A i j)
      (fun i => frequencyFactor • b i)

def correctedRhs (β : Coeff (ι → ℤ)) (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) : Coeff (ι → ℤ) :=
  smallInverse (differentialPerturbation β A b) h f

def variableSolution (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) : (ι → ℝ) → ℂ :=
  liftSeries (fun n => flatInverse β (torus a) (correctedRhs β A b h f) n)

theorem variableSolution_contDiff_two (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) :
    ContDiff ℝ 2 (variableSolution β a A b h f) :=
  flatInverse_contDiff_two _ _ _

theorem variableSolution_at_anchor (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) :
    variableSolution β a A b h f a = correctedRhs β A b h f 0 :=
  flatInverse_at_anchor _ _ _

/-- The synthesized function solves the anchored variable-coefficient equation
on the lifted torus, with the actual first and second directional derivatives. -/
theorem variableSolution_equation (β : Coeff (ι → ℤ)) (hβ : β 0 = 1) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) (x : ι → ℝ) :
    let u := variableSolution β a A b h f
    laplacian (fun n => flatInverse β (torus a) (correctedRhs β A b h f) n) x +
      u a * liftSeries (fun n => β n) x +
      (∑ i, ∑ j, liftSeries (fun n => A i j n) x *
        ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
      (∑ i, liftSeries (fun n => b i n) x * (fderiv ℝ u x) (Pi.single i 1)) =
        liftSeries (fun n => f n) x := by
  dsimp only
  let z := correctedRhs β A b h f
  have hz : z + differentialPerturbation β A b z = f := smallInverse_spec _ h f
  have hval := congrArg (valueCLM (torus x)) hz
  rw [map_add] at hval
  change valueCLM (torus x) z + valueCLM (torus x)
    (perturbation β (fun i j => frequencyFactor ^ 2 • A i j) (fun i => frequencyFactor • b i) z) = _ at hval
  rw [value_perturbation] at hval
  simp only [map_smul, smul_eq_mul] at hval
  have h2 (i j : ι) :
      ((fderiv ℝ (fderiv ℝ (variableSolution β a A b h f)) x) (Pi.single i 1)) (Pi.single j 1) =
      frequencyFactor ^ 2 * valueCLM (torus x) (secondInverse β i j z) :=
    flatInverse_second β z (torus a) x i j
  have h1 (i : ι) :
      (fderiv ℝ (variableSolution β a A b h f) x) (Pi.single i 1) =
      frequencyFactor * valueCLM (torus x) (firstInverse β i z) :=
    flatInverse_first β z (torus a) x i
  have hflat := flatInverse_laplacian β z (torus a) hβ x
  change laplacian (fun n => flatInverse β (torus a) z n) x +
    variableSolution β a A b h f a * liftSeries (fun n => β n) x +
      (∑ i, ∑ j, liftSeries (fun n => A i j n) x *
        ((fderiv ℝ (fderiv ℝ (variableSolution β a A b h f)) x) (Pi.single i 1)) (Pi.single j 1)) +
      (∑ i, liftSeries (fun n => b i n) x *
        (fderiv ℝ (variableSolution β a A b h f) x) (Pi.single i 1)) = _
  have h0 : variableSolution β a A b h f a = z 0 := variableSolution_at_anchor _ _ _ _ _ _
  simp only [h2, h1, liftSeries_eq_value, h0]
  simp only [liftSeries_eq_value] at hflat
  have hs2 : (∑ i, ∑ j, valueCLM (torus x) (A i j) *
      (frequencyFactor ^ 2 * valueCLM (torus x) (secondInverse β i j z))) =
      ∑ i, ∑ j, frequencyFactor ^ 2 * valueCLM (torus x) (A i j) *
        valueCLM (torus x) (secondInverse β i j z) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs1 : (∑ i, valueCLM (torus x) (b i) *
      (frequencyFactor * valueCLM (torus x) (firstInverse β i z))) =
      ∑ i, frequencyFactor * valueCLM (torus x) (b i) * valueCLM (torus x) (firstInverse β i z) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs2, hs1]
  rw [hflat]
  simpa only [liftSeries_eq_value, add_assoc] using hval

end KKM.RealFourier
