import FourierMoment

open scoped BigOperators
open KKM.RealFourier KKM.PeriodicWeighted
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem weight_pos (m : ℕ) (n : ι → ℤ) : 0 < weight m n :=
  zero_lt_one.trans_le (weight_one_le m n)

private theorem inv_weight_bound (m : ℕ) (n : ι → ℤ) :
    ‖((weight m n : ℂ)⁻¹)‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos m n)]
  exact inv_le_one_of_one_le₀ (weight_one_le m n)

/-- Decode a weighted coefficient sequence into ordinary Wiener space. -/
def unweight (m : ℕ) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  diagonalCLM (fun n => (weight m n : ℂ)⁻¹) 1 (by norm_num) (inv_weight_bound m)

@[simp] theorem unweight_apply (m : ℕ) (f : Coeff (ι → ℤ)) (n : ι → ℤ) :
    unweight m f n = (weight m n : ℂ)⁻¹ * f n := rfl

theorem unweight_injective (m : ℕ) : Function.Injective (unweight (ι := ι) m) := by
  intro f g h
  apply lp.ext
  funext n
  have hn : (weight m n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos m n).ne')
  exact mul_left_cancel₀ hn (congrArg (fun z : Coeff (ι → ℤ) => z n) h)

private def weightedAtom (m : ℕ) (f g : Coeff (ι → ℤ)) (p : (ι → ℤ) × (ι → ℤ)) :
    Coeff (ι → ℤ) :=
  ((weight m (p.1+p.2) / (weight m p.1 * weight m p.2) : ℝ) : ℂ) • atom f g p

private theorem norm_weightedAtom_le (m : ℕ) (f g : Coeff (ι → ℤ)) (p : (ι → ℤ) × (ι → ℤ)) :
    ‖weightedAtom m f g p‖ ≤ ‖f p.1‖ * ‖g p.2‖ := by
  have hd : 0 < weight m p.1 * weight m p.2 := mul_pos (weight_pos _ _) (weight_pos _ _)
  have hr : 0 ≤ weight m (p.1+p.2) / (weight m p.1 * weight m p.2) :=
    (div_pos (weight_pos _ _) hd).le
  unfold weightedAtom
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_atom]
  exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((div_le_one hd).mpr (weight_add_le m _ _))

private theorem summable_weightedAtom (m : ℕ) (f g : Coeff (ι → ℤ)) :
    Summable (weightedAtom m f g) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun p => norm_nonneg _)
    (norm_weightedAtom_le m f g) (summable_products f g))

/-- Multiplication on encoded weighted ℓ¹ coefficients. -/
def weightedConvolution (m : ℕ) (f g : Coeff (ι → ℤ)) : Coeff (ι → ℤ) :=
  ∑' p, weightedAtom m f g p

theorem norm_weightedConvolution_le (m : ℕ) (f g : Coeff (ι → ℤ)) :
    ‖weightedConvolution m f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hs : Summable (fun p => ‖weightedAtom m f g p‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _)
      (norm_weightedAtom_le m f g) (summable_products f g)
  calc
    _ ≤ ∑' p, ‖weightedAtom m f g p‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' p : (ι → ℤ) × (ι → ℤ), ‖f p.1‖ * ‖g p.2‖ :=
      hs.tsum_le_tsum (norm_weightedAtom_le m f g) (summable_products f g)
    _ = _ := by
      rw [← (summable_norm f).tsum_mul_tsum (summable_norm g) (summable_products f g),
        (hasSum_norm f).tsum_eq, (hasSum_norm g).tsum_eq]

private theorem unweight_weightedAtom (m : ℕ) (f g : Coeff (ι → ℤ)) (p : (ι → ℤ) × (ι → ℤ)) :
    unweight m (weightedAtom m f g p) = atom (unweight m f) (unweight m g) p := by
  apply lp.ext
  funext n
  change (weight m n : ℂ)⁻¹ * _ = _
  by_cases hn : n = p.1+p.2
  · subst n
    have h1 : (weight m p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne'
    have h2 : (weight m p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne'
    have h3 : (weight m (p.1+p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne'
    simp only [weightedAtom, atom, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, Pi.single_eq_same, unweight_apply, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp
  · simp [weightedAtom, atom, lp.single_apply, Pi.single_eq_of_ne hn]

theorem unweight_weightedConvolution (m : ℕ) (f g : Coeff (ι → ℤ)) :
    unweight m (weightedConvolution m f g) = convolution (unweight m f) (unweight m g) := by
  unfold weightedConvolution convolution
  rw [(unweight m).map_tsum (summable_weightedAtom m f g)]
  exact tsum_congr (unweight_weightedAtom m f g)

theorem weightedConvolution_add_left (m : ℕ) (f g h : Coeff (ι → ℤ)) :
    weightedConvolution m (f+g) h = weightedConvolution m f h + weightedConvolution m g h := by
  apply unweight_injective m
  simp only [map_add, unweight_weightedConvolution, convolution_add_left]

theorem weightedConvolution_add_right (m : ℕ) (f g h : Coeff (ι → ℤ)) :
    weightedConvolution m f (g+h) = weightedConvolution m f g + weightedConvolution m f h := by
  apply unweight_injective m
  simp only [map_add, unweight_weightedConvolution, convolution_add_right]

theorem weightedConvolution_smul_left (m : ℕ) (c : ℂ) (f g : Coeff (ι → ℤ)) :
    weightedConvolution m (c • f) g = c • weightedConvolution m f g := by
  apply unweight_injective m
  simp only [map_smul, unweight_weightedConvolution, convolution_smul_left]

theorem weightedConvolution_smul_right (m : ℕ) (c : ℂ) (f g : Coeff (ι → ℤ)) :
    weightedConvolution m f (c • g) = c • weightedConvolution m f g := by
  apply unweight_injective m
  simp only [map_smul, unweight_weightedConvolution, convolution_smul_right]

def weightedConvolutionCLM (m : ℕ) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  (LinearMap.mk₂ ℂ (weightedConvolution m) (weightedConvolution_add_left m)
    (weightedConvolution_smul_left m) (weightedConvolution_add_right m)
    (weightedConvolution_smul_right m)).mkContinuous₂ 1 (by
      intro f g
      simpa using norm_weightedConvolution_le m f g)

@[simp] theorem weightedConvolutionCLM_apply (m : ℕ) (f g : Coeff (ι → ℤ)) :
    weightedConvolutionCLM m f g = weightedConvolution m f g := rfl

end KKM.FourierRegularity
