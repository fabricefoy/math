import WeightedConvolution

open scoped BigOperators
open KKM.RealFourier KKM.PeriodicLift KKM.PeriodicInverse KKM.PeriodicWeighted
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Encode a coefficient sequence with finite polynomial moment in ordinary ℓ¹. -/
def encode (m : ℕ) (f : (ι → ℤ) → ℂ) (hf : HasMoment m f) : Coeff (ι → ℤ) :=
  ofSummable (fun n => (weight m n : ℂ) * f n) (by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (weight_one_le m _)), mul_comm] using hf)

@[simp] theorem encode_apply (m : ℕ) (f : (ι → ℤ) → ℂ) (hf : HasMoment m f) (n : ι → ℤ) :
    encode m f hf n = (weight m n : ℂ) * f n := rfl

theorem unweight_encode (m : ℕ) (f : (ι → ℤ) → ℂ) (hf : HasMoment m f) (n : ι → ℤ) :
    unweight m (encode m f hf) n = f n := by
  have hn : (weight m n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (weight_one_le m n)))
  simp only [unweight_apply, encode_apply, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem hasMoment_unweight (m : ℕ) (f : Coeff (ι → ℤ)) :
    HasMoment m (fun n => unweight m f n) := by
  have he (n : ι → ℤ) : ‖unweight m f n‖ * weight m n = ‖f n‖ := by
    have hn : 0 < weight m n := zero_lt_one.trans_le (weight_one_le m n)
    rw [unweight_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    field_simp
  unfold HasMoment
  simpa only [he] using summable_norm f

theorem unweight_flatV (m : ℕ) (β f : Coeff (ι → ℤ)) :
    unweight m (flatV β f) = flatV (unweight m β) (unweight m f) := by
  apply lp.ext
  funext n
  change (weight m n : ℂ)⁻¹ * _ = _
  simp only [flatV_apply, vCoeff, unweight_apply, weight_zero, Complex.ofReal_one, inv_one,
    one_mul]
  ring

theorem unweight_firstInverse (m : ℕ) (β f : Coeff (ι → ℤ)) (i : ι) :
    unweight m (firstInverse β i f) = firstInverse (unweight m β) i (unweight m f) := by
  apply lp.ext
  funext n
  change (weight m n : ℂ)⁻¹ * (firstSymbol i n * (f n - f 0 * β n)) =
    firstSymbol i n * (unweight m f n - unweight m f 0 * unweight m β n)
  simp only [unweight_apply, weight_zero, Complex.ofReal_one, inv_one, one_mul]
  ring

theorem unweight_secondInverse (m : ℕ) (β f : Coeff (ι → ℤ)) (i j : ι) :
    unweight m (secondInverse β i j f) = secondInverse (unweight m β) i j (unweight m f) := by
  apply lp.ext
  funext n
  change (weight m n : ℂ)⁻¹ * (secondSymbol i j n * (f n - f 0 * β n)) =
    secondSymbol i j n * (unweight m f n - unweight m f 0 * unweight m β n)
  simp only [unweight_apply, weight_zero, Complex.ofReal_one, inv_one, one_mul]
  ring

/-- Flat anchored inverse in weighted coordinates. The constant correction
uses evaluation of the decoded series, not the encoded one. -/
def weightedFlatInverse (m : ℕ) (β : Coeff (ι → ℤ)) (a : UnitAddTorus ι) :
    Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  flatV β + singleZero.comp (coordinate 0 - ((valueCLM a).comp (unweight m)).comp (flatV β))

theorem unweight_singleZero (m : ℕ) (c : ℂ) :
    unweight (ι := ι) m (singleZero c) = singleZero c := by
  classical
  apply lp.ext
  funext n
  by_cases hn : n = 0
  · subst n
    simp [unweight_apply, weight_zero, singleZero, lp.single_apply]
  · simp [unweight_apply, singleZero, lp.single_apply, Pi.single_eq_of_ne hn]

theorem unweight_weightedFlatInverse (m : ℕ) (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) :
    unweight m (weightedFlatInverse m β a f) = flatInverse (unweight m β) a (unweight m f) := by
  have h0 : unweight m f 0 = f 0 := by simp [unweight_apply, weight_zero]
  have hcoord (z : Coeff (ι → ℤ)) : unweight m z 0 = z 0 := by simp [unweight_apply, weight_zero]
  simp only [weightedFlatInverse, flatInverse, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, coordinate_apply,
    map_add, unweight_singleZero, unweight_flatV, hcoord]

end KKM.FourierRegularity
