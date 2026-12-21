import WienerRawPolynomial

open KKM.RealFourier KKM.PeriodicInverse KKM.PeriodicLift
open KKM.WienerPolynomial
open scoped BigOperators KKM.RealFourier.Wiener

noncomputable section
namespace KKM.WienerFlat
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frequency_energy (n : ι → ℤ) :
    frequencyFactor^2 * (∑ i, (n i : ℂ) * (n i : ℂ)) = (symbol n : ℂ) := by
  have hf : frequencyFactor^2 = ((-(4 * Real.pi^2) : ℝ) : ℂ) := by
    unfold frequencyFactor
    push_cast
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [hf]
  simp only [symbol, energy, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem flat_coefficient (a : ι → ℝ) (f : W ι) :
    (∑ i, dTwo (singleZero (ι := ι) 1) i i f) +
      singleZero (valueCLM (torus a) (flatInverse (singleZero 1) (torus a) f)) = f := by
  have ha : valueCLM (torus a) (flatInverse (singleZero 1) (torus a) f) = f 0 := by
    simpa only [liftSeries_evaluated, valueCLM_apply] using flatInverse_at_anchor (singleZero 1) f a
  rw [ha]
  apply lp.ext
  funext n
  change (∑ i, dTwo (singleZero 1) i i f) n + (singleZero (ι := ι) (f 0)) n = f n
  have hs : (∑ i, dTwo (singleZero 1) i i f) n =
      (symbol n : ℂ) * flatInverse (singleZero 1) (torus a) f n := by
    simp only [lp.coeFn_sum, Finset.sum_apply]
    change (∑ i, frequencyFactor^2 * secondInverse (singleZero 1) i i f n) = _
    simp_rw [secondInverse_apply (singleZero 1) f (torus a)]
    rw [← frequency_energy n]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  by_cases hn : n = 0
  · subst n
    simp [zero_symbol, singleZero, lp.single_apply]
  · rw [flatInverse_apply, solution_nonzero hn]
    have hb : (singleZero (ι := ι) (1 : ℂ)) n = 0 := by
      simp [singleZero, lp.single_apply, hn]
    have hc : (singleZero (ι := ι) (f 0)) n = 0 := by
      simp [singleZero, lp.single_apply, hn]
    rw [hc, add_zero]
    change (symbol n : ℂ) * ((symbol n : ℂ)⁻¹ * (f n - (singleZero 1) n * f 0)) = f n
    rw [hb, zero_mul, sub_zero, ← mul_assoc, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (symbol_ne_zero hn)), one_mul]


/-- The flat principal operator plus the constant anchor correction. -/
def flatLinear (a : ι → ℝ) : W ι →L[ℝ] W ι :=
  (∑ i : ι, dTwo (singleZero (ι := ι) 1) i i) +
    ((singleZero (ι := ι)).restrictScalars ℝ).comp
      (((valueCLM (torus a)).restrictScalars ℝ).comp
        ((flatInverse (singleZero 1) (torus a)).restrictScalars ℝ))

theorem flatLinear_eq_id (a : ι → ℝ) : flatLinear a = ContinuousLinearMap.id ℝ (W ι) := by
  apply ContinuousLinearMap.ext
  intro f
  simpa [flatLinear] using flat_coefficient a f

/-- Derivative of the flat principal and anchor part, componentwise. -/
def flatModel (a : ι → ℝ) (v : Parameters ι) : Parameters ι :=
  (v.1, v.2.1, fun i j => flatLinear a (v.2.2 i j))

theorem flatModel_eq_id (a : ι → ℝ) : flatModel a = id := by
  funext v
  simp only [flatModel, flatLinear_eq_id, ContinuousLinearMap.id_apply, id_eq]

theorem flatModel_hasFDerivAt (a : ι → ℝ) (v : Parameters ι) :
    HasFDerivAt (flatModel a) (ContinuousLinearMap.id ℝ (Parameters ι)) v := by
  rw [flatModel_eq_id]
  exact hasFDerivAt_id v

#print axioms KKM.WienerFlat.flatLinear_eq_id
#print axioms KKM.WienerFlat.flatModel_hasFDerivAt

end KKM.WienerFlat
#print axioms KKM.WienerFlat.frequency_energy
#print axioms KKM.WienerFlat.flat_coefficient
