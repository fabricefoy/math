import MomentSynthesis

open scoped BigOperators
open KKM.RealFourier KKM.PeriodicLift KKM.PeriodicWeighted
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def axisMap (i : ι) : (ι → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private def insertAxis (i : ι) : ℂ →L[ℝ] ((ι → ℝ) →L[ℝ] ℂ) :=
  Complex.reCLM.smulRight (axisMap i) +
    Complex.imCLM.smulRight (Complex.I • axisMap i)

private theorem insertAxis_apply (i : ι) (c : ℂ) (v : ι → ℝ) :
    insertAxis i c v = c * (v i : ℂ) := by
  simp only [insertAxis, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.smul_apply,
    axisMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul]
  calc
    _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (v i : ℂ) := by ring
    _ = _ := by rw [Complex.re_add_im]

theorem liftSeries_fderiv_sum {w : (ι → ℤ) → ℂ} (hw : HasMoment 1 w) :
    fderiv ℝ (liftSeries w) =
      fun x => ∑ i, insertAxis i (liftSeries (derivCoeff i w) x) := by
  funext x
  ext v
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
    calc
      v = ∑ i, Pi.single i (v i) := (Finset.univ_sum_single v).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ext j
        by_cases h : j = i <;> simp [h, Pi.single_apply]
  simp only [ContinuousLinearMap.sum_apply, insertAxis_apply]
  conv_lhs => arg 2; rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, liftSeries_partial hw]
  simp [Complex.real_smul, mul_comm]

/-- Polynomial moments imply finite differentiability of the Fourier synthesis. -/
theorem liftSeries_contDiff_of_moment (m : ℕ) {w : (ι → ℤ) → ℂ}
    (hw : HasMoment m w) : ContDiff ℝ (m : WithTop ℕ∞) (liftSeries w) := by
  induction m generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    unfold liftSeries
    apply continuous_tsum (u := fun n => ‖w n‖) _ (moment_summable hw)
    · intro n x
      simp only [wave, norm_mul, wave_norm, mul_one, le_refl]
    · intro n
      exact (show Differentiable ℝ (wave w n) from
        fun x => (wave_derivative n (w n) x).differentiableAt).continuous
  | succ m ih =>
    have h₁ : HasMoment 1 w := hasMoment_mono (by omega) hw
    have hd : Differentiable ℝ (liftSeries w) := fun x =>
      (liftSeries_hasFDerivAt w (moment_summable h₁) (moment_phase_summable h₁) x).differentiableAt
    have h₂ : ContDiff ℝ (m : WithTop ℕ∞) (fderiv ℝ (liftSeries w)) := by
      rw [liftSeries_fderiv_sum h₁]
      apply ContDiff.sum
      intro i _
      exact (insertAxis i).contDiff.comp (ih (hasMoment_derivCoeff hw i))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨hd, (by simp), h₂⟩

end KKM.FourierRegularity
