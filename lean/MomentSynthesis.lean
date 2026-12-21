import WeightedPerturbation

open scoped BigOperators
open KKM.RealFourier KKM.PeriodicLift KKM.PeriodicWeighted
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phaseL_radius_bound (n : ι → ℤ) :
    ‖phaseL n‖ ≤ (2 * Real.pi * (Fintype.card ι : ℝ)) * (1 + radius n) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · have := radius_nonneg n
    positivity
  · intro x
    rw [phaseL_apply]
    unfold phase
    calc
      _ ≤ ∑ i, ‖2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : ι, (2 * Real.pi * (1 + radius n)) * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, h2,
          Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have hn : |(n i : ℝ)| ≤ 1 + radius n :=
          (coord_le_radius n i).trans (by linarith [radius_nonneg n])
        have hx : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
        exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hx (abs_nonneg _)
          (by have := radius_nonneg n; positivity)
      _ = _ := by simp; ring

def derivCoeff (i : ι) (w : (ι → ℤ) → ℂ) (n : ι → ℤ) : ℂ :=
  phaseL n (Pi.single i 1) * w n

theorem hasMoment_derivCoeff {m : ℕ} {w : (ι → ℤ) → ℂ}
    (hw : HasMoment (m+1) w) (i : ι) : HasMoment m (derivCoeff i w) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (zero_le_one.trans (weight_one_le _ _))) _
    (hw.mul_left (2 * Real.pi))
  intro n
  have hi : ‖phaseL n (Pi.single i 1)‖ ≤ 2 * Real.pi * (1 + radius n) := by
    rw [phaseL_single]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, h2,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    gcongr
    exact (coord_le_radius n i).trans (by linarith [radius_nonneg n])
  dsimp only [derivCoeff]
  rw [norm_mul, weight, weight, pow_succ]
  have hn := radius_nonneg n
  calc
    _ ≤ (2 * Real.pi * (1 + radius n) * ‖w n‖) * (1 + radius n)^m := by
      gcongr
    _ = _ := by ring

theorem moment_summable {m : ℕ} {w : (ι → ℤ) → ℂ} (hw : HasMoment m w) :
    Summable (fun n => ‖w n‖) :=
  (hasMoment_zero_iff w).mp (hasMoment_mono (Nat.zero_le _) hw)

theorem moment_phase_summable {w : (ι → ℤ) → ℂ} (hw : HasMoment 1 w) :
    Summable (fun n => ‖w n‖ * ‖phaseL n‖) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
    (hw.mul_left (2 * Real.pi * (Fintype.card ι : ℝ)))
  intro n
  have := phaseL_radius_bound n
  dsimp only [weight]
  simp only [pow_one]
  calc
    _ ≤ ‖w n‖ * ((2 * Real.pi * (Fintype.card ι : ℝ)) * (1 + radius n)) :=
      mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

theorem liftSeries_partial {w : (ι → ℤ) → ℂ} (hw : HasMoment 1 w) (x : ι → ℝ) (i : ι) :
    (fderiv ℝ (liftSeries w) x) (Pi.single i 1) = liftSeries (derivCoeff i w) x := by
  rw [liftSeries_fderiv _ (moment_summable hw) (moment_phase_summable hw), liftD_apply _ (moment_phase_summable hw)]
  unfold liftSeries
  apply tsum_congr
  intro n
  simp only [wave, derivCoeff]
  ring

end KKM.FourierRegularity
