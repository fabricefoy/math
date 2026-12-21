import FourierPerturbation

open scoped BigOperators
open KKM.PeriodicInverse KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frequencyFactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem flatInverse_coeff (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) :
    (fun n => flatInverse β a f n) = solution (fun n => f n) (fun n => β n) a :=
  funext (flatInverse_apply β f a)

private theorem flatInverse_weights (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) :
    let w := fun n => flatInverse β a f n
    Summable (fun n => ‖w n‖ * ‖phaseL n‖) ∧
      Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2) := by
  dsimp only
  simp only [flatInverse_apply]
  exact series_weight_summable _ (solution_summable _ _ _ (summable_norm f) (summable_norm β))
    (solution_energy_summable _ _ _ (summable_norm f) (summable_norm β))

theorem flatInverse_first (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) (x : ι → ℝ) (i : ι) :
    (fderiv ℝ (liftSeries (fun n => flatInverse β a f n)) x) (Pi.single i 1) =
      frequencyFactor * valueCLM (torus x) (firstInverse β i f) := by
  let w := fun n => flatInverse β a f n
  have hw : Summable (fun n => ‖w n‖) := by
    dsimp [w]
    exact summable_norm (flatInverse β a f)
  obtain ⟨hd,hs⟩ := flatInverse_weights β f a
  rw [liftSeries_fderiv _ hw hd]
  rw [liftD_apply _ hd]
  change (∑' n, wave w n x * phaseL n (Pi.single i 1)) =
    frequencyFactor * evaluated (fun n => firstInverse β i f n) (torus x)
  unfold evaluated
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only
  rw [phaseL_single, firstInverse_apply β f a i n]
  simp only [wave, ← character_lift, frequencyFactor, w]
  ring

theorem flatInverse_second (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) (x : ι → ℝ) (i j : ι) :
    ((fderiv ℝ (fderiv ℝ (liftSeries (fun n => flatInverse β a f n))) x)
      (Pi.single i 1)) (Pi.single j 1) =
      frequencyFactor ^ 2 * valueCLM (torus x) (secondInverse β i j f) := by
  let w := fun n => flatInverse β a f n
  have hw : Summable (fun n => ‖w n‖) := summable_norm (flatInverse β a f)
  obtain ⟨hd,hs⟩ := flatInverse_weights β f a
  rw [liftSeries_fderiv _ hw hd, liftD_second_apply _ hd hs]
  change (∑' n, phaseL n (Pi.single j 1) * (wave w n x * phaseL n (Pi.single i 1))) =
    frequencyFactor ^ 2 * evaluated (fun n => secondInverse β i j f n) (torus x)
  unfold evaluated
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only
  rw [phaseL_single, phaseL_single, secondInverse_apply β f a i j n]
  simp only [wave, ← character_lift, frequencyFactor, w]
  ring

end KKM.RealFourier
