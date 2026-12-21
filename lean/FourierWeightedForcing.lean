import FourierCoefficientContinuity
import VariableFourier

open scoped Topology BigOperators ContDiff
open Filter
open KKM.PeriodicWeighted KKM.PeriodicInverse KKM.PeriodicLift

noncomputable section
namespace KKM.RealFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def weight (n : ι → ℤ) : ℝ := (1 + radius n)^2
omit [DecidableEq ι] in
private theorem weight_ge_one (n : ι → ℤ) : 1 ≤ weight n := by
  have h : 0 ≤ radius n := by unfold radius; positivity
  dsimp [weight]
  nlinarith [sq_nonneg (radius n)]

omit [DecidableEq ι] in
private theorem energy_le_weight (n : ι → ℤ) :
    energy n ≤ (Fintype.card ι : ℝ) * weight n := by
  have h (i : ι) : (n i : ℝ)^2 ≤ weight n := by
    have h' := coord_le_radius n i
    have h₁ : 0 ≤ radius n := (abs_nonneg _).trans h'
    have h₂ := mul_le_mul h' h' (abs_nonneg _) h₁
    rw [← sq_abs (n i : ℝ)]
    dsimp [weight]
    nlinarith
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [Finset.sum_const])

private theorem weightInv_bound (n : ι → ℤ) :
    ‖((weight n)⁻¹ : ℝ)‖ ≤ 1 := by
  have hw : 0 < weight n := lt_of_lt_of_le zero_lt_one (weight_ge_one n)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw.le)]
  exact inv_le_one_of_one_le₀ (weight_ge_one n)

/-- Remove the quadratic frequency weight from an ℓ¹ coefficient array. -/
def unweightTwo : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  diagonalCLM (fun n => ((weight n)⁻¹ : ℝ)) 1 zero_le_one (fun n => by
    rw [Complex.norm_real]
    exact weightInv_bound n)

private theorem symbolDivWeight_bound (n : ι → ℤ) :
    ‖(symbol n / weight n : ℝ)‖ ≤ (4 * Real.pi^2) * (Fintype.card ι : ℝ) := by
  have hw : 0 < weight n := lt_of_lt_of_le zero_lt_one (weight_ge_one n)
  have he : 0 ≤ energy n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hw, symbol, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi^2), abs_of_nonneg he]
  apply (div_le_iff₀ hw).mpr
  have h := mul_le_mul_of_nonneg_left (energy_le_weight n)
    (show 0 ≤ 4 * Real.pi^2 by positivity)
  nlinarith only [h]

/-- The Laplacian on coefficients already multiplied by the quadratic weight.-/
def laplaceTwo : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  diagonalCLM (fun n => (symbol n / weight n : ℝ))
    ((4 * Real.pi^2) * (Fintype.card ι : ℝ)) (by positivity)
    (fun n => by rw [Complex.norm_real]; exact symbolDivWeight_bound n)

@[simp] theorem unweightTwo_apply (u : Coeff (ι → ℤ)) (n) :
    unweightTwo u n = ((weight n)⁻¹ : ℝ) • u n := rfl

theorem laplaceTwo_apply (u : Coeff (ι → ℤ)) (n) :
    laplaceTwo u n = (symbol n : ℂ) * unweightTwo u n := by
  change ((symbol n / weight n : ℝ) : ℂ) * u n = _
  rw [unweightTwo_apply]
  simp [Complex.real_smul, div_eq_mul_inv, mul_assoc]

/-- Apply Δ plus constant extension of evaluation at the anchor. -/
def anchoredTwo (a : UnitAddTorus ι) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  laplaceTwo + singleZero.comp ((valueCLM a).comp unweightTwo)

private theorem eq_of_nonzero_of_value (a : UnitAddTorus ι) (u v : Coeff (ι → ℤ))
    (hn : ∀ n, n ≠ 0 → u n = v n) (ha : valueCLM a u = valueCLM a v) : u = v := by
  have hsingle : u - v = singleZero ((u - v) 0) := by
    ext n
    by_cases h : n = 0
    · simp [h, singleZero, lp.single_apply]
    · simp [singleZero, lp.single_apply, h, hn n h]
  have hzero : valueCLM a (u - v) = 0 := by rw [map_sub, ha, sub_self]
  rw [hsingle] at hzero
  change valueCLM a (lp.single 1 0 ((u - v) 0)) = 0 at hzero
  rw [value_single] at hzero
  have hz : (u - v) 0 = 0 := by
    simpa [UnitAddTorus.mFourier_zero] using hzero
  exact sub_eq_zero.mp (by rw [hsingle, hz, map_zero])

/-- The anchored flat inverse recovers all coefficients of the supplied
twice-weighted solution, including the constant via evaluation. -/
theorem flatInverse_anchoredTwo (a : ι → ℝ) (u : Coeff (ι → ℤ)) :
    flatInverse (singleZero 1) (torus a) (anchoredTwo (torus a) u) = unweightTwo u := by
  let z := torus a
  let f := anchoredTwo z u
  have hf0 : f 0 = valueCLM z (unweightTwo u) := by
    change laplaceTwo u 0 + singleZero (valueCLM z (unweightTwo u)) 0 = _
    simp [laplaceTwo_apply, zero_symbol, singleZero, lp.single_apply]
  apply eq_of_nonzero_of_value z
  · intro n hn
    have hfn : f n = (symbol n : ℂ) * unweightTwo u n := by
      change laplaceTwo u n + singleZero (valueCLM z (unweightTwo u)) n = _
      simp [laplaceTwo_apply, singleZero, lp.single_apply, hn]
    change flatInverse (singleZero 1) z f n = unweightTwo u n
    rw [flatInverse_apply]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (symbol_ne_zero hn))
    have h := solution_inversion hn (fun n => f n) (fun n => singleZero 1 n) z
    have hzero : (singleZero (ι := ι) 1) n = 0 := by simp [singleZero, lp.single_apply, hn]
    simpa only [hzero, zero_mul, add_zero, hfn] using h
  · change valueCLM (torus a) (flatInverse (singleZero 1) (torus a) f) = _
    rw [← liftSeries_eq_value, flatInverse_at_anchor, hf0]

private theorem energy_summable_unweight (u : Coeff (ι → ℤ)) :
    Summable (fun n => energy n * ‖unweightTwo u n‖) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _))
    (f := fun n => (Fintype.card ι : ℝ) * ‖u n‖)
  · intro n
    have hw : 0 < weight n := lt_of_lt_of_le zero_lt_one (weight_ge_one n)
    rw [unweightTwo_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw.le),
      ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr (energy_le_weight n)) (norm_nonneg _)
  · exact (summable_norm u).mul_left _

/-- Position-space evaluation of the coefficient operator is the actual trace
of the second differential plus the constant anchor value. -/
theorem anchoredTwo_value (a x : ι → ℝ) (u : Coeff (ι → ℤ)) :
    valueCLM (torus x) (anchoredTwo (torus a) u) =
      laplacian (fun n => unweightTwo u n) x + valueCLM (torus a) (unweightTwo u) := by
  let w := fun n => unweightTwo u n
  have hw : Summable (fun n => ‖w n‖) := summable_norm (unweightTwo u)
  obtain ⟨hd, hs⟩ := series_weight_summable w hw (energy_summable_unweight u)
  have hl : valueCLM (torus x) (laplaceTwo u) = laplacian w x := by
    rw [laplacian_series w hw hd hs, ← liftSeries_eq_value]
    unfold liftSeries
    apply tsum_congr
    intro n
    simp only [wave, laplaceTwo_apply, w, mul_assoc]
  change valueCLM (torus x) (laplaceTwo u + singleZero (valueCLM (torus a) (unweightTwo u))) = _
  rw [map_add, hl]
  congr 1
  change valueCLM (torus x) (lp.single 1 0 (valueCLM (torus a) (unweightTwo u))) = _
  rw [value_single]
  simp [UnitAddTorus.mFourier_zero]

theorem unweightTwo_weightedCoefficients_apply (f : C(UnitAddTorus ι, ℂ)) hf (n) :
    unweightTwo (weightedCoefficients 2 f hf) n = UnitAddTorus.mFourierCoeff f n := by
  rw [unweightTwo_apply, weightedCoefficients_apply]
  change (weight n)⁻¹ • (weight n • UnitAddTorus.mFourierCoeff f n) = _
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (weight_ge_one n))), one_smul]

theorem value_unweightTwo_weightedCoefficients (f : C(UnitAddTorus ι, ℂ)) hf (z : UnitAddTorus ι) :
    valueCLM z (unweightTwo (weightedCoefficients 2 f hf)) = f z := by
  have hs := summable_norm (unweightTwo (weightedCoefficients 2 f hf))
  simp only [unweightTwo_weightedCoefficients_apply] at hs
  rw [valueCLM_apply]
  unfold evaluated
  simp only [unweightTwo_weightedCoefficients_apply]
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (Summable.of_norm hs) z).tsum_eq

end KKM.RealFourier
