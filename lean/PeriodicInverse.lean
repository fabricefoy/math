import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

open BigOperators
namespace KKM.PeriodicInverse

variable {ι : Type*} [Fintype ι]

noncomputable def energy (n : ι → ℤ) : ℝ := ∑ i, (n i : ℝ)^2
noncomputable def symbol (n : ι → ℤ) : ℝ := -(4 * Real.pi^2) * energy n

theorem energy_ge_coord (n : ι → ℤ) (i : ι) : (n i : ℝ)^2 ≤ energy n := by
  classical
  exact Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)

theorem energy_one_le {n : ι → ℤ} (hn : n ≠ 0) : 1 ≤ energy n := by
  classical
  have hex : ∃ i, n i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := hex
  have h : (1 : ℝ) ≤ |(n i : ℝ)| := by
    exact_mod_cast Int.one_le_abs hi
  have hs : (1 : ℝ) ≤ (n i : ℝ)^2 := by
    nlinarith [sq_abs (n i : ℝ)]
  exact hs.trans (energy_ge_coord n i)

theorem symbol_ne_zero {n : ι → ℤ} (hn : n ≠ 0) : symbol n ≠ 0 := by
  have he : 0 < energy n := lt_of_lt_of_le (by norm_num) (energy_one_le hn)
  unfold symbol
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero))) he.ne'

noncomputable def inverseCoeff (n : ι → ℤ) (f β : ℂ) : ℂ :=
  (f - β) / (symbol n : ℂ)

theorem coefficient_inversion {n : ι → ℤ} (hn : n ≠ 0) (f β : ℂ) :
    (symbol n : ℂ) * inverseCoeff n f β + β = f := by
  have h : (symbol n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (symbol_ne_zero hn)
  unfold inverseCoeff
  field_simp

theorem multiplier_bound {n : ι → ℤ} (hn : n ≠ 0) :
    |(symbol n)⁻¹| ≤ (4 * Real.pi^2)⁻¹ := by
  have he := energy_one_le hn
  have hp : 0 < 4 * Real.pi^2 := by positivity
  have hs : |symbol n| = (4 * Real.pi^2) * energy n := by
    rw [symbol, abs_mul, abs_neg, abs_of_pos hp, abs_of_nonneg (by linarith : 0 ≤ energy n)]
  rw [abs_inv, hs]
  exact inv_anti₀ hp (by nlinarith)

theorem derivative_multiplier_bound {n : ι → ℤ} (hn : n ≠ 0) (i j : ι) :
    |(n i : ℝ) * (n j : ℝ) / symbol n| ≤ (4 * Real.pi^2)⁻¹ := by
  have hi := energy_ge_coord n i
  have hj := energy_ge_coord n j
  have he := energy_one_le hn
  have hp : 0 < 4 * Real.pi^2 := by positivity
  have hb : |(n i : ℝ) * (n j : ℝ)| ≤ energy n := by
    rw [abs_mul]
    nlinarith [sq_abs (n i : ℝ), sq_abs (n j : ℝ),
      sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|)]
  have hs : |symbol n| = (4 * Real.pi^2) * energy n := by
    rw [symbol, abs_mul, abs_neg, abs_of_pos hp, abs_of_nonneg (by linarith : 0 ≤ energy n)]
  rw [abs_div, hs]
  apply (div_le_iff₀ (mul_pos hp (by linarith))).mpr
  calc
    _ ≤ energy n := hb
    _ = _ := by field_simp

theorem first_multiplier_bound {n : ι → ℤ} (hn : n ≠ 0) (i : ι) :
    |(n i : ℝ) / symbol n| ≤ (4 * Real.pi^2)⁻¹ := by
  have he := energy_one_le hn
  have hi := energy_ge_coord n i
  have hp : 0 < 4 * Real.pi^2 := by positivity
  have hb : |(n i : ℝ)| ≤ energy n := by
    nlinarith [sq_abs (n i : ℝ), sq_nonneg (|(n i : ℝ)| - 1)]
  have hs : |symbol n| = (4 * Real.pi^2) * energy n := by
    rw [symbol, abs_mul, abs_neg, abs_of_pos hp, abs_of_nonneg (by linarith : 0 ≤ energy n)]
  rw [abs_div, hs]
  apply (div_le_iff₀ (mul_pos hp (by linarith))).mpr
  calc
    _ ≤ energy n := hb
    _ = _ := by field_simp

theorem zero_symbol : symbol (0 : ι → ℤ) = 0 := by
  simp [symbol, energy]

noncomputable def vCoeff (f β : (ι → ℤ) → ℂ) (n : ι → ℤ) : ℂ :=
  (symbol n : ℂ)⁻¹ * (f n - β n * f 0)

theorem vCoeff_zero (f β : (ι → ℤ) → ℂ) : vCoeff f β 0 = 0 := by
  simp [vCoeff, zero_symbol]

theorem vCoeff_inversion {n : ι → ℤ} (hn : n ≠ 0) (f β : (ι → ℤ) → ℂ) :
    (symbol n : ℂ) * vCoeff f β n + β n * f 0 = f n := by
  have h : (symbol n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (symbol_ne_zero hn)
  simp [vCoeff, h]

theorem vCoeff_norm_le (f β : (ι → ℤ) → ℂ) (n : ι → ℤ) :
    ‖vCoeff f β n‖ ≤ (4 * Real.pi^2)⁻¹ * (‖f n‖ + ‖β n‖ * ‖f 0‖) := by
  have hp : 0 ≤ (4 * Real.pi^2)⁻¹ := by positivity
  have hb : |(symbol n)⁻¹| ≤ (4 * Real.pi^2)⁻¹ := by
    by_cases hn : n = 0
    · simpa [hn, zero_symbol] using hp
    · exact multiplier_bound hn
  unfold vCoeff
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (4 * Real.pi^2)⁻¹ * ‖f n - β n * f 0‖ :=
      mul_le_mul_of_nonneg_right (by simpa only [abs_inv] using hb) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [norm_mul] using norm_sub_le (f n) (β n * f 0)) hp

theorem vCoeff_summable (f β : (ι → ℤ) → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    Summable (fun n => ‖vCoeff f β n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (vCoeff_norm_le f β)
  exact (hf.add (hb.mul_right ‖f 0‖)).mul_left _

noncomputable def evaluated (v : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) : ℂ :=
  ∑' n, v n * UnitAddTorus.mFourier n x

theorem character_norm (n : ι → ℤ) (x : UnitAddTorus ι) :
    ‖UnitAddTorus.mFourier n x‖ = 1 := by
  classical
  simp [UnitAddTorus.mFourier, fourier_apply, norm_prod, Circle.norm_coe]

theorem eval_summable (v : (ι → ℤ) → ℂ) (hv : Summable (fun n => ‖v n‖))
    (x : UnitAddTorus ι) : Summable (fun n => v n * UnitAddTorus.mFourier n x) := by
  apply Summable.of_norm
  simpa only [norm_mul, character_norm, mul_one] using hv

noncomputable def solution (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) (n : ι → ℤ) : ℂ :=
  vCoeff f β n + if n = 0 then f 0 - evaluated (vCoeff f β) x else 0

theorem solution_nonzero {n : ι → ℤ} (hn : n ≠ 0) (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) :
    solution f β x n = vCoeff f β n := by simp [solution, hn]

theorem solution_zero (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) :
    solution f β x 0 = f 0 - evaluated (vCoeff f β) x := by
  simp [solution, vCoeff_zero]

theorem solution_summable (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    Summable (fun n => ‖solution f β x n‖) := by
  classical
  have hv : Summable (vCoeff f β) := Summable.of_norm (vCoeff_summable f β hf hb)
  exact (hv.add (hasSum_ite_eq (0 : ι → ℤ) (f 0 - evaluated (vCoeff f β) x)).summable).norm

theorem solution_inversion {n : ι → ℤ} (hn : n ≠ 0) (f β : (ι → ℤ) → ℂ)
    (x : UnitAddTorus ι) :
    (symbol n : ℂ) * solution f β x n + β n * f 0 = f n := by
  rw [solution_nonzero hn]
  exact vCoeff_inversion hn f β

theorem solution_evaluated (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    evaluated (solution f β x) x = f 0 := by
  classical
  have hv := eval_summable (vCoeff f β) (vCoeff_summable f β hf hb) x
  let c := f 0 - evaluated (vCoeff f β) x
  have he (n : ι → ℤ) :
      solution f β x n * UnitAddTorus.mFourier n x =
        vCoeff f β n * UnitAddTorus.mFourier n x + (if n = 0 then c else 0) := by
    by_cases hn : n = 0
    · subst n
      simp [solution, vCoeff_zero, UnitAddTorus.mFourier_zero, c]
    · simp [solution, hn]
  unfold evaluated
  simp_rw [he]
  rw [hv.tsum_add (hasSum_ite_eq (0 : ι → ℤ) c).summable, tsum_ite_eq]
  change evaluated (vCoeff f β) x + (f 0 - evaluated (vCoeff f β) x) = f 0
  abel

theorem weighted_summable (a : (ι → ℤ) → ℝ) (C : ℝ)
    (ha : ∀ n, |a n / symbol n| ≤ C) (f β : (ι → ℤ) → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    Summable (fun n => ‖(a n : ℂ) * vCoeff f β n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (f := fun n => C * (‖f n‖ + ‖β n‖ * ‖f 0‖))
  · intro n
    have he : (a n : ℂ) * vCoeff f β n =
        ((a n / symbol n : ℝ) : ℂ) * (f n - β n * f 0) := by
      simp only [vCoeff, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [norm_mul] using norm_sub_le (f n) (β n * f 0))
        ((abs_nonneg _).trans (ha n)))
  · exact (hf.add (hb.mul_right _)).mul_left _

theorem first_summable (f β : (ι → ℤ) → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) (i : ι) :
    Summable (fun n => ‖(n i : ℂ) * vCoeff f β n‖) := by
  have h := weighted_summable (fun n => (n i : ℝ)) ((4 * Real.pi^2)⁻¹) (by
    intro n
    by_cases hn : n = 0
    · simp [hn, zero_symbol]
      positivity
    · exact first_multiplier_bound hn i) f β hf hb
  simpa only [Complex.ofReal_intCast] using h

theorem second_summable (f β : (ι → ℤ) → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) (i j : ι) :
    Summable (fun n => ‖((n i : ℂ) * (n j : ℂ)) * vCoeff f β n‖) := by
  have h := weighted_summable (fun n => (n i : ℝ) * (n j : ℝ))
    ((4 * Real.pi^2)⁻¹) (by
      intro n
      by_cases hn : n = 0
      · simp [hn, zero_symbol]
        positivity
      · exact derivative_multiplier_bound hn i j) f β hf hb
  simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using h

theorem solution_equation (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι)
    (hβ : β 0 = 1) (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖))
    (n : ι → ℤ) :
    (symbol n : ℂ) * solution f β x n + β n * evaluated (solution f β x) x = f n := by
  rw [solution_evaluated f β x hf hb]
  by_cases hn : n = 0
  · subst n
    simp [zero_symbol, hβ]
  · exact solution_inversion hn f β x

theorem solution_first_summable (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) (i : ι) :
    Summable (fun n => ‖(n i : ℂ) * solution f β x n‖) := by
  classical
  apply (first_summable f β hf hb i).congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [solution_nonzero hn]

theorem solution_second_summable (f β : (ι → ℤ) → ℂ) (x : UnitAddTorus ι)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) (i j : ι) :
    Summable (fun n => ‖((n i : ℂ) * (n j : ℂ)) * solution f β x n‖) := by
  classical
  apply (second_summable f β hf hb i j).congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [solution_nonzero hn]

end KKM.PeriodicInverse
#print axioms KKM.PeriodicInverse.coefficient_inversion
#print axioms KKM.PeriodicInverse.derivative_multiplier_bound
#print axioms KKM.PeriodicInverse.first_multiplier_bound
#print axioms KKM.PeriodicInverse.multiplier_bound
#print axioms KKM.PeriodicInverse.vCoeff_summable
#print axioms KKM.PeriodicInverse.second_summable
#print axioms KKM.PeriodicInverse.solution_evaluated
#print axioms KKM.PeriodicInverse.solution_equation
#print axioms KKM.PeriodicInverse.solution_second_summable
