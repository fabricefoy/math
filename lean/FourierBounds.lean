import RealVariableFourier

open scoped BigOperators
open KKM.PeriodicDecay KKM.PeriodicWeighted
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quantitative Fourier decay at any finite weight order. -/
theorem coefficient_majorant (f : UnitAddTorus ι → ℂ) (hf : Continuous f) (m : ℕ) (M : ℝ)
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f ∘ projection))
    (hM : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι + m) (f ∘ projection) x‖ ≤ M) :
    ∀ n : ι → ℤ, (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff f n‖ ≤
      max M ‖UnitAddTorus.mFourierCoeff f 0‖ * ∏ i, decay (n i) := by
  classical
  let C := max M ‖UnitAddTorus.mFourierCoeff f 0‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_right _ _)
  have hb (n : ι → ℤ) :
      (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff f n‖ ≤
        C * ∏ i, decay (n i) := by
    by_cases hn : n = 0
    · subst n
      simp [radius_zero, decay, C]
    obtain ⟨i, hi, him, hd⟩ := fourier_decay_requested f hf _ M hs hM n hn
    have hr := radius_eq n i him
    have ha : 1 ≤ |(n i : ℝ)| := by
      exact_mod_cast Int.one_le_abs hi
    have hp (j : ι) : 0 < (1 + |(n j : ℝ)|)^2 := by positivity
    have hprod : (∏ j, (1 + |(n j : ℝ)|)^2) ≤ (1 + |(n i : ℝ)|)^(2 * Fintype.card ι) := by
      calc
        _ ≤ ∏ _j : ι, (1 + |(n i : ℝ)|)^2 := by
          apply Finset.prod_le_prod
          · intro j _; positivity
          · intro j _; exact pow_le_pow_left₀ (by positivity) (by linarith [him j]) _
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    have hpow : (1 + |(n i : ℝ)|)^(2 * Fintype.card ι + m) ≤
        (2 * |(n i : ℝ)|)^(2 * Fintype.card ι + m) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hden : 0 < 2 ^ (2 * Fintype.card ι + m) * |(n i : ℝ)| ^ (2 * Fintype.card ι + m) := by
      positivity
    have hbound := (le_div_iff₀ hden).mp hd
    rw [← mul_pow] at hbound
    have hh : (1 + |(n i : ℝ)|)^m * ‖UnitAddTorus.mFourierCoeff f n‖ *
        (∏ j, (1 + |(n j : ℝ)|)^2) ≤ C := by
      calc
        _ ≤ (1 + |(n i : ℝ)|)^m * ‖UnitAddTorus.mFourierCoeff f n‖ *
            (1 + |(n i : ℝ)|)^(2 * Fintype.card ι) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ‖UnitAddTorus.mFourierCoeff f n‖ * (1 + |(n i : ℝ)|)^(2 * Fintype.card ι + m) := by
          rw [pow_add]; ring
        _ ≤ ‖UnitAddTorus.mFourierCoeff f n‖ * (2 * |(n i : ℝ)|)^(2 * Fintype.card ι + m) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ C := hbound.trans (le_max_left _ _)
    have hpp : 0 < ∏ j, (1 + |(n j : ℝ)|)^2 := Finset.prod_pos (fun j _ => hp j)
    rw [hr]
    have he : (∏ j, decay (n j)) = (∏ j, (1 + |(n j : ℝ)|)^2)⁻¹ := by
      simp only [decay, one_div, Finset.prod_inv_distrib]
    rw [he, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpp).mpr hh
  exact hb

end KKM.RealFourier
