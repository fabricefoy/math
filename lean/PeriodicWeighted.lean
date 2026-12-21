import PeriodicDecay
import Mathlib.Analysis.PSeries

open scoped BigOperators
open KKM.PeriodicDecay
noncomputable section
namespace KKM.PeriodicWeighted

def decay (z : ℤ) : ℝ := 1 / (1 + |(z : ℝ)|)^2

theorem decay_nonneg (z : ℤ) : 0 ≤ decay z := by unfold decay; positivity

theorem decay_summable : Summable decay := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hn : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)^2) := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  constructor <;> simpa [decay, abs_of_nonneg, abs_neg, add_comm] using hn

theorem product_summable (ι : Type*) [Fintype ι] :
    Summable (fun n : ι → ℤ => ∏ i, decay (n i)) := by
  classical
  revert ι
  refine Fintype.induction_empty_option
    (P := fun α _ => Summable (fun n : α → ℤ => ∏ i, decay (n i))) ?_ ?_ ?_
  · intro α β _ e ih
    letI : Fintype α := Fintype.ofEquiv β e.symm
    apply ((e.arrowCongr (Equiv.refl ℤ)).summable_iff).mp
    convert ih using 1
    funext n
    exact (e.prod_comp (fun j => decay ((e.arrowCongr (Equiv.refl ℤ) n) j))).symm.trans
      (by simp)
  · exact Summable.of_finite
  · intro α _ ih
    let e := (Equiv.piOptionEquivProd (β := fun _ : Option α => ℤ)).symm
    apply (e.summable_iff).mp
    have hp : Summable (fun p : ℤ × (α → ℤ) => decay p.1 * ∏ i, decay (p.2 i)) := by
      apply (summable_prod_of_nonneg (fun p => mul_nonneg (decay_nonneg _) (Finset.prod_nonneg
        (fun i _ => decay_nonneg _)))).mpr
      refine ⟨fun z => ih.mul_left (decay z), ?_⟩
      simp_rw [Summable.tsum_mul_left _ ih]
      exact decay_summable.mul_right _
    simpa [Function.comp_def, e, Fintype.prod_option] using hp

def radius {ι : Type*} [Fintype ι] (n : ι → ℤ) : ℝ :=
  (Finset.univ.sup (fun i => (n i).natAbs) : ℕ)

theorem coord_le_radius {ι : Type*} [Fintype ι] (n : ι → ℤ) (i : ι) :
    |(n i : ℝ)| ≤ radius n := by
  classical
  have h := Finset.le_sup (f := fun i => (n i).natAbs) (Finset.mem_univ i)
  have h' : ((n i).natAbs : ℝ) ≤ (Finset.univ.sup (fun i => (n i).natAbs) : ℕ) := by
    exact_mod_cast h
  simpa only [Int.cast_natAbs, Int.cast_abs] using h'

theorem radius_eq {ι : Type*} [Fintype ι] (n : ι → ℤ) (i : ι)
    (hi : ∀ j, |(n j : ℝ)| ≤ |(n i : ℝ)|) : radius n = |(n i : ℝ)| := by
  classical
  apply le_antisymm _ (coord_le_radius n i)
  unfold radius
  have hh : Finset.univ.sup (fun j => (n j).natAbs) ≤ (n i).natAbs := by
    apply Finset.sup_le
    intro j _
    have h' : ((n j).natAbs : ℝ) ≤ ((n i).natAbs : ℝ) := by
      simpa only [Int.cast_natAbs, Int.cast_abs] using hi j
    exact_mod_cast h'
  have hh' : ((Finset.univ.sup (fun j => (n j).natAbs) : ℕ) : ℝ) ≤ ((n i).natAbs : ℝ) := by
    exact_mod_cast hh
  simpa only [Int.cast_natAbs, Int.cast_abs] using hh'

theorem radius_zero {ι : Type*} [Fintype ι] : radius (0 : ι → ℤ) = 0 := by
  classical
  have h : Finset.univ.sup (fun i : ι => ((0 : ι → ℤ) i).natAbs) ≤ 0 :=
    Finset.sup_le (by simp)
  unfold radius
  exact_mod_cast Nat.eq_zero_of_le_zero h

theorem weighted_fourier_summable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : UnitAddTorus ι → ℂ) (hf : Continuous f) (M : ℝ)
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (f ∘ projection))
    (hM : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι + 2) (f ∘ projection) x‖ ≤ M) :
    Summable (fun n : ι → ℤ => (1 + radius n)^2 * ‖UnitAddTorus.mFourierCoeff f n‖) := by
  classical
  let C := max M ‖UnitAddTorus.mFourierCoeff f 0‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_right _ _)
  have hb (n : ι → ℤ) :
      (1 + radius n)^2 * ‖UnitAddTorus.mFourierCoeff f n‖ ≤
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
    have hpow : (1 + |(n i : ℝ)|)^(2 * Fintype.card ι + 2) ≤
        (2 * |(n i : ℝ)|)^(2 * Fintype.card ι + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hden : 0 < 2 ^ (2 * Fintype.card ι + 2) * |(n i : ℝ)| ^ (2 * Fintype.card ι + 2) := by
      positivity
    have hbound := (le_div_iff₀ hden).mp hd
    rw [← mul_pow] at hbound
    have hh : (1 + |(n i : ℝ)|)^2 * ‖UnitAddTorus.mFourierCoeff f n‖ *
        (∏ j, (1 + |(n j : ℝ)|)^2) ≤ C := by
      calc
        _ ≤ (1 + |(n i : ℝ)|)^2 * ‖UnitAddTorus.mFourierCoeff f n‖ *
            (1 + |(n i : ℝ)|)^(2 * Fintype.card ι) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ‖UnitAddTorus.mFourierCoeff f n‖ * (1 + |(n i : ℝ)|)^(2 * Fintype.card ι + 2) := by
          rw [pow_add]; ring
        _ ≤ ‖UnitAddTorus.mFourierCoeff f n‖ * (2 * |(n i : ℝ)|)^(2 * Fintype.card ι + 2) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ C := hbound.trans (le_max_left _ _)
    have hpp : 0 < ∏ j, (1 + |(n j : ℝ)|)^2 := Finset.prod_pos (fun j _ => hp j)
    rw [hr]
    have he : (∏ j, decay (n j)) = (∏ j, (1 + |(n j : ℝ)|)^2)⁻¹ := by
      simp only [decay, one_div, Finset.prod_inv_distrib]
    rw [he, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpp).mpr hh
  apply Summable.of_nonneg_of_le (fun n => by positivity) hb
  exact (product_summable ι).mul_left C

end KKM.PeriodicWeighted

#print axioms KKM.PeriodicWeighted.decay_summable
#print axioms KKM.PeriodicWeighted.product_summable
#print axioms KKM.PeriodicWeighted.radius_eq
#print axioms KKM.PeriodicWeighted.weighted_fourier_summable
