import InterpolationGainData

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open Set MeasureTheory
open scoped Interval
local notation "I₀" => Set.Icc (0:ℝ) 1

lemma avg_error {f : ℝ → ℝ} (hf : ContinuousOn f I₀)
    {t c K : ℝ} (ht : t ∈ I₀) (h : ∀ x ∈ I₀, |f x - c| ≤ K) :
    |(∫ x in (0:ℝ)..t, f x) - t*c| ≤ t*K := by
  have hI := (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hl := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (intervalIntegrable_const (c := c-K)) hI (fun x hx => by
      linarith [(abs_le.mp (h x ⟨hx.1,hx.2.trans ht.2⟩)).1])
  have hu := intervalIntegral.integral_mono_on (μ := volume) ht.1 hI
    (intervalIntegrable_const (c := c+K)) (fun x hx => by
      linarith [(abs_le.mp (h x ⟨hx.1,hx.2.trans ht.2⟩)).2])
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hl hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def mass (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

lemma cross_integral {f : ℝ → ℝ} (hf : ContinuousOn f I₀) {t : ℝ} (ht : t ∈ I₀) :
    mass f t - t*mass f 1 =
    ∫ y in t..1, ∫ x in (0:ℝ)..t, f x - f y := by
  have i := (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have j := (hf.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2
  simp_rw [intervalIntegral.integral_sub i intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (j.const_mul t),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul]
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  ring

theorem fraction_shift {f : ℝ → ℝ} (hf : ContinuousOn f I₀) {t d : ℝ} (ht : t ∈ I₀)
    (hlo : ∀ x ∈ I₀, 1/4 ≤ f x)
    (hvel : ∀ x ∈ I₀, ∀ y ∈ I₀, |f x-f y| ≤ 4*d) :
    0 < mass f 1 ∧ |mass f t / mass f 1-t| ≤ 16*((1-t)*t)*d := by
  have step : 1/4 ≤ mass f 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := (1:ℝ)/4)) (hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hlo
    simpa [mass] using h
  have hp : 0 < mass f 1 := by linarith
  have ht0 := ht.1
  have ht1 := ht.2
  refine ⟨hp,?_⟩
  rw [div_sub' hp.ne',mul_comm (mass f 1) t,abs_div,abs_of_pos hp,div_le_iff₀ hp,cross_integral hf ht]
  let H := fun y => ∫ x in (0:ℝ)..t, f x - f y
  have hh : ContinuousOn H (Icc t 1) := by
    have i := (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    unfold H
    simp_rw [intervalIntegral.integral_sub i intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact continuousOn_const.sub (continuousOn_const.mul (hf.mono (Icc_subset_Icc ht0 le_rfl)))
  have hm (y) (hy : y ∈ Icc t 1) : |H y| ≤ t*(4*d) := by
    unfold H
    have i := (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    rw [intervalIntegral.integral_sub i intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact avg_error hf ht (fun x hx => hvel x hx y ⟨ht0.trans hy.1,hy.2⟩)
  have hd : 0 ≤ d := by linarith [hvel t ht t ht, abs_nonneg (f t-f t)]
  have htau := mul_nonneg (sub_nonneg.mpr ht1) ht0
  have hnn := mul_nonneg htau hd
  apply le_trans (b := (1-t)*(t*(4*d)))
  · have lo := intervalIntegral.integral_mono_on (μ := volume) ht1
      (intervalIntegrable_const (c := -(t*(4*d)))) (hh.intervalIntegrable_of_Icc (μ := volume) ht1)
      (fun z hz => (abs_le.mp (hm z hz)).1)
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht1 (hh.intervalIntegrable_of_Icc (μ := volume) ht1)
      (intervalIntegrable_const (c := t*(4*d))) (fun z hz => (abs_le.mp (hm z hz)).2)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at lo hi
    exact abs_le.mpr ⟨by rw [mul_neg] at lo; exact lo,hi⟩
  linarith only [mul_le_mul_of_nonneg_left step hnn]

end Witness
end Excursion
