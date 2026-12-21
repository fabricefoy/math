import FourierWienerAlgebra
import FourierReconstruction

open scoped BigOperators
open KKM.PeriodicWeighted
noncomputable section
namespace KKM.FourierRegularity
open KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem radius_nonneg (n : ι → ℤ) : 0 ≤ radius n := by
  unfold radius
  positivity

theorem radius_add_le (n k : ι → ℤ) : radius (n+k) ≤ radius n + radius k := by
  unfold radius
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro i _
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (Finset.le_sup (f := fun j => (n j).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ i)))

def weight (m : ℕ) (n : ι → ℤ) : ℝ := (1 + radius n)^m

theorem weight_one_le (m : ℕ) (n : ι → ℤ) : 1 ≤ weight m n := by
  unfold weight
  exact one_le_pow₀ (by linarith [radius_nonneg n])

theorem weight_zero (m : ℕ) : weight m (0 : ι → ℤ) = 1 := by
  simp [weight, radius_zero]

theorem weight_add_le (m : ℕ) (n k : ι → ℤ) : weight m (n+k) ≤ weight m n * weight m k := by
  unfold weight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by linarith [radius_nonneg (n+k)])
  nlinarith [radius_nonneg n, radius_nonneg k, radius_add_le n k,
    mul_nonneg (radius_nonneg n) (radius_nonneg k)]

/-- Summable weighted coefficients, with the polynomial radius weight. -/
def HasMoment (m : ℕ) (f : (ι → ℤ) → ℂ) : Prop :=
  Summable (fun n => ‖f n‖ * weight m n)

theorem hasMoment_mono {m k : ℕ} (hkm : k ≤ m) {f : (ι → ℤ) → ℂ}
    (hf : HasMoment m f) : HasMoment k f := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (by
    exact (zero_le_one.trans (weight_one_le _ _)))) _ hf
  intro n
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact pow_le_pow_right₀ (by linarith [radius_nonneg n]) hkm

theorem hasMoment_zero_iff (f : (ι → ℤ) → ℂ) :
    HasMoment 0 f ↔ Summable (fun n => ‖f n‖) := by
  simp [HasMoment, weight]

theorem hasMoment_add {m : ℕ} {f g : (ι → ℤ) → ℂ}
    (hf : HasMoment m f) (hg : HasMoment m g) : HasMoment m (fun n => f n + g n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (by
    exact zero_le_one.trans (weight_one_le _ _))) _ (hf.add hg)
  intro n
  simpa only [add_mul] using mul_le_mul_of_nonneg_right (norm_add_le _ _)
    (zero_le_one.trans (weight_one_le m n))

theorem hasMoment_single (m : ℕ) (n : ι → ℤ) (c : ℂ) :
    HasMoment m (Pi.single n c) := by
  classical
  apply (hasSum_single n (f := fun k => ‖(Pi.single n c : (ι → ℤ) → ℂ) k‖ * weight m k)
    (by intro k hk; simp [Pi.single_eq_of_ne hk])).summable

end KKM.FourierRegularity
