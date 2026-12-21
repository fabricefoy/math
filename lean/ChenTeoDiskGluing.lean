import ChenTeoPolarCells
import ChenTeoDiskTransitions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter
open scoped Topology ContDiff
open ChenTeo.CollapsedOrbit

namespace ChenTeo.DiskGluing
noncomputable section

def unit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
def unitInv (z : ℂ) : ℂ := (‖z‖ : ℂ) / z
def flip (d : ℝ) (z : ℂ) : ℂ := (Real.sqrt (d-‖z‖^2) : ℂ) * unit z

theorem unit_norm {z : ℂ} (hz : z ≠ 0) : ‖unit z‖ = 1 := by
  simp [unit, Complex.norm_real, norm_ne_zero_iff.mpr hz]

theorem unitInv_unit {z : ℂ} (hz : z ≠ 0) : unitInv z * unit z = 1 := by
  unfold unitInv unit
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  field_simp

theorem unit_unitInv {z : ℂ} (hz : z ≠ 0) : unit z * unitInv z = 1 := by
  rw [mul_comm, unitInv_unit hz]

theorem flip_norm {d : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ‖flip d z‖ = Real.sqrt (d-‖z‖^2) := by
  simp [flip, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), unit_norm hz]

theorem flip_ne_zero {d : ℝ} {z : ℂ} (hz : z ≠ 0) (hd : ‖z‖^2 < d) :
    flip d z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [flip_norm hz]
  exact (Real.sqrt_pos.2 (sub_pos.mpr hd)).ne'

theorem unit_scaled {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : z ≠ 0) :
    unit ((r : ℂ)*z) = unit z ∧ unitInv ((r : ℂ)*z) = unitInv z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  have hn : ‖(r : ℂ)*z‖ = r*‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · unfold unit
    rw [hn, Complex.ofReal_mul]
    field_simp [hr', hn']
    <;> ring
  · unfold unitInv
    rw [hn, Complex.ofReal_mul]
    field_simp [hr', hn', hz]
    <;> ring

theorem unit_flip {d : ℝ} {z : ℂ} (hz : z ≠ 0) (hd : ‖z‖^2 < d) :
    unit (flip d z) = unit z ∧ unitInv (flip d z) = unitInv z := by
  unfold flip
  have hr : 0 < Real.sqrt (d-‖z‖^2) := Real.sqrt_pos.2 (sub_pos.mpr hd)
  have hu : unit z ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm hz]; norm_num)
  have he : unit (unit z) = unit z ∧ unitInv (unit z) = unitInv z := by
    constructor
    · change unit z / (‖unit z‖ : ℂ) = _
      simp [unit_norm hz]
    · change (‖unit z‖ : ℂ) / unit z = _
      rw [unit_norm hz]
      unfold unitInv unit
      have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
      field_simp
  exact ⟨(unit_scaled hr hu).1.trans he.1, (unit_scaled hr hu).2.trans he.2⟩

theorem flip_flip {d : ℝ} {z : ℂ} (hz : z ≠ 0) (hd : ‖z‖^2 < d) :
    flip d (flip d z) = z := by
  have hf := Real.sq_sqrt (sub_nonneg.mpr hd.le)
  have hr : Real.sqrt (d - ‖flip d z‖^2) = ‖z‖ := by
    rw [flip_norm hz, hf]
    have he : d - (d-‖z‖^2) = ‖z‖^2 := by ring
    rw [he, Real.sqrt_sq (norm_nonneg _)]
  change (Real.sqrt (d-‖flip d z‖^2) : ℂ) * unit (flip d z) = z
  rw [hr, (unit_flip hz hd).1]
  unfold unit
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  field_simp

def leftRight (p : ℂ × ℂ) : ℂ × ℂ := (flip widthX p.1, unit p.1 * p.2)
def rightLeft (p : ℂ × ℂ) : ℂ × ℂ := (flip widthX p.1, unitInv p.1 * p.2)
def rightUpper (p : ℂ × ℂ) : ℂ × ℂ := (unitInv p.2 * p.1, flip widthY p.2)
def upperRight (p : ℂ × ℂ) : ℂ × ℂ := (unit p.2 * p.1, flip widthY p.2)

theorem rightLeft_leftRight (p : ℂ × ℂ) (hz : p.1 ≠ 0) (hd : ‖p.1‖^2 < widthX) :
    rightLeft (leftRight p) = p := by
  apply Prod.ext
  · exact flip_flip hz hd
  · change unitInv (flip widthX p.1) * (unit p.1*p.2) = p.2
    rw [(unit_flip hz hd).2, ← mul_assoc, unitInv_unit hz, one_mul]

theorem leftRight_rightLeft (p : ℂ × ℂ) (hz : p.1 ≠ 0) (hd : ‖p.1‖^2 < widthX) :
    leftRight (rightLeft p) = p := by
  apply Prod.ext
  · exact flip_flip hz hd
  · change unit (flip widthX p.1) * (unitInv p.1*p.2) = p.2
    rw [(unit_flip hz hd).1, ← mul_assoc, unit_unitInv hz, one_mul]

theorem upperRight_rightUpper (p : ℂ × ℂ) (hz : p.2 ≠ 0) (hd : ‖p.2‖^2 < widthY) :
    upperRight (rightUpper p) = p := by
  apply Prod.ext
  · change unit (flip widthY p.2) * (unitInv p.2*p.1) = p.1
    rw [(unit_flip hz hd).1, ← mul_assoc, unit_unitInv hz, one_mul]
  · exact flip_flip hz hd

theorem rightUpper_upperRight (p : ℂ × ℂ) (hz : p.2 ≠ 0) (hd : ‖p.2‖^2 < widthY) :
    rightUpper (upperRight p) = p := by
  apply Prod.ext
  · change unitInv (flip widthY p.2) * (unit p.2*p.1) = p.1
    rw [(unit_flip hz hd).2, ← mul_assoc, unitInv_unit hz, one_mul]
  · exact flip_flip hz hd

end
end ChenTeo.DiskGluing
