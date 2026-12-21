import KerrQuotientLineElement

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

noncomputable def a : ℝ := 1/2
noncomputable def gap : ℝ := 2 * (rPlus - 1)
noncomputable def rate : ℝ := (rPlus - 1) / boltQ
noncomputable def slope (z : ℝ) : ℝ := 2 * rPlus + z
noncomputable def Q (z : ℝ) : ℝ := boltQ + z * slope z
noncomputable def S0 (b : ℝ) : ℝ := boltQ + a*a*b
noncomputable def S (z b : ℝ) : ℝ := Q z + a*a*b

/-- Coefficients in the Cartesian normal plane.  The radial correction is
already divided by z, so none of these formulas has a removable singularity. -/
noncomputable def C (z b : ℝ) : ℝ :=
  4 * ((gap+z) * (S0 b)^2 + b*z*(a*a)*(slope z)^2) / (S z b * gap^2)
noncomputable def G (z b : ℝ) : ℝ :=
  4 * ((gap * slope z - S0 b) * (gap * S z b + (gap+z)*S0 b) -
    (gap+z)*b*(a*a)*(slope z)^2) / (S z b * gap^2 * (gap+z))
noncomputable def D (z b : ℝ) : ℝ :=
  -2*a*b*((gap+z)*S0 b + slope z*Q z) / (S z b * gap)
noncomputable def E (z b : ℝ) : ℝ :=
  (z*(gap+z)*(a*a)*b^2 + b*(Q z)^2) / S z b
noncomputable def F (z b : ℝ) : ℝ := S z b / b

theorem q_pos : 0 < boltQ := by rw [boltQ_eq]; linarith [rPlus_gt]
theorem gap_pos : 0 < gap := by unfold gap; linarith [rPlus_gt]
theorem rate_pos : 0 < rate := div_pos (sub_pos.mpr rPlus_gt) q_pos
theorem period_rate : period * rate = 2 * Real.pi := period_normalization

theorem S_split (z b : ℝ) : S z b = S0 b + z * slope z := by
  unfold S S0 Q
  ring

/-- Exact cancellation of the apparent polar singularity. -/
theorem radial_identity (z b : ℝ) (hs : S z b ≠ 0) (hh : gap + z ≠ 0) :
    C z b + z * G z b = 4 * S z b / (gap+z) := by
  unfold C G
  field_simp [hs, hh, gap_pos.ne']
  rw [S_split]
  unfold S0
  ring

theorem rate_eq : rate = gap / (2 * boltQ) := by
  unfold rate gap
  ring

/-- Determinant of the angular block after removing its polar factor. -/
theorem angular_identity (z b : ℝ) (hs : S z b ≠ 0) :
    C z b * E z b - z * (D z b)^2 = (gap+z)*b / rate^2 := by
  rw [rate_eq]
  unfold C E D
  field_simp [hs, gap_pos.ne', q_pos.ne']
  unfold S S0 Q
  ring

theorem S0_pos (b : ℝ) (hb : 0 < b) : 0 < S0 b :=
  add_pos_of_pos_of_nonneg q_pos (mul_nonneg (mul_self_nonneg _) hb.le)

theorem S_pos (z b : ℝ) (hz : 0 ≤ z) (hb : 0 < b) : 0 < S z b := by
  rw [S_split]
  exact add_pos_of_pos_of_nonneg (S0_pos b hb)
    (mul_nonneg hz (by unfold slope; linarith [rPlus_gt]))

theorem C_pos (z b : ℝ) (hz : 0 ≤ z) (hb : 0 < b) : 0 < C z b := by
  unfold C
  have hs := S_pos z b hz hb
  have hs0 := S0_pos b hb
  have hh : 0 < gap + z := add_pos_of_pos_of_nonneg gap_pos hz
  exact div_pos (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg (mul_pos hh (sq_pos_of_pos hs0))
      (mul_nonneg (mul_nonneg (mul_nonneg hb.le hz) (mul_self_nonneg a))
        (sq_nonneg _)))) (mul_pos hs (sq_pos_of_pos gap_pos))

theorem F_pos (z b : ℝ) (hz : 0 ≤ z) (hb : 0 < b) : 0 < F z b :=
  div_pos (S_pos z b hz hb) hb

theorem radial_pos (z b : ℝ) (hz : 0 ≤ z) (hb : 0 < b) : 0 < C z b + z * G z b := by
  have hs := S_pos z b hz hb
  have hh := add_pos_of_pos_of_nonneg gap_pos hz
  rw [radial_identity z b hs.ne' hh.ne']
  positivity

theorem angular_pos (z b : ℝ) (hz : 0 ≤ z) (hb : 0 < b) :
    0 < C z b * E z b - z * (D z b)^2 := by
  rw [angular_identity z b (S_pos z b hz hb).ne']
  exact div_pos (mul_pos (add_pos_of_pos_of_nonneg gap_pos hz) hb) (sq_pos_of_pos rate_pos)

theorem at_zero (b : ℝ) (hb : 0 < b) :
    C 0 b = 4 * S0 b / gap ∧ E 0 b = b * boltQ^2 / S0 b ∧ F 0 b = S0 b / b := by
  have hs : S0 b ≠ 0 := by
    unfold S0
    exact (add_pos_of_pos_of_nonneg q_pos (mul_nonneg (mul_self_nonneg _) hb.le)).ne'
  have hS : S 0 b = S0 b := by simp [S, S0, Q]
  unfold C E F
  rw [hS]
  constructor
  · field_simp [hs, gap_pos.ne']
    ring
  constructor <;> simp [Q]

#print axioms radial_identity
#print axioms angular_identity
#print axioms angular_pos
#print axioms radial_pos
#print axioms at_zero
end KKM.KerrBolt
