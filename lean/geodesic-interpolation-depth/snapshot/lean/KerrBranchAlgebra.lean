import StationaryFlowContact
import GibbonsHawkingChordAlgebra

/-! The branch contractions in an orthonormal Carter frame. The matrix used
here is the derivative of the two principal rank-one terms. -/

open scoped BigOperators Matrix

namespace KKM.KerrBranch

open Matrix
abbrev V := Fin 4 → ℝ
private theorem dot_coordinates (v w : V) :
    dotProduct v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 :=
  Fin.sum_univ_four _

def J (s : ℝ) (u : V) : V := ![u 1, -u 0, -s * u 3, s * u 2]

def normal (x y : ℝ) : V := ![y, x, x, y]
def crossAxis (x y : ℝ) : V := ![y, x, -x, -y]

noncomputable def lee (s R S z : ℝ) : V := ![0, R / z, s * S / z, 0]

theorem J_0 (s : ℝ) (u : V) : (J s u) 0 = u 1 := rfl
theorem J_1 (s : ℝ) (u : V) : (J s u) 1 = -u 0 := rfl
theorem J_2 (s : ℝ) (u : V) : (J s u) 2 = -s * u 3 := rfl
theorem J_3 (s : ℝ) (u : V) : (J s u) 3 = s * u 2 := rfl

theorem normal_0 (x y : ℝ) : (normal x y) 0 = y := rfl
theorem normal_1 (x y : ℝ) : (normal x y) 1 = x := rfl
theorem normal_2 (x y : ℝ) : (normal x y) 2 = x := rfl
theorem normal_3 (x y : ℝ) : (normal x y) 3 = y := rfl

theorem crossAxis_0 (x y : ℝ) : (crossAxis x y) 0 = y := rfl
theorem crossAxis_1 (x y : ℝ) : (crossAxis x y) 1 = x := rfl
theorem crossAxis_2 (x y : ℝ) : (crossAxis x y) 2 = -x := rfl
theorem crossAxis_3 (x y : ℝ) : (crossAxis x y) 3 = -y := rfl

private theorem lee_0 (s R S z : ℝ) : (lee s R S z) 0 = 0 := rfl
private theorem lee_1 (s R S z : ℝ) : (lee s R S z) 1 = R / z := rfl
private theorem lee_2 (s R S z : ℝ) : (lee s R S z) 2 = s * S / z := rfl
private theorem lee_3 (s R S z : ℝ) : (lee s R S z) 3 = 0 := rfl

private theorem stationary_0 (R S : ℝ) : ((![R, 0, 0, S] : V)) 0 = R := rfl
private theorem stationary_1 (R S : ℝ) : ((![R, 0, 0, S] : V)) 1 = 0 := rfl
private theorem stationary_2 (R S : ℝ) : ((![R, 0, 0, S] : V)) 2 = 0 := rfl
private theorem stationary_3 (R S : ℝ) : ((![R, 0, 0, S] : V)) 3 = S := rfl

/-- Conformal first derivative of the principal structure applied to a
parallel normal, written using the metric dual of d(log z). -/
def changeAxis (s : ℝ) (L U n : V) : V :=
  dotProduct L (J s n) • U - dotProduct U (J s n) • L - dotProduct L n • J s U + dotProduct U n • J s L

/-- Along a parallel frame, differentiate the scalar and two rank-one
projector terms in the normal Jacobi test. -/
def changeB (c d dc dd ds : ℝ) (Lp Lm U n : V) : V :=
  let rp := J 1 n
  let rm := J (-1) n
  let P := changeAxis 1 Lp U n
  let M := changeAxis (-1) Lm U n
  ds • U + (dc * dotProduct rp U) • rp + (dd * dotProduct rm U) • rm +
    c • (dotProduct rp U • P + dotProduct P U • rp) + d • (dotProduct rm U • M + dotProduct M U • rm)

set_option maxHeartbeats 1200000 in
/-- The two transverse components on the positive principal axis. -/
theorem axis_plus_components (x y c d dc dd ds R S zp zm : ℝ)
    (h : 2 * (x ^ 2 + y ^ 2) = 1) :
    let n := normal x y
    let F := changeB c d dc dd ds (lee 1 R S zp) (lee (-1) R S zm) (J 1 n) n
    dotProduct (J (-1) n) F =
      (c * ((R - S) / zp) - d * ((R + S) / zm)) * y ∧
      dotProduct (crossAxis x y) F = -c * ((R - S) / zp) * x := by
  dsimp only
  constructor
  · calc
      _ = (c * ((R - S) / zp) - d * ((R + S) / zm)) * y * (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
        simp only [changeB, changeAxis, dotProduct_add, dotProduct_sub, dotProduct_smul,
          add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        simp only [dot_coordinates, J_0, J_1, J_2, J_3, normal_0, normal_1, normal_2, normal_3,
          crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3, lee_0, lee_1, lee_2, lee_3,
          div_eq_mul_inv]
        ring
      _ = _ := by rw [h, one_pow, mul_one]
  · calc
      _ = -c * ((R - S) / zp) * x * (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
        simp only [changeB, changeAxis, dotProduct_add, dotProduct_sub, dotProduct_smul,
          add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        simp only [dot_coordinates, J_0, J_1, J_2, J_3, normal_0, normal_1, normal_2, normal_3,
          crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3, lee_0, lee_1, lee_2, lee_3,
          div_eq_mul_inv]
        ring
      _ = _ := by rw [h, one_pow, mul_one]

set_option maxHeartbeats 1200000 in
/-- The two transverse components on the negative principal axis. -/
theorem axis_minus_components (x y c d dc dd ds R S zp zm : ℝ)
    (h : 2 * (x ^ 2 + y ^ 2) = 1) :
    let n := normal x y
    let F := changeB c d dc dd ds (lee 1 R S zp) (lee (-1) R S zm) (J (-1) n) n
    dotProduct (J 1 n) F =
      (-c * ((R + S) / zp) + d * ((R - S) / zm)) * y ∧
      dotProduct (crossAxis x y) F = -d * ((R + S) / zm) * x := by
  dsimp only
  constructor
  · calc
      _ = (-c * ((R + S) / zp) + d * ((R - S) / zm)) * y * (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
        simp only [changeB, changeAxis, dotProduct_add, dotProduct_sub, dotProduct_smul,
          add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        simp only [dot_coordinates, J_0, J_1, J_2, J_3, normal_0, normal_1, normal_2, normal_3,
          crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3, lee_0, lee_1, lee_2, lee_3,
          div_eq_mul_inv]
        ring
      _ = _ := by rw [h, one_pow, mul_one]
  · calc
      _ = -d * ((R + S) / zm) * x * (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
        simp only [changeB, changeAxis, dotProduct_add, dotProduct_sub, dotProduct_smul,
          add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        simp only [dot_coordinates, J_0, J_1, J_2, J_3, normal_0, normal_1, normal_2, normal_3,
          crossAxis_0, crossAxis_1, crossAxis_2, crossAxis_3, lee_0, lee_1, lee_2, lee_3,
          div_eq_mul_inv]
        ring
      _ = _ := by rw [h, one_pow, mul_one]

/-- The positive chiral gap and negative signed gap in the other block
exclude either axis as soon as the two computed component identities hold. -/
theorem axis_tests (x y c d R S zp zm : ℝ)
    (h : 2 * (x ^ 2 + y ^ 2) = 1) (hc : 0 < c) (hd : d < 0)
    (hRS : S < R) (hS : 0 < S) (hp : 0 < zp) (hm : 0 < zm) :
    (((c * ((R - S) / zp) - d * ((R + S) / zm)) * y ≠ 0) ∨
      (-c * ((R - S) / zp) * x ≠ 0)) ∧
    (((-c * ((R + S) / zp) + d * ((R - S) / zm)) * y ≠ 0) ∨
      (-d * ((R + S) / zm) * x ≠ 0)) := by
  have hR : 0 < R := hS.trans hRS
  have hp₁ := div_pos (sub_pos.mpr hRS) hp
  have hp₂ := div_pos (add_pos hR hS) hp
  have hm₁ := div_pos (sub_pos.mpr hRS) hm
  have hm₂ := div_pos (add_pos hR hS) hm
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by intro hy; simp [hx, hy] at h
    have h₁ := sub_pos.mpr ((mul_neg_of_neg_of_pos hd hm₂).trans (mul_pos hc hp₁))
    have h₂ := add_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hp₂) (mul_neg_of_neg_of_pos hd hm₁)
    exact ⟨Or.inl (mul_ne_zero h₁.ne' hy), Or.inl (mul_ne_zero h₂.ne hy)⟩
  · exact ⟨Or.inr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') hp₁.ne') hx),
      Or.inr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd.ne) hm₂.ne') hx)⟩

/-- On the common perpendicular of the two principal axes, the two
coefficients of the derivative are multiples of the stationary pairing. -/
theorem third_coefficients_zero_iff (c d zp zm h : ℝ)
    (hc : c ≠ 0) (hP : zp ≠ 0) :
    (-c * h / zp = 0 ∧ -d * h / zm = 0) ↔ h = 0 := by
  constructor
  · intro hs
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hs.1).resolve_right hP)).resolve_left (neg_ne_zero.mpr hc)
  · rintro rfl
    simp

private theorem J_skew_self (s : ℝ) (U : V) : dotProduct U (J s U) = 0 := by
  simp only [dot_coordinates, J_0, J_1, J_2, J_3]
  ring

private theorem lee_stationary (s R S z : ℝ) (n : V) (hs : s ^ 2 = 1) :
    dotProduct (lee s R S z) (J s n) = -dotProduct (![R, 0, 0, S] : V) n / z := by
  simp only [dot_coordinates, J_0, J_1, J_2, J_3, lee_0, lee_1, lee_2, lee_3,
    stationary_0, stationary_1, stationary_2, stationary_3, div_eq_mul_inv]
  linear_combination -S * z⁻¹ * n 3 * hs

/-- On the common perpendicular of the axes the whole derivative, up to
the scalar term, is given by the two stationary-pairing coefficients. -/
theorem third_components (c d dc dd ds R S zp zm : ℝ) (n U : V)
    (hn : dotProduct U n = 0) (hu : dotProduct U U = 1)
    (hp : dotProduct U (J 1 n) = 0) (hm : dotProduct U (J (-1) n) = 0) :
    let h := dotProduct (![R, 0, 0, S] : V) n
    changeB c d dc dd ds (lee 1 R S zp) (lee (-1) R S zm) U n =
      ds • U + (-c * h / zp) • J 1 n + (-d * h / zm) • J (-1) n := by
  have hdot (s : ℝ) (L : V) (hs : dotProduct U (J s n) = 0) :
      dotProduct (changeAxis s L U n) U = dotProduct L (J s n) := by
    rw [changeAxis, hn, hs, zero_smul, zero_smul, sub_zero, add_zero]
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct]
    have hsk : dotProduct (J s U) U = 0 := (dotProduct_comm _ _).trans (J_skew_self s U)
    rw [hsk, hu]
    simp [smul_eq_mul]
  have hplus := hdot 1 (lee 1 R S zp) hp
  have hminus := hdot (-1) (lee (-1) R S zm) hm
  dsimp only
  simp only [changeB, dotProduct_comm (J 1 n), dotProduct_comm (J (-1) n), hp, hm, mul_zero,
    zero_smul, zero_add, hplus, hminus, lee_stationary 1 R S zp n (by norm_num),
    lee_stationary (-1) R S zm n (by norm_num), smul_smul,
    div_eq_mul_inv, neg_mul, mul_neg, mul_assoc, add_zero]

/-- At the Kerr test parameters, the derivative test excludes both
principal-axis directions for all balanced unit normals. -/
theorem testPoint_axis_exclusions (x y dc dd ds : ℝ)
    (h : 2 * (x ^ 2 + y ^ 2) = 1) :
    let n := normal x y
    let R := Real.sqrt (124 / 255)
    let S := Real.sqrt (3 / 255)
    let zp : ℝ := 15 / 4
    let zm : ℝ := 17 / 4
    let c := 3 / zp ^ 3
    let d := -(3 / zm ^ 3)
    let Fp := changeB c d dc dd ds (lee 1 R S zp) (lee (-1) R S zm) (J 1 n) n
    let Fm := changeB c d dc dd ds (lee 1 R S zp) (lee (-1) R S zm) (J (-1) n) n
    (dotProduct (J (-1) n) Fp ≠ 0 ∨ dotProduct (crossAxis x y) Fp ≠ 0) ∧
      (dotProduct (J 1 n) Fm ≠ 0 ∨ dotProduct (crossAxis x y) Fm ≠ 0) := by
  dsimp only
  obtain ⟨hp, hpb⟩ := axis_plus_components x y (3 / (15 / 4) ^ 3)
    (-(3 / (17 / 4) ^ 3)) dc dd ds (Real.sqrt (124 / 255)) (Real.sqrt (3 / 255)) _ _ h
  obtain ⟨hm, hmb⟩ := axis_minus_components x y (3 / (15 / 4) ^ 3)
    (-(3 / (17 / 4) ^ 3)) dc dd ds (Real.sqrt (124 / 255)) (Real.sqrt (3 / 255)) _ _ h
  rw [hp, hpb, hm, hmb]
  exact axis_tests x y _ _ _ _ _ _ h (by norm_num) (by norm_num)
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (Real.sqrt_pos.2 (by norm_num))
    (by norm_num) (by norm_num)

/-- On the third branch, the two transverse tests vanish exactly when
the stationary pairing vanishes, provided the axes are independent. -/
theorem third_branch_stationary_iff (c d dc dd ds R S zp zm : ℝ) (n U : V)
    (hn : dotProduct U n = 0) (hu : dotProduct U U = 1)
    (hp : dotProduct U (J 1 n) = 0) (hm : dotProduct U (J (-1) n) = 0)
    (hpUnit : dotProduct (J 1 n) (J 1 n) = 1)
    (hmUnit : dotProduct (J (-1) n) (J (-1) n) = 1)
    (hIndependent : dotProduct (J 1 n) (J (-1) n) ^ 2 < 1)
    (hc : c ≠ 0) (hz : zp ≠ 0) :
    let F := changeB c d dc dd ds (lee 1 R S zp) (lee (-1) R S zm) U n
    (dotProduct (J 1 n) F = 0 ∧ dotProduct (J (-1) n) F = 0) ↔
      dotProduct (![R, 0, 0, S] : V) n = 0 := by
  dsimp only
  rw [third_components c d dc dd ds R S zp zm n U hn hu hp hm]
  simp only [dotProduct_add, dotProduct_smul, dotProduct_comm (J 1 n) U,
    dotProduct_comm (J (-1) n) U, hp, hm, hpUnit, hmUnit,
    dotProduct_comm (J (-1) n) (J 1 n), smul_eq_mul, mul_one, mul_zero, zero_add]
  set t := dotProduct (J 1 n) (J (-1) n)
  set h := dotProduct (![R, 0, 0, S] : V) n
  constructor
  · rintro ⟨h₁, h₂⟩
    have hdet : (1 - t ^ 2) * (-c * h / zp) = 0 := by
      linear_combination h₁ - t * h₂
    have hcoef : -c * h / zp = 0 :=
      (mul_eq_zero.mp hdet).resolve_left (sub_pos.mpr hIndependent).ne'
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hcoef).resolve_right hz)).resolve_left
      (neg_ne_zero.mpr hc)
  · intro hh
    simp [hh]

end KKM.KerrBranch

#print axioms KKM.KerrBranch.testPoint_axis_exclusions
#print axioms KKM.KerrBranch.third_branch_stationary_iff
