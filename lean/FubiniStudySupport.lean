import HullStageDescent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic

/-!
Finite-coordinate checks for the Fubini–Study signed support argument.
The horizontal lift and the two supporting covectors come from the classical
Hopf-quotient and tangent-cone transport arguments in the manuscript.
-/

open Set
open scoped unitInterval

namespace KKM.FubiniStudySupport

/-- The imaginary part of horizontal orthogonality and the difference of
the two support pairings force the zeroth lift coordinate to be real.
The differential support then makes the first spatial coordinate imaginary. -/
theorem tangent_coordinates {c s α imV₀ imVW reV₁ : ℝ}
    (hc : c ≠ 0) (hc₁ : c ≠ 1) (hα : α ≠ 0) (hunit : c ^ 2 + s ^ 2 = 1)
    (horiz : c * imV₀ + s * imVW = 0)
    (support : reV₁ + (α * s / c) * imV₀ = 0)
    (diff : α * (1 - 1 / c) * (-s * imV₀ + c * imVW) = 0) :
    imV₀ = 0 ∧ reV₁ = 0 := by
  have hfactor : 1 - 1 / c ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have he := (div_eq_iff hc).mp h.symm
    rw [one_mul] at he
    exact hc₁ he.symm
  have hrot := (mul_eq_zero.mp diff).resolve_left (mul_ne_zero hα hfactor)
  have him : imV₀ = 0 := by
    calc
      imV₀ = (c ^ 2 + s ^ 2) * imV₀ := by rw [hunit, one_mul]
      _ = c * (c * imV₀ + s * imVW) - s * (-s * imV₀ + c * imVW) := by ring
      _ = 0 := by rw [horiz, hrot]; ring
  exact ⟨him, by simpa only [him, mul_zero, add_zero] using support⟩

/-- The real zeroth coordinate of a horizontal great-circle lift stays
positive under a uniform angular bound, including at both endpoints. -/
theorem chord_denominator_pos {T t v : ℝ} (hT : 0 ≤ T)
    (hv : |v| ≤ Real.sin T) (hsmall : T + |t| < Real.pi / 2) :
    0 < Real.cos T * Real.cos t + v * Real.sin t := by
  have hsin : |Real.sin t| = Real.sin |t| := by
    have hu : |t| ≤ Real.pi := by linarith [Real.pi_pos]
    have hnon := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg t) hu
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hnon ⊢
      exact abs_of_nonneg hnon
    · rw [abs_of_nonpos ht, Real.sin_neg] at hnon ⊢
      exact abs_of_nonpos (by linarith)
  have hv' : -(Real.sin T * Real.sin |t|) ≤ v * Real.sin t := by
    have h := mul_le_mul_of_nonneg_right hv (abs_nonneg (Real.sin t))
    rw [hsin] at h
    have ha := neg_abs_le (v * Real.sin t)
    rw [abs_mul, hsin] at ha
    linarith only [ha, h]
  have hcos : Real.cos |t| = Real.cos t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, Real.cos_neg]
  calc
    0 < Real.cos (T + |t|) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg t], hsmall⟩
    _ = Real.cos T * Real.cos t - Real.sin T * Real.sin |t| := by rw [Real.cos_add, hcos]
    _ ≤ Real.cos T * Real.cos t + v * Real.sin t := by linarith only [hv']

/-- One endpoint inherits the strict sign at the tight contact.
Multiplication by a sign allows one statement for both choices of side. -/
theorem endpoint_inherits_sign {l r Dₗ Dᵣ y v sgn : ℝ}
    (hl : -(Real.pi / 2) < l) (hl₀ : l < 0) (hr₀ : 0 < r) (hr : r < Real.pi / 2)
    (hDₗ : 0 < Dₗ) (hDᵣ : 0 < Dᵣ) (hy : 0 < sgn * y) :
    0 < sgn * ((y * Real.cos l + v * Real.sin l) / Dₗ) ∨
      0 < sgn * ((y * Real.cos r + v * Real.sin r) / Dᵣ) := by
  have hcl := Real.cos_pos_of_mem_Ioo ⟨hl, hl₀.trans Real.pi_div_two_pos⟩
  have hcr := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hr⟩
  have hsl : Real.sin l < 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := -l) (by linarith) (by linarith [Real.pi_pos])
    rwa [Real.sin_neg, neg_pos] at hs
  have hsr := Real.sin_pos_of_pos_of_lt_pi hr₀ (by linarith [Real.pi_pos])
  rcases le_total 0 (sgn * v) with hsgn | hsgn
  · right
    rw [← mul_div_assoc]
    apply div_pos _ hDᵣ
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_pos_of_pos_of_nonneg (mul_pos hy hcr) (mul_nonneg hsgn hsr.le)
  · left
    rw [← mul_div_assoc]
    apply div_pos _ hDₗ
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_pos_of_pos_of_nonneg (mul_pos hy hcl) (mul_nonneg_of_nonpos_of_nonpos hsgn hsl.le)

/-- Project the first two coordinates of the horizontal lift. For the
whole parameter interval the denominator is real and positive, and the
first affine coordinate is tight. One endpoint inherits the contact sign. -/
theorem project_lifted_chord_positive_denominator {T l r α : ℝ} {v₀ v₁ : ℂ}
    (hT : 0 < T) (hl : l < 0) (hr : 0 < r)
    (hTp : T < Real.pi / 2) (hlp : -(Real.pi / 2) < l) (hrp : r < Real.pi / 2)
    (hreal : v₀.im = 0) (himag : v₁.re = 0)
    (hp : ∀ t ∈ Icc l r, 0 < Real.cos T * Real.cos t + v₀.re * Real.sin t)
    {sgn : ℝ} (hsign : 0 < sgn * α) :
    let D := fun t : ℝ => (Real.cos T : ℂ) * Real.cos t + v₀ * Real.sin t
    let f := fun t : ℝ =>
      (((Real.sin T * α : ℝ) : ℂ) * Complex.I * Real.cos t + v₁ * Real.sin t) / D t
    (∀ t ∈ Icc l r, (D t).im = 0 ∧ 0 < (D t).re ∧ (f t).re = 0) ∧
      (0 < sgn * (f l).im ∨ 0 < sgn * (f r).im) := by
  dsimp only
  let d (t : ℝ) := Real.cos T * Real.cos t + v₀.re * Real.sin t
  have hd (t : ℝ) : (Real.cos T : ℂ) * Real.cos t + v₀ * Real.sin t = (d t : ℂ) := by
    apply Complex.ext <;> simp [d, hreal, Complex.mul_re, Complex.mul_im]
  have hf (t : ℝ) :
      (((Real.sin T * α : ℝ) : ℂ) * Complex.I * Real.cos t + v₁ * Real.sin t) / d t =
        ⟨0, (Real.sin T * α * Real.cos t + v₁.im * Real.sin t) / d t⟩ := by
    apply Complex.ext <;>
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.zero_re, himag, mul_zero, zero_mul, sub_zero, zero_add,
        add_zero, mul_one, one_mul, zero_div]
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hd, hf]
    exact ⟨rfl, hp t ht, rfl⟩
  · rw [hd, hd, hf, hf]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hT (by linarith [Real.pi_pos])
    have hsgn : 0 < sgn * (Real.sin T * α) := by
      rw [show sgn * (Real.sin T * α) = Real.sin T * (sgn * α) by ring]
      exact mul_pos hsin hsign
    exact endpoint_inherits_sign hlp hl hr hrp
      (hp l ⟨le_rfl, hl.le.trans hr.le⟩) (hp r ⟨hl.le.trans hr.le, le_rfl⟩) hsgn

/-- Project the first two coordinates of the horizontal lift. For the
whole parameter interval the denominator is real and positive, and the
first affine coordinate is tight. One endpoint inherits the contact sign. -/
theorem project_lifted_chord {T l r α : ℝ} {v₀ v₁ : ℂ}
    (hT : 0 < T) (hl : l < 0) (hr : 0 < r)
    (hsmall : T + max (-l) r < Real.pi / 2)
    (hreal : v₀.im = 0) (himag : v₁.re = 0) (hbound : |v₀.re| ≤ Real.sin T)
    {sgn : ℝ} (hsign : 0 < sgn * α) :
    let D := fun t : ℝ => (Real.cos T : ℂ) * Real.cos t + v₀ * Real.sin t
    let f := fun t : ℝ =>
      (((Real.sin T * α : ℝ) : ℂ) * Complex.I * Real.cos t + v₁ * Real.sin t) / D t
    (∀ t ∈ Icc l r, (D t).im = 0 ∧ 0 < (D t).re ∧ (f t).re = 0) ∧
      (0 < sgn * (f l).im ∨ 0 < sgn * (f r).im) := by
  have hbl := le_max_left (-l) r
  have hbr := le_max_right (-l) r
  have hp (t : ℝ) (ht : t ∈ Icc l r) :
      0 < Real.cos T * Real.cos t + v₀.re * Real.sin t := by
    have hab : |t| ≤ max (-l) r := abs_le.mpr ⟨by linarith [ht.1],ht.2.trans hbr⟩
    exact chord_denominator_pos hT.le hbound ((add_le_add_left hab _).trans_lt hsmall)
  exact project_lifted_chord_positive_denominator hT hl hr (by linarith) (by linarith)
    (by linarith) hreal himag hp hsign

/-- A property that descends to one parent under a join reaches a generator
from every finite-stage point of the hull. -/
theorem exists_generator_of_join_descent {X : Type*} (interp : X → X → I → X)
    (G : Set X) {P : X → Prop}
    (parent : ∀ a ∈ HullStageDescent.hull interp G, ∀ b ∈ HullStageDescent.hull interp G,
      ∀ t : I, P (interp a b t) → P a ∨ P b)
    {x : X} (hx : x ∈ HullStageDescent.hull interp G) (hP : P x) :
    ∃ y ∈ G, P y := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  clear hx
  induction n generalizing x with
  | zero => exact ⟨x, hn, hP⟩
  | succ n ih =>
    rcases hn with hn | ⟨a, ha, b, hb, t, rfl⟩
    · exact ih hP hn
    · rcases parent a (mem_iUnion.mpr ⟨n, ha⟩) b (mem_iUnion.mpr ⟨n, hb⟩) t hP with ha' | hb'
      · exact ih ha' ha
      · exact ih hb' hb

/-- The terminal unitary chart has a positive real denominator part
whenever the angular radii satisfy the same smallness bound. -/
theorem terminal_denominator_re_pos {T R y : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hsmall : T + R < Real.pi / 2) (hy : |y| ≤ Real.tan R) :
    0 < Real.cos T + Real.sin T * y := by
  have hcR := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos],
    by linarith⟩ (x := R)
  have hsT := Real.sin_nonneg_of_nonneg_of_le_pi hT (by linarith [Real.pi_pos])
  have h₁ : -(Real.sin T * Real.tan R) ≤ Real.sin T * y := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_neg hy).trans (neg_abs_le y)) hsT
  have h₂ : 0 < Real.cos T - Real.sin T * Real.tan R := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, sub_div' hcR.ne', ← Real.cos_add]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hsmall⟩) hcR
  linarith only [h₁,h₂]

/-- Signed real numerator of the transported support on an imaginary diameter.
The odd term has a minus sign for the positive Hermitian form. -/
theorem fiber_transport_numerator {c s α : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (d u : ℂ) :
    ((d + (α : ℂ) * ((c : ℂ) * u - Complex.I * (s : ℂ))) *
        ((c : ℂ) + Complex.I * (s : ℂ) * star u)).re =
      α * u.re + c * d.re - s * (d * star u).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination (α * u.re) * hu

/-- The numerator in the recentered chart. Its odd term cancels on a conjugate pair. -/
theorem terminal_numerator (c s : ℝ) (w₁ w₂ : ℂ) :
    (w₁ * star ((c : ℂ) - Complex.I * (s : ℂ) * w₂)).re =
      c * w₁.re - s * (w₁ * star w₂).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

#print axioms tangent_coordinates
#print axioms chord_denominator_pos
#print axioms endpoint_inherits_sign
#print axioms project_lifted_chord
#print axioms exists_generator_of_join_descent
#print axioms terminal_denominator_re_pos
#print axioms fiber_transport_numerator
#print axioms terminal_numerator

end KKM.FubiniStudySupport
