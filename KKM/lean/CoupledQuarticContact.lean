import HullStageDescent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The two transverse components of the coupled quartic in a bisector frame.
The centered residual measures the difference of the mixed derivatives at the
two directions represented by `(1,-t)` and `(1,t)`. -/

namespace KKM.CoupledQuarticContact

open Set
open scoped unitInterval

noncomputable def realSlope (t : ℝ) : ℝ := (1 - 6*t^2 + t^4)/(1+t^2)
noncomputable def imagSlope (t : ℝ) : ℝ := 4*t*(1-t^2)/(1+t^2)

noncomputable def centeredResidual (p p' : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (p (-t) - p t) + 2*t * (p' (-t) + p' t)

theorem realSlope_derivative (t : ℝ) :
    HasDerivAt realSlope (2*t - 16*t/(1+t^2)^2) t := by
  have hd : HasDerivAt (fun x : ℝ => 1+x^2) (2*t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2) using 1
    simp
  have hn : 1+t^2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id t).pow 2).add
    ((hasDerivAt_const t (-7 : ℝ)).add (hd.inv hn |>.const_mul 8))
  convert h using 1
  · ext x
    unfold realSlope
    field_simp
    ring
  · field_simp
    ring

theorem imagSlope_derivative (t : ℝ) :
    HasDerivAt imagSlope (4*(1-4*t^2-t^4)/(1+t^2)^2) t := by
  have hd : HasDerivAt (fun x : ℝ => 1+x^2) (2*t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2) using 1
    simp
  have hn : 1+t^2 ≠ 0 := by positivity
  have h := (((hasDerivAt_id t).const_mul 4).mul
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2))).div hd hn
  convert h using 1
  simp
  ring

theorem centered_real (t : ℝ) :
    centeredResidual realSlope (deriv realSlope) t = 0 := by
  rw [centeredResidual, (realSlope_derivative t).deriv, (realSlope_derivative (-t)).deriv]
  unfold realSlope
  ring

theorem centered_imag (t : ℝ) :
    centeredResidual imagSlope (deriv imagSlope) t = -64*t^3/(1+t^2)^2 := by
  rw [centeredResidual, (imagSlope_derivative t).deriv, (imagSlope_derivative (-t)).deriv]
  unfold imagSlope
  have hn : 1+t^2 ≠ 0 := by positivity
  rw [neg_sq, show (-t)^4 = t^4 by ring]
  field_simp
  ring

/-- A fixed pair of distinct model directions leaves at most one unoriented
normal line. Here the normal coordinates are rotated by four times the
bisector angle. -/
theorem model_normal_line {t a x y : ℝ} (ht : t ≠ 0) (ha : a ≠ 0)
    (h : a * (x * centeredResidual realSlope (deriv realSlope) t +
      y * centeredResidual imagSlope (deriv imagSlope) t) = 0) : y = 0 := by
  rw [centered_real, mul_zero, zero_add, centered_imag] at h
  have hn : 1+t^2 ≠ 0 := by positivity
  have hv : -64*t^3/(1+t^2)^2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)).resolve_right hv

/-- A perturbation of the imaginary residual by at most half the cubic lower
bound on the bounded slope chart cannot make the residual vanish. -/
theorem imag_residual_ne_zero {t a actual : ℝ} (ht : t ≠ 0) (hsmall : |t| ≤ 1)
    (ha : 0 < a)
    (herr : |actual - a * centeredResidual imagSlope (deriv imagSlope) t| ≤
      8*a*|t|^3) : actual ≠ 0 := by
  intro hz
  rw [hz, zero_sub, abs_neg, centered_imag, abs_mul, abs_of_pos ha] at herr
  have habs : |-64*t^3/(1+t^2)^2| = 64*|t|^3/(1+t^2)^2 := by
    rw [abs_div, abs_mul, abs_pow t, abs_of_nonneg (a := (1+t^2)^2) (by positivity)]
    norm_num
  rw [habs] at herr
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hden : 0 < (1+t^2)^2 := by positivity
  have hden_le : (1+t^2)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (show 0 ≤ 3+t^2 by positivity)]
  have hp : 0 < a * |t|^3 := by positivity
  have h := (div_le_iff₀ hden).mp (show a * (64 * |t|^3) / (1+t^2)^2 ≤
      8*a*|t|^3 by simpa [mul_div_assoc] using herr)
  nlinarith [mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 8*a*|t|^3 by positivity)]

section Stability

open MeasureTheory

/-- The mixed derivative residual is a weighted integral of the third
derivative. This normalization also applies when the two directions merge. -/
theorem centered_integral {p p' p'' p''' : ℝ → ℝ} (t : ℝ)
    (h₁ : ∀ s, HasDerivAt p (p' s) s) (h₂ : ∀ s, HasDerivAt p' (p'' s) s)
    (h₃ : ∀ s, HasDerivAt p'' (p''' s) s) (hc : Continuous p''') :
    centeredResidual p p' t = ∫ s in -t..t, (t^2-s^2)*p''' s := by
  let A (s : ℝ) := (t^2-s^2)*p'' s + (2*s)*p' s - 2*p s
  have hA (s : ℝ) : HasDerivAt A ((t^2-s^2)*p''' s) s := by
    have hw := (hasDerivAt_const s (t^2)).sub ((hasDerivAt_id s).pow 2)
    have hv := (hasDerivAt_id s).const_mul (2 : ℝ)
    convert ((hw.mul (h₃ s)).add (hv.mul (h₂ s))).sub ((h₁ s).const_mul 2) using 1
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hA s)
    ((show Continuous (fun s => (t^2-s^2)*p''' s) by fun_prop).intervalIntegrable (-t) t)]
  unfold A centeredResidual
  ring

theorem centered_integral_bound {f : ℝ → ℝ} (hf : Continuous f) {t ε : ℝ}
    (ht : 0 ≤ t) (hb : ∀ s ∈ Icc (-t) t, |f s| ≤ ε) :
    |∫ s in -t..t, (t^2 - s^2)*f s| ≤ (4/3) * ε * t^3 := by
  have hab : -t ≤ t := by linarith
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm (f := fun s => (t^2-s^2)*f s) hab).trans
  have hc : Continuous (fun s : ℝ => (t^2-s^2)*f s) := by fun_prop
  have hw : Continuous (fun s : ℝ => (t^2-s^2)*ε) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab (hc.norm.intervalIntegrable (-t) t)
    (hw.intervalIntegrable (-t) t) (fun s hs => show ‖(t^2 - s^2)*f s‖ ≤ (t^2-s^2)*ε from by
      have hpos : 0 ≤ t^2-s^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ t+s by linarith [hs.1])]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (hb s hs) hpos)
  convert hi using 1
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => (t^2*x-x^3/3)*ε)
      ((t^2-s^2)*ε) s := by
    convert ((((hasDerivAt_id s).const_mul (t^2)).sub
      (((hasDerivAt_id s).pow 3).div_const 3)).mul_const ε) using 1
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hw.intervalIntegrable (-t) t)]
  ring

/-- A uniform third-derivative error gives a cubic residual error with the
same power as the exact model, without a lower bound on t. -/
theorem centered_error {p p' p'' p''' : ℝ → ℝ} {t ε : ℝ} (ht : 0 ≤ t)
    (h₁ : ∀ s, HasDerivAt p (p' s) s) (h₂ : ∀ s, HasDerivAt p' (p'' s) s)
    (h₃ : ∀ s, HasDerivAt p'' (p''' s) s) (hc : Continuous p''')
    (hb : ∀ s ∈ Icc (-t) t, |p''' s| ≤ ε) :
    |centeredResidual p p' t| ≤ (4/3) * ε * t^3 := by
  rw [centered_integral t h₁ h₂ h₃ hc]
  exact centered_integral_bound hc ht hb

theorem perturbed_imag_ne_zero {a t ε : ℝ} {e e' e'' e''' : ℝ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht₁ : t ≤ 1) (he : ε ≤ 6*a)
    (h₁ : ∀ s, HasDerivAt e (e' s) s) (h₂ : ∀ s, HasDerivAt e' (e'' s) s)
    (h₃ : ∀ s, HasDerivAt e'' (e''' s) s) (hc : Continuous e''')
    (hb : ∀ s ∈ Icc (-t) t, |e''' s| ≤ ε) :
    centeredResidual (fun s => a * imagSlope s + e s)
      (fun s => a * deriv imagSlope s + e' s) t ≠ 0 := by
  apply imag_residual_ne_zero ht.ne' (by simpa [abs_of_pos ht] using ht₁) ha
  have hid : centeredResidual (fun s => a * imagSlope s + e s)
      (fun s => a * deriv imagSlope s + e' s) t -
      a * centeredResidual imagSlope (deriv imagSlope) t = centeredResidual e e' t := by
    unfold centeredResidual
    ring
  rw [hid, abs_of_pos ht]
  have hbound := centered_error ht.le h₁ h₂ h₃ hc hb
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ t^3 by positivity)]

end Stability

section Projection

variable {L N : Type*} [AddCommGroup L] [Module ℝ L]
  [AddCommGroup N] [Module ℝ N]

/-- The exact model has affine horizontal displacement and a height correction
depending only on that displacement. -/
def modelJoin (P : L → N) (x y : L × N) (t : I) : L × N :=
  ((1-(t : ℝ)) • x.1 + (t : ℝ) • y.1,
    (1-(t : ℝ)) • x.2 + (t : ℝ) • y.2 + ((t : ℝ)*(1-(t : ℝ))) • P (y.1-x.1))

theorem modelJoin_project (P : L → N) (n : N →ₗ[ℝ] ℝ) (x y : L × N) (t : I) :
    Prod.map id n (modelJoin P x y t) =
      modelJoin (fun v => n (P v)) (Prod.map id n x) (Prod.map id n y) t := by
  simp [modelJoin]

theorem image_model_hull (P : L → N) (n : N →ₗ[ℝ] ℝ) (S : Set (L × N)) :
    Prod.map id n '' KKM.HullStageDescent.hull (modelJoin P) S =
      KKM.HullStageDescent.hull (modelJoin (fun v => n (P v))) (Prod.map id n '' S) :=
  KKM.HullStageDescent.image_hull_of_interpolation _ _ _ _ (modelJoin_project P n)

variable [TopologicalSpace L] [T2Space L] [TopologicalSpace N]

theorem model_hull_not_closed_of_projection (P : L → N) (n : N →ₗ[ℝ] ℝ)
    (hn : Continuous n) (S : Set (L × N))
    (hcompact : IsCompact (closure (KKM.HullStageDescent.hull (modelJoin P) S)))
    (hnot : ¬ IsClosed (KKM.HullStageDescent.hull (modelJoin (fun v => n (P v)))
      (Prod.map id n '' S))) :
    ¬ IsClosed (KKM.HullStageDescent.hull (modelJoin P) S) := by
  intro hclosed
  rw [hclosed.closure_eq] at hcompact
  have hp : Continuous (Prod.map (id : L → L) n) := continuous_id.prodMap hn
  exact hnot (image_model_hull P n S ▸ (hcompact.image hp).isClosed)

end Projection
end KKM.CoupledQuarticContact
