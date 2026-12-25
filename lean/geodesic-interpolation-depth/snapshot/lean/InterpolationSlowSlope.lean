import InterpolationBoundedCorrection

open Function Set
open scoped BigOperators

namespace KKM.InterpolationSlowSlope

open KKM.InterpolationBoundedCorrection

/-- Two curvature profiles at adjacent columns give a four-block lower
bound for a common slope profile and a separate endpoint correction
on each sheet. The common slope contributes only its paired mismatch. -/
theorem paired_sheet_blocks (n : ℕ)
    (D₁ D₂ slope₁ slope₂ template p₁ p₂ : ℕ → ℝ)
    (gap M eps : ℝ)
    (hgap : ∀ i ∈ Finset.range n, gap ≤ D₁ i-D₂ i)
    (hs₁ : ∀ i ∈ Finset.range n, |slope₁ i| ≤ eps)
    (hs₂ : ∀ i ∈ Finset.range n, |slope₂ i| ≤ eps)
    (hp₁ : ∀ i, |p₁ i| ≤ 2*M) (hp₂ : ∀ i, |p₂ i| ≤ 2*M) :
    let r₁ i := D₁ i-slope₁ i-template i-(p₁ (i+1)-p₁ i)
    let r₂ i := D₂ i-slope₂ i-template i-(p₂ (i+1)-p₂ i)
    (n : ℝ)*(gap-2*eps)-8*M ≤ ∑ i ∈ Finset.range n, (|r₁ i|+|r₂ i|) := by
  have H := matched_blocks_error n (fun i => D₁ i-slope₁ i)
    (fun i => D₂ i-slope₂ i) template p₁ p₂ (gap-2*eps) (2*M)
    (fun i hi => by
      change gap-2*eps ≤ D₁ i-slope₁ i-(D₂ i-slope₂ i)
      linarith only [hgap i hi, (abs_le.mp (hs₁ i hi)).2, (abs_le.mp (hs₂ i hi)).1])
    hp₁ hp₂
  simpa only [show 4*(2*M) = 8*M by ring] using H

/-- A two-sheet branch comparison can be charged to the four actual branch
errors, using the lower mass of each transported branch. -/
theorem weight_sheet_difference {m u₀ u₁ v₀ v₁ : ℝ}
    (hm : 0 ≤ m) :
    m*|(u₁-u₀)-(v₁-v₀)| ≤ m*(|u₀|+|u₁|+|v₀|+|v₁|) := by
  have H := (abs_sub (u₁-u₀) (v₁-v₀)).trans
    (add_le_add (abs_sub u₁ u₀) (abs_sub v₁ v₀))
  apply mul_le_mul_of_nonneg_left _ hm
  linarith only [H]

noncomputable def arcY (b x : ℝ) : ℝ := Real.sqrt (1+2*b*x-x^2)

noncomputable def arcSlope (b x : ℝ) : ℝ := (b-x)/arcY b x

noncomputable def arcCurvature (b x : ℝ) : ℝ := -(1+b^2)/(arcY b x)^3

theorem arcY_hasDerivAt {b x : ℝ} (hx : 0 < 1+2*b*x-x^2) :
    HasDerivAt (arcY b) (arcSlope b x) x := by
  have H₁ : HasDerivAt (fun z : ℝ => 1+2*b*z) (2*b) x := by
    simpa [Function.comp_def] using ((hasDerivAt_id x).const_mul (2*b)).const_add 1
  have H₂ : HasDerivAt (fun z : ℝ => 1+2*b*z-z^2) (2*b-2*x) x := by
    convert H₁.sub ((hasDerivAt_id x).pow 2) using 1
    simp [id]
  have hp := Real.sqrt_pos.mpr hx
  convert H₂.sqrt hx.ne' using 1
  dsimp [arcSlope, arcY]
  field_simp
  ring

theorem arcSlope_hasDerivAt {b x : ℝ} (hx : 0 < 1+2*b*x-x^2) :
    HasDerivAt (arcSlope b) (arcCurvature b x) x := by
  have hp : 0 < arcY b x := Real.sqrt_pos.mpr hx
  have hs : arcY b x ^ 2 = 1+2*b*x-x^2 := Real.sq_sqrt hx.le
  have hnum : HasDerivAt (fun z : ℝ => b-z) (-1) x := by
    simpa [id] using (hasDerivAt_id x).const_sub b
  have H := hnum.div (arcY_hasDerivAt hx) hp.ne'
  convert H using 1
  simp only [arcCurvature, arcSlope]
  field_simp
  linear_combination (arcY b x)^3 * hs

theorem arc_curvature_gap_at_zero (b : ℝ) :
    arcCurvature 0 0 - arcCurvature b 0 = b^2 := by
  simp [arcCurvature,arcY]

/-- The centered secant difference of the two arcs changes at a definite
rate in the horizontal coordinate. -/
theorem arc_pair_secant_gap {b a d shift k : ℝ} (had : a ≤ d)
    (h₀ : ∀ x ∈ Icc a (d+shift), 0 < 1+2*(0:ℝ)*x-x^2)
    (h₁ : ∀ x ∈ Icc a (d+shift), 0 < 1+2*b*x-x^2)
    (hcurv : ∀ x ∈ Icc a (d+shift), k ≤ arcCurvature 0 x-arcCurvature b x)
    (hs : 0 ≤ shift) :
    ((arcY 0 (d+shift)-arcY 0 (a+shift))-(arcY b (d+shift)-arcY b (a+shift))) -
      ((arcY 0 d-arcY 0 a)-(arcY b d-arcY b a)) ≥ k*shift*(d-a) := by
  let f x := arcY b x-arcY 0 x
  let df x := arcSlope b x-arcSlope 0 x
  have hd (x : ℝ) (hx : x ∈ Icc a (d+shift)) : HasDerivAt df
      (arcCurvature b x-arcCurvature 0 x) x :=
    (arcSlope_hasDerivAt (h₁ x hx)).sub (arcSlope_hasDerivAt (h₀ x hx))
  have hx (x : ℝ) (h : x ∈ Icc a d) : x ∈ Icc a (d+shift) ∧ x+shift ∈ Icc a (d+shift) :=
    ⟨⟨h.1, by linarith only [h.2, hs]⟩, ⟨by linarith only [h.1, hs], by linarith only [h.2]⟩⟩
  have hb (x : ℝ) (h : x ∈ Icc a d) : df (x+shift)-df x ≤ -k*shift := by
    have hsub : Icc x (x+shift) ⊆ Icc a (d+shift) :=
      Icc_subset_Icc h.1 (add_le_add_right h.2 _)
    have H := (convex_Icc x (x+shift)).image_sub_le_mul_sub_of_deriv_le
      (fun y hy => (hd y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (C := -k) (fun y hy => by
        have hy' := hsub (interior_subset hy)
        rw [(hd y hy').deriv]
        linarith only [hcurv y hy'])
      x ⟨le_rfl,le_add_of_nonneg_right hs⟩ (x+shift)
      ⟨le_add_of_nonneg_right hs,le_rfl⟩ (le_add_of_nonneg_right hs)
    simpa only [add_sub_cancel_left] using H
  have H := transverse_secant_gap (f := f) (df := df) had
    (fun x h =>
      ⟨(arcY_hasDerivAt (h₁ x (hx x h).1)).sub (arcY_hasDerivAt (h₀ x (hx x h).1)),
        (arcY_hasDerivAt (h₁ _ (hx x h).2)).sub (arcY_hasDerivAt (h₀ _ (hx x h).2))⟩) hb
  dsimp [f] at H
  linarith only [H]

/-- Squared height plus squared horizontal position obeys the midpoint
identity on the reference hyperbolic arcs. The sine mode gives exact
discrete backward interpolation in this coordinate. -/
theorem sine_mode_midpoint (base amp rate u step : ℝ) :
    ((base + amp*rate*Real.sin (u-step))+(base + amp*rate*Real.sin (u+step)))/2 =
      base + (amp*rate*Real.cos step)*Real.sin u := by
  rw [Real.sin_sub, Real.sin_add]
  ring

/-- A fixed graph assigns one whole late-cut block of state labels from
one cone start. Thus equality of the starting state forces equality of
every label in that block, with no regularity assumption on prescriptions. -/
theorem matched_cone_labels {S : Type*} (left right : S → S) {v w : S}
    (h : v = w) (width i : ℕ) :
    right^[i] (left^[width-i] v) = right^[i] (left^[width-i] w) := by rw [h]

/-- Convert a ruled chord with squared ordinate affine in its horizontal
coordinate to the exact spherical-root identity at the midpoint. -/
theorem squared_height_midpoint (u step ql qr : ℝ) :
    (((u-step)^2+ql)+((u+step)^2+qr))/2-u^2 = (ql+qr)/2+step^2 := by ring

/-- One start state accounts for at least the reciprocal of the number
of states of the late cuts under consideration. -/
theorem popular_cone_state {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (s : Finset ℕ) (state : ℕ → S) :
    ∃ a : S, s.card ≤ Fintype.card S * (s.filter fun i => state i = a).card := by
  let count (a : S) := (s.filter fun i => state i = a).card
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset S) count Finset.univ_nonempty
  refine ⟨a, ?_⟩
  calc
    _ = ∑ p : S, count p := Finset.card_eq_sum_card_fiberwise
      (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _p : S, count a := Finset.sum_le_sum ha
    _ = _ := by simp [count]

/-- The change in the sine-mode amplitude between separated cuts is at
least the number of intervening cuts times the smallest decrement. -/
theorem mode_amplitude_gap {lambda : ℝ} (hl : 0 ≤ lambda) (hu : lambda ≤ 1)
    (a n : ℕ) : (n : ℝ)*(1-lambda)*lambda^(a+n) ≤ lambda^a-lambda^(a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : lambda^(a+(n+1)) ≤ lambda^(a+n) :=
      pow_le_pow_of_le_one hl hu (by omega)
    have hmult : 0 ≤ (n : ℝ)*(1-lambda) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
    have H := mul_le_mul_of_nonneg_left hp hmult
    have hstep : (1-lambda)*lambda^(a+(n+1)) ≤ (1-lambda)*lambda^(a+n) :=
      mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu)
    have he : lambda^(a+n)-lambda^(a+(n+1)) = (1-lambda)*lambda^(a+n) := by
      rw [show a+(n+1) = a+n+1 by omega, pow_succ]
      ring
    rw [Nat.cast_succ, add_mul, add_mul, one_mul]
    linarith only [ih, H, hstep, he]

end KKM.InterpolationSlowSlope
