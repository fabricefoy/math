import ComplexHyperbolicAffineConnection

/-! The affine expression of the negative-line metric and its
metric-compatibility equation. -/

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace KKM.ComplexHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The horizontal lift of a coordinate vector, in the chosen phase. -/
noncomputable def chartLift (A X U : Lift E) : Lift E :=
  chartScale A X • horizontalProjection X U

theorem chartLift_horizontal (A X : NegativeUnit E) (U : Lift E) :
    pair (chartLift A.1 X.1 U) X.1 = 0 := by
  simp [chartLift, pair_horizontal X]

theorem chartPush_chartLift (A X : NegativeUnit E) {U : Lift E}
    (hU : pair U A.1 = 0) : chartPush A.1 X.1 (chartLift A.1 X.1 U) = U := by
  have h0 : chartScale A.1 U = 0 := by simp [chartScale, hU]
  rw [chartLift, chartPush_smul, chartPush_project A X, chartPush, h0,
    zero_smul, sub_zero, smul_smul, mul_inv_cancel₀ (chartScale_ne A X), one_smul]

/-- Hermitian form of the affine metric. Its real part is the
Riemannian metric in the normalization of the checked distance. -/
noncomputable def chartHermitian (q U V : Lift E) : ℂ :=
  (chartDensity q)⁻¹ * pair U V +
    ((chartDensity q)⁻¹)^2 * (pair U q * pair q V)

theorem chartHermitian_eq_lift (A X : NegativeUnit E) (U V : Lift E) :
    chartHermitian (chartRep A.1 X.1) U V =
      pair (chartLift A.1 X.1 U) (chartLift A.1 X.1 V) := by
  let a := chartScale A.1 X.1
  have ha : a ≠ 0 := chartScale_ne A X
  have hac : conj a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha
  have hs : (chartDensity (chartRep A.1 X.1))⁻¹ = a * conj a := by
    rw [chartDensity_rep]
    change (a⁻¹ * conj a⁻¹)⁻¹ = a * conj a
    rw [map_inv₀, mul_inv_rev, inv_inv, inv_inv, mul_comm]
  rw [chartHermitian, hs, chartLift, chartLift, pair_smul_left, pair_smul_right, pair_projected]
  change (a * conj a) * pair U V + (a * conj a)^2 *
    (pair U (a⁻¹ • X.1) * pair (a⁻¹ • X.1) V) =
      a * (conj a * (pair U V + pair U X.1 * conj (pair V X.1)))
  rw [pair_smul_right, pair_smul_left, map_inv₀, pair_conj V X.1]
  field_simp
  ring

theorem chartMetric_pos (A X : NegativeUnit E) {U : Lift E}
    (hU : pair U A.1 = 0) (hne : U ≠ 0) :
    0 < (chartHermitian (chartRep A.1 X.1) U U).re := by
  rw [chartHermitian_eq_lift A X]
  apply horizontal_pos (by rw [X.property, neg_re, one_re]; norm_num)
    (chartLift_horizontal A X U)
  intro he
  apply hne
  rw [← chartPush_chartLift A X hU, he]
  simp [chartPush, chartScale]

private theorem affine_path_hasDerivAt (q T : Lift E) :
    HasDerivAt (fun s : ℝ => q + (s : ℂ) • T) T 0 := by
  have hr : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  simpa only [one_smul] using (hr.smul_const T).const_add q

private theorem chartDensity_hasDerivAt (q T : Lift E) :
    HasDerivAt (fun s : ℝ => chartDensity (q + (s : ℂ) • T))
      (-(pair T q + pair q T)) 0 := by
  let p := fun s : ℝ => q + (s : ℂ) • T
  have hp : p 0 = q := by simp [p]
  have hpoly : (fun s : ℝ => chartDensity (p s)) = fun s : ℝ =>
      chartDensity q - (s : ℂ)*(pair T q + pair q T) - (s : ℂ)^2 * pair T T := by
    funext s
    simp only [p, chartDensity, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
      conj_ofReal]
    ring
  rw [show (fun s : ℝ => chartDensity (q + (s : ℂ) • T)) = (fun s => chartDensity (p s)) from rfl,
    hpoly]
  have hR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  simpa [pow_two] using ((hR.mul_const (pair T q + pair q T)).const_sub (chartDensity q)).sub
    ((hR.mul hR).mul_const (pair T T))

private theorem chartHermitian_compatibility_algebra (q T U V : Lift E)
    (hq : chartDensity q ≠ 0) :
    chartHermitian q (chartChristoffel q T U) V +
        chartHermitian q U (chartChristoffel q T V) =
      ((pair T q + pair q T) / (chartDensity q)^2) * pair U V +
        ((2 : ℂ) * (chartDensity q)⁻¹ * ((pair T q + pair q T) / (chartDensity q)^2)) *
          (pair U q * pair q V) +
        ((chartDensity q)⁻¹)^2 * (pair U T * pair q V + pair U q * pair T V) := by
  have hr : conj (chartDensity q) = chartDensity q := by
    rw [chartDensity, map_neg, ← pair_conj q q]
  simp only [chartHermitian, chartChristoffel, pair_add_left, pair_add_right, pair_smul_left,
    pair_smul_right, map_div₀, hr, ← pair_conj T q, ← pair_conj V q]
  generalize chartDensity q = ρ at hq ⊢
  field_simp [hq]
  ring

/-- Differentiation of the induced affine metric gives the metric
compatibility identity for the symmetric affine connection. -/
theorem chartChristoffel_metric_compatible (q T U V : Lift E) (hq : chartDensity q ≠ 0) :
    HasDerivAt (fun s : ℝ => (chartHermitian (q + (s : ℂ) • T) U V).re)
      ((chartHermitian q (chartChristoffel q T U) V +
        chartHermitian q U (chartChristoffel q T V)).re) 0 := by
  let p := fun s : ℝ => q + (s : ℂ) • T
  have hp : p 0 = q := by simp [p]
  have hP : HasDerivAt p T 0 := affine_path_hasDerivAt q T
  have hd : HasDerivAt (fun s => chartDensity (p s)) (-(pair T q + pair q T)) 0 :=
    chartDensity_hasDerivAt q T
  have hi : HasDerivAt (fun s => (chartDensity (p s))⁻¹)
      ((pair T q + pair q T) / (chartDensity q)^2) 0 := by
    simpa only [hp, neg_neg] using
      inv_hasDerivAt_complex hd (show chartDensity (p 0) ≠ 0 by rwa [hp])
  have hi₂ : HasDerivAt (fun s => ((chartDensity (p s))⁻¹)^2)
      ((2 : ℂ) * (chartDensity q)⁻¹ * ((pair T q + pair q T) / (chartDensity q)^2)) 0 := by
    convert hi.mul hi using 1
    · funext s
      rw [pow_two]
    · rw [hp]
      ring
  have h := (hi.mul_const (pair U V)).add
    (hi₂.mul ((pair_hasDerivAt_second hP U).mul (pair_hasDerivAt_first hP V)))
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  rw [chartHermitian_compatibility_algebra q T U V hq]
  simpa only [hp, Function.comp_apply, chartHermitian, p, ← add_assoc] using he

/-- The symmetric, metric-compatible chart connection is unique on
the real tangent directions of the affine chart. -/
theorem chartChristoffel_unique (A X : NegativeUnit E) (C : Lift E → Lift E → Lift E)
    (hsym : ∀ U V, C U V = C V U)
    (hhor : ∀ U V, pair U A.1 = 0 → pair V A.1 = 0 → pair (C U V) A.1 = 0)
    (hcompat : ∀ T U V, pair T A.1 = 0 → pair U A.1 = 0 → pair V A.1 = 0 →
      let q := chartRep A.1 X.1
      HasDerivAt (fun s : ℝ => (chartHermitian (q + (s : ℂ) • T) U V).re)
        ((chartHermitian q (C T U) V + chartHermitian q U (C T V)).re) 0) :
    ∀ T U, pair T A.1 = 0 → pair U A.1 = 0 →
      C T U = chartChristoffel (chartRep A.1 X.1) T U := by
  let q := chartRep A.1 X.1
  let G := fun U V => (chartHermitian q U V).re
  let B := fun T U => C T U - chartChristoffel q T U
  have hq : chartDensity q ≠ 0 := by
    change chartDensity (chartRep A.1 X.1) ≠ 0
    rw [chartDensity_rep]
    exact mul_ne_zero (inv_ne_zero (chartScale_ne A X))
      ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero (chartScale_ne A X)))
  have hg (U V : Lift E) : G U V = G V U := by
    change (chartHermitian (chartRep A.1 X.1) U V).re =
      (chartHermitian (chartRep A.1 X.1) V U).re
    rw [chartHermitian_eq_lift A X U V, chartHermitian_eq_lift A X V U,
      pair_conj (chartLift A.1 X.1 U) (chartLift A.1 X.1 V), conj_re]
  have hb (T U : Lift E) : B T U = B U T := by
    simp only [B, hsym T U, chartChristoffel_symm q T U]
  have hanti (T U V : Lift E) (hT : pair T A.1 = 0) (hU : pair U A.1 = 0)
      (hV : pair V A.1 = 0) : G (B T U) V + G (B T V) U = 0 := by
    rw [hg (B T V) U]
    have he := (hcompat T U V hT hU hV).unique (chartChristoffel_metric_compatible q T U V hq)
    change (chartHermitian q (C T U) V + chartHermitian q U (C T V)).re =
      (chartHermitian q (chartChristoffel q T U) V +
        chartHermitian q U (chartChristoffel q T V)).re at he
    have gsub₁ (a b c : Lift E) : G (a-b) c = G a c - G b c := by
      simp only [G, chartHermitian, pair_sub_left, mul_sub, sub_mul, add_re, sub_re]
      ring
    have gsub₂ (a b c : Lift E) : G a (b-c) = G a b - G a c := by
      rw [hg a (b-c), gsub₁, hg b a, hg c a]
    simp only [add_re] at he
    simp only [B, gsub₁, gsub₂]
    linarith only [he]
  intro T U hT hU
  have hBU : pair (B T U) A.1 = 0 := by
    simp only [B, pair_sub_left, hhor T U hT hU, chartChristoffel_horizontal hT hU, sub_self]
  have hz : B T U = 0 := by
    by_cases he : B T U = 0
    · exact he
    · exfalso
      let V := B T U
      have hp : 0 < G (B T U) V := chartMetric_pos A X hBU he
      have h1 := hanti T U V hT hU hBU
      have h2 := hanti U T V hU hT hBU
      have h3 := hanti V T U hBU hT hU
      rw [← hb T U] at h2
      rw [← hb T V, ← hb U V] at h3
      linarith only [h1, h2, h3, hp]
  exact sub_eq_zero.mp hz

#print axioms chartHermitian_eq_lift
#print axioms chartMetric_pos
#print axioms chartChristoffel_metric_compatible
#print axioms chartChristoffel_unique

end KKM.ComplexHyperbolic
