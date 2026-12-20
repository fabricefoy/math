import ComplexHyperbolicAffineCalculus

/-! The connection in the negative-line affine chart, expressed in
terms of the unnormalized affine representative of the base point. -/

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace KKM.ComplexHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The positive density of a negative affine representative. -/
noncomputable def chartDensity (q : Lift E) : ℂ := -pair q q

/-- Christoffel expression in affine ray coordinates. Replacing q
by q minus the fixed base lift in either numerator gives the same
expression for chart tangent vectors. -/
noncomputable def chartChristoffel (q U V : Lift E) : Lift E :=
  (pair U q / chartDensity q) • V + (pair V q / chartDensity q) • U

theorem chartChristoffel_symm (q U V : Lift E) :
    chartChristoffel q U V = chartChristoffel q V U := by
  simp only [chartChristoffel, add_comm]

theorem chartChristoffel_horizontal {A q U V : Lift E}
    (hU : pair U A = 0) (hV : pair V A = 0) :
    pair (chartChristoffel q U V) A = 0 := by
  simp [chartChristoffel, hU, hV]

theorem chartDensity_rep (A X : NegativeUnit E) :
    chartDensity (chartRep A.1 X.1) =
      (chartScale A.1 X.1)⁻¹ * conj (chartScale A.1 X.1)⁻¹ := by
  simp [chartDensity, chartRep, X.property]
  ring

private theorem chartDensity_rep_ne (A X : NegativeUnit E) :
    chartDensity (chartRep A.1 X.1) ≠ 0 := by
  rw [chartDensity_rep]
  exact mul_ne_zero (inv_ne_zero (chartScale_ne A X))
    ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero (chartScale_ne A X)))

theorem chartScale_div_eq (A X : NegativeUnit E) {V : Lift E} (hV : pair V X.1 = 0) :
    chartScale A.1 V / chartScale A.1 X.1 =
      pair (chartPush A.1 X.1 V) (chartRep A.1 X.1) / chartDensity (chartRep A.1 X.1) := by
  let q := chartRep A.1 X.1
  have hq : pair V q = 0 := by simp [q, chartRep, hV]
  have h := congrArg (fun W => pair W q) (chartPush_decompose A X V)
  change pair V q = pair (chartScale A.1 X.1 • chartPush A.1 X.1 V + chartScale A.1 V • q) q at h
  rw [hq, pair_add_left, pair_smul_left, pair_smul_left] at h
  apply (div_eq_div_iff (chartScale_ne A X) (chartDensity_rep_ne A X)).mpr
  change chartScale A.1 V * (-pair q q) =
    pair (chartPush A.1 X.1 V) q * chartScale A.1 X.1
  linear_combination h

/-- The differential of the affine chart is injective on horizontal
lift velocities, although it kills the base line. -/
theorem chartPush_eq_zero_iff_of_horizontal (A X : NegativeUnit E) {V : Lift E}
    (hV : pair V X.1 = 0) : chartPush A.1 X.1 V = 0 ↔ V = 0 := by
  constructor
  · intro hz
    have he := chartScale_div_eq A X hV
    rw [hz, pair_zero_left, zero_div, div_eq_zero_iff] at he
    have hv : chartScale A.1 V = 0 := he.resolve_right (chartScale_ne A X)
    simpa only [hz, hv, smul_zero, zero_smul, add_zero] using chartPush_decompose A X V
  · rintro rfl
    simp [chartPush, chartScale]

private theorem chartPush_hasDerivAt {A : NegativeUnit E} {X : ℝ → NegativeUnit E}
    {N : ℝ → Lift E} {U D : Lift E} {t : ℝ}
    (hX : HasDerivAt (fun s => (X s).1) U t) (hN : HasDerivAt N D t) :
    HasDerivAt (fun s => chartPush A.1 (X s).1 (N s))
      (chartPush A.1 (X t).1 D -
        (chartScale A.1 U / chartScale A.1 (X t).1) • chartPush A.1 (X t).1 (N t) -
        (chartScale A.1 (N t) / chartScale A.1 (X t).1) • chartPush A.1 (X t).1 U) t := by
  let a := chartScale A.1 (X t).1
  let b := chartScale A.1 (N t)
  let da := chartScale A.1 U
  let db := chartScale A.1 D
  let q := chartRep A.1 (X t).1
  let T := chartPush A.1 (X t).1 U
  have hsa : HasDerivAt (fun s => chartScale A.1 (X s).1) da t :=
    (pair_hasDerivAt_first hX A.1).neg
  have hsb : HasDerivAt (fun s => chartScale A.1 (N s)) db t :=
    (pair_hasDerivAt_first hN A.1).neg
  have hi := inv_hasDerivAt_complex hsa (chartScale_ne A (X t))
  have hc := hsb.smul (chartRep_hasDerivAt (A := A) hX)
  have hd := hi.smul (hN.sub hc)
  change HasDerivAt (fun s => chartPush A.1 (X s).1 (N s))
    (a⁻¹ • (D - (b • T + db • q)) + (-da / a^2) • (N t - b • q)) t at hd
  convert hd using 1
  change a⁻¹ • (D - db • q) - (da/a) • (a⁻¹ • (N t - b • q)) - (b/a) • T =
    a⁻¹ • (D - (b • T + db • q)) + (-da / a^2) • (N t - b • q)
  have hcoef : -da / a^2 = -(da/a * a⁻¹) := by simp [div_eq_mul_inv, pow_two, mul_assoc]
  have hcoef' : b/a = a⁻¹*b := by rw [div_eq_mul_inv, mul_comm]
  rw [hcoef, hcoef', neg_smul, smul_smul]
  simp only [smul_sub, smul_add, smul_smul]
  abel

/-- In affine coordinates the horizontal projection of the ambient
derivative is exactly the chart covariant derivative. -/
theorem chart_covariant_derivative {A : NegativeUnit E} {X : ℝ → NegativeUnit E}
    {N : ℝ → Lift E} {U D : Lift E} {t : ℝ}
    (hX : HasDerivAt (fun s => (X s).1) U t) (hN : HasDerivAt N D t)
    (hU : pair U (X t).1 = 0) (hNhor : pair (N t) (X t).1 = 0) :
    HasDerivAt (fun s => chartPush A.1 (X s).1 (N s))
      (chartPush A.1 (X t).1 (horizontalProjection (X t).1 D) -
        chartChristoffel (chartRep A.1 (X t).1)
          (chartPush A.1 (X t).1 U) (chartPush A.1 (X t).1 (N t))) t := by
  rw [chartPush_project A (X t)]
  have h := chartPush_hasDerivAt (A := A) hX hN
  rw [chartScale_div_eq A (X t) hU, chartScale_div_eq A (X t) hNhor] at h
  simpa only [chartChristoffel, sub_add_eq_sub_sub] using h

/-- Vanishing of the chart covariant derivative is equivalent to
vanishing of the horizontal projected derivative. -/
theorem chart_parallel_iff {A : NegativeUnit E} {X : ℝ → NegativeUnit E}
    {N : ℝ → Lift E} {U D : Lift E} {t : ℝ}
    (hX : HasDerivAt (fun s => (X s).1) U t) (hN : HasDerivAt N D t)
    (hU : pair U (X t).1 = 0) (hNhor : pair (N t) (X t).1 = 0) :
    HasDerivAt (fun s => chartPush A.1 (X s).1 (N s))
      (-chartChristoffel (chartRep A.1 (X t).1)
        (chartPush A.1 (X t).1 U) (chartPush A.1 (X t).1 (N t))) t ↔
      horizontalProjection (X t).1 D = 0 := by
  let G := chartChristoffel (chartRep A.1 (X t).1)
    (chartPush A.1 (X t).1 U) (chartPush A.1 (X t).1 (N t))
  have h := chart_covariant_derivative (A := A) hX hN hU hNhor
  constructor
  · intro hd
    have he := h.unique hd
    change chartPush A.1 (X t).1 (horizontalProjection (X t).1 D) - G = -G at he
    have hz : chartPush A.1 (X t).1 (horizontalProjection (X t).1 D) = 0 := by
      calc
        _ = (_ - G) + G := (sub_add_cancel _ _).symm
        _ = 0 := by rw [he, neg_add_cancel]
    exact (chartPush_eq_zero_iff_of_horizontal A (X t) (pair_horizontal (X t) D)).mp hz
  · intro hz
    simpa [hz, chartPush, chartScale] using h

/-- The checked minimizing line satisfies the second-order geodesic
equation in every fixed affine chart. -/
theorem line_solves_chart_geodesic (A X : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) (t : ℝ) :
    let Z := lineLift X U hu ho
    let V := fun s => chartPush A.1 (Z s).1 (velocity X.1 U s)
    HasDerivAt (fun s => (affineCoord A (point (Z s))).1) (V t) t ∧
      HasDerivAt V (-chartChristoffel (chartRep A.1 (Z t).1) (V t) (V t)) t := by
  intro Z V
  have hZ : HasDerivAt (fun s => (Z s).1) (velocity X.1 U t) t :=
    line_hasDerivAt X.1 U t
  have hV : HasDerivAt (velocity X.1 U) (Z t).1 t := velocity_hasDerivAt X.1 U t
  have hor : pair (velocity X.1 U t) (Z t).1 = 0 := velocity_horizontal X hu ho t
  have hzero : horizontalProjection (Z t).1 (Z t).1 = 0 := by
    simp [horizontalProjection, (Z t).property]
  exact ⟨affineCoord_hasDerivAt hZ,
    (chart_parallel_iff (A := A) hZ hV hor hor).mpr hzero⟩

#print axioms chart_covariant_derivative
#print axioms chart_parallel_iff
#print axioms line_solves_chart_geodesic

end KKM.ComplexHyperbolic
