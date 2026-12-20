import ComplexHyperbolicAffineChart
import ComplexHyperbolicSupport
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Differentiation of the negative-line affine chart and expression of
an endpoint logarithm in a fixed chart, with a moving starting lift. -/

open Complex Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace KKM.ComplexHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient of a lift in the negative base direction. -/
noncomputable def chartScale (A X : Lift E) : ℂ := -pair X A

/-- The affine representative, with its base coefficient normalized to one. -/
noncomputable def chartRep (A X : Lift E) : Lift E :=
  (chartScale A X)⁻¹ • X

/-- The differential of the affine ray map on a lift velocity. -/
noncomputable def chartPush (A X V : Lift E) : Lift E :=
  (chartScale A X)⁻¹ • (V - chartScale A V • chartRep A X)

theorem affineVector_eq_chartRep (A : NegativeUnit E) (X : Lift E) :
    affineVector A X = chartRep A.1 X - A.1 := by
  simp only [affineVector, chartRep, chartScale, inv_neg]

theorem chartScale_ne (A X : NegativeUnit E) : chartScale A.1 X.1 ≠ 0 :=
  neg_ne_zero.mpr (pair_ne_zero A X)

@[simp] theorem chartScale_add (A X Y : Lift E) :
    chartScale A (X+Y) = chartScale A X + chartScale A Y := by
  simp only [chartScale, pair_add_left]
  ring

@[simp] theorem chartScale_sub (A X Y : Lift E) :
    chartScale A (X-Y) = chartScale A X - chartScale A Y := by
  simp only [chartScale, pair_sub_left]
  ring

@[simp] theorem chartScale_smul (A X : Lift E) (c : ℂ) :
    chartScale A (c • X) = c * chartScale A X := by
  simp [chartScale]

theorem chartScale_rep (A : NegativeUnit E) (X : NegativeUnit E) :
    chartScale A.1 (chartRep A.1 X.1) = 1 := by
  rw [chartRep, chartScale_smul, inv_mul_cancel₀ (chartScale_ne A X)]

theorem chartPush_horizontal (A X : NegativeUnit E) (V : Lift E) :
    chartScale A.1 (chartPush A.1 X.1 V) = 0 := by
  rw [chartPush, chartScale_smul, chartScale_sub, chartScale_smul,
    chartScale_rep A X, mul_one, sub_self, mul_zero]

theorem chartPush_decompose (A X : NegativeUnit E) (V : Lift E) :
    V = chartScale A.1 X.1 • chartPush A.1 X.1 V +
      chartScale A.1 V • chartRep A.1 X.1 := by
  rw [chartPush, smul_smul, mul_inv_cancel₀ (chartScale_ne A X), one_smul, sub_add_cancel]

@[simp] theorem chartPush_smul (A X V : Lift E) (c : ℂ) :
    chartPush A X (c • V) = c • chartPush A X V := by
  simp only [chartPush, chartScale_smul, ← smul_smul, ← smul_sub]
  rw [smul_comm _ c]

@[simp] theorem chartPush_add (A X V W : Lift E) :
    chartPush A X (V+W) = chartPush A X V + chartPush A X W := by
  simp only [chartPush, chartScale_add, add_smul, smul_sub, smul_add]
  abel

theorem chartPush_self (A X : NegativeUnit E) : chartPush A.1 X.1 X.1 = 0 := by
  rw [chartPush, chartRep, smul_smul, mul_inv_cancel₀ (chartScale_ne A X),
    one_smul, sub_self, smul_zero]

theorem chartPush_project (A X : NegativeUnit E) (V : Lift E) :
    chartPush A.1 X.1 (horizontalProjection X.1 V) = chartPush A.1 X.1 V := by
  simp [horizontalProjection, chartPush_self A X]

theorem pair_hasDerivAt_first {Z : ℝ → Lift E} {D : Lift E} {t : ℝ}
    (hZ : HasDerivAt Z D t) (A : Lift E) :
    HasDerivAt (fun s => pair (Z s) A) (pair D A) t := by
  have hfst := (ContinuousLinearMap.fst ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t hZ
  have hsnd := (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t hZ
  have hi := ((innerSL ℂ A.2).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hsnd
  exact hi.sub (hfst.mul_const (conj A.1))

theorem pair_hasDerivAt_second {Z : ℝ → Lift E} {D : Lift E} {t : ℝ}
    (hZ : HasDerivAt Z D t) (A : Lift E) :
    HasDerivAt (fun s => pair A (Z s)) (pair A D) t := by
  simpa only [Function.comp_apply, pair_conj _ A] using
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (pair_hasDerivAt_first hZ A)

theorem inv_hasDerivAt_complex {a : ℝ → ℂ} {b : ℂ} {t : ℝ}
    (ha : HasDerivAt a b t) (hn : a t ≠ 0) :
    HasDerivAt (fun s => (a s)⁻¹) (-b / a t ^ 2) t := by
  have h := ((hasDerivAt_inv hn).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ha
  change HasDerivAt (fun s => (a s)⁻¹) (b * (-(a t ^ 2)⁻¹)) t at h
  simpa only [div_eq_mul_inv, mul_neg, neg_mul] using h

theorem chartRep_raw_hasDerivAt {A : NegativeUnit E} {X : ℝ → Lift E}
    {U : Lift E} {t : ℝ} (hX : HasDerivAt X U t) (ha0 : chartScale A.1 (X t) ≠ 0) :
    HasDerivAt (fun s => chartRep A.1 (X s)) (chartPush A.1 (X t) U) t := by
  let a := chartScale A.1 (X t)
  let b := chartScale A.1 U
  have hd : HasDerivAt (fun s => chartScale A.1 (X s)) b t :=
    (pair_hasDerivAt_first hX A.1).neg
  have ha : a ≠ 0 := ha0
  have h := (inv_hasDerivAt_complex hd ha).smul hX
  change HasDerivAt (fun s => chartRep A.1 (X s))
    (a⁻¹ • U + (-b / a^2) • (X t)) t at h
  have he : chartPush A.1 (X t) U = a⁻¹ • U + (-b / a^2) • (X t) := by
    change a⁻¹ • (U - b • (a⁻¹ • (X t))) = _
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp [pow_two]
  rwa [he]

theorem chartRep_hasDerivAt {A : NegativeUnit E} {X : ℝ → NegativeUnit E}
    {U : Lift E} {t : ℝ} (hX : HasDerivAt (fun s => (X s).1) U t) :
    HasDerivAt (fun s => chartRep A.1 (X s).1) (chartPush A.1 (X t).1 U) t :=
  chartRep_raw_hasDerivAt hX (chartScale_ne A (X t))

/-- The affine chart differential applies to any differentiable curve
of unit lifts, independently of its phase. -/
theorem affineCoord_hasDerivAt {A : NegativeUnit E} {X : ℝ → NegativeUnit E}
    {U : Lift E} {t : ℝ} (hX : HasDerivAt (fun s => (X s).1) U t) :
    HasDerivAt (fun s => (affineCoord A (point (X s))).1) (chartPush A.1 (X t).1 U) t := by
  simp_rw [affineCoord_point, affineVector_eq_chartRep]
  exact (chartRep_hasDerivAt hX).sub_const _

/-- Horizontal endpoint logarithm, obtained by undoing the radial
tanh in the chart centered at the starting lift. -/
noncomputable def movingLog (X : NegativeUnit E) (p : Point E) : Lift E :=
  let L := chDist (point X) p
  ((L / Real.tanh L : ℝ) : ℂ) • (affineCoord X p).1

@[simp] theorem movingLog_self (X : NegativeUnit E) : movingLog X (point X) = 0 := by
  letI : MetricSpace (Point E) := metricSpace
  have h : chDist (point X) (point X) = 0 := dist_self (point X)
  simp [movingLog, h]

theorem movingLog_lineLift (X : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) {L : ℝ} (hL : 0 ≤ L) :
    movingLog X (point (lineLift X U hu ho L)) = (L : ℂ) • U := by
  have hd : chDist (point X) (point (lineLift X U hu ho L)) = L := by
    simpa only [lineLift_zero, zero_sub, abs_neg, abs_of_nonneg hL] using
      chDist_lineLift X hu ho 0 L
  unfold movingLog
  rw [hd, affineCoord_lineLift X hu ho, smul_smul, ← ofReal_mul]
  rcases eq_or_lt_of_le hL with he | hp
  · simp [← he, Real.tanh_eq_sinh_div_cosh]
  · have hn : Real.tanh L ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_pos_iff.mpr hp).ne' (Real.cosh_pos L).ne'
    rw [div_mul_cancel₀ _ hn]

/-- In any fixed chart, the moving log is the derivative of the
globally minimizing ray chord on the unit parameter interval. -/
theorem movingLog_realized_in_chart (A X : NegativeUnit E) (p : Point E)
    (hne : point X ≠ p) :
    let L := chDist (point X) p
    ∃ (U : Lift E) (hu : pair U U = 1) (ho : pair U X.1 = 0),
      point (lineLift X U hu ho L) = p ∧
      HasDerivAt (fun s => (affineCoord A (point (lineLift X U hu ho (L*s)))).1)
        (chartPush A.1 X.1 (movingLog X p)) 0 := by
  intro L
  obtain ⟨U, hu, ho, hend⟩ := minimizing_chord_lift_from X p hne
  letI : MetricSpace (Point E) := metricSpace
  have hL : 0 ≤ L := (dist_nonneg : 0 ≤ dist (point X) p)
  refine ⟨U, hu, ho, hend, ?_⟩
  have hscale : HasDerivAt (fun s : ℝ => L*s) L 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul L
  have hd : HasDerivAt (fun s => (lineLift X U hu ho (L*s)).1) ((L : ℂ) • U) 0 := by
    have h := (line_hasDerivAt X.1 U (L*0)).scomp 0 hscale
    rwa [mul_zero, show velocity X.1 U 0 = U by simp [velocity],
      RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have h := affineCoord_hasDerivAt (A := A) hd
  have he : movingLog X p = (L : ℂ) • U :=
    hend ▸ movingLog_lineLift X hu ho hL
  simpa only [mul_zero, lineLift_zero, he] using h

section Continuity

noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- The log has a uniform ambient bound as the endpoint tends to
the starting ray, including when the two chosen lifts have different phases. -/
theorem movingLog_norm_le (X : NegativeUnit E) (p : Point E) :
    ‖movingLog X p‖ ≤ chDist (point X) p * ‖X.1.1‖ := by
  by_cases he : point X = p
  · subst p
    simp only [movingLog_self, norm_zero]
    exact mul_nonneg (dist_nonneg (x := point X) (y := point X)) (norm_nonneg _)
  obtain ⟨U, hu, ho, hend⟩ := minimizing_chord_lift_from X p he
  let L := chDist (point X) p
  have hL : 0 ≤ L := dist_nonneg (x := point X) (y := p)
  have hlog : movingLog X p = (L : ℂ) • U := hend ▸ movingLog_lineLift X hu ho hL
  rw [hlog, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (norm_horizontal_unit_le X hu ho) hL

private theorem continuous_tanh_real : Continuous Real.tanh := by
  rw [show Real.tanh = (fun t => Real.sinh t / Real.cosh t) from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')

private theorem movingLog_continuous_lifts :
    Continuous (fun z : NegativeUnit E × NegativeUnit E => movingLog z.1 (point z.2)) := by
  let L := fun z : NegativeUnit E × NegativeUnit E => chDist (point z.1) (point z.2)
  have hL : Continuous L := (point_continuous.comp continuous_fst).dist
    (point_continuous.comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : point z.1 = point z.2
  · have hzero : movingLog z.1 (point z.2) = 0 := hz ▸ movingLog_self z.1
    have hLz : L z = 0 := by
      change dist (point z.1) (point z.2) = 0
      rw [hz, dist_self]
    have hc : Continuous (fun w : NegativeUnit E × NegativeUnit E => L w * ‖w.1.1.1‖) :=
      hL.mul (continuous_subtype_val.comp continuous_fst).fst.norm
    have hl : Tendsto (fun w : NegativeUnit E × NegativeUnit E => L w * ‖w.1.1.1‖) (𝓝 z) (𝓝 0) := by
      simpa only [hLz, zero_mul] using (hc.continuousAt (x := z)).tendsto
    rw [ContinuousAt]
    change Tendsto (fun w : NegativeUnit E × NegativeUnit E => movingLog w.1 (point w.2))
      (𝓝 z) (𝓝 (movingLog z.1 (point z.2)))
    rw [hzero]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with w hw
    rw [dist_zero_right]
    rw [Real.dist_eq, sub_zero] at hw
    exact (movingLog_norm_le w.1 (point w.2)).trans_lt ((le_abs_self _).trans_lt hw)
  · have hp : Continuous (fun w : NegativeUnit E × NegativeUnit E => pair w.2.1 w.1.1) :=
      continuous_pair.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
    have hv : Continuous (fun w : NegativeUnit E × NegativeUnit E => affineVector w.1 w.2.1) :=
      ((hp.inv₀ (fun w => pair_ne_zero w.1 w.2)).neg.smul
        (continuous_subtype_val.comp continuous_snd)).sub (continuous_subtype_val.comp continuous_fst)
    have hl : 0 < L z := (dist_pos.mpr hz : 0 < dist (point z.1) (point z.2))
    have htn : Real.tanh (L z) ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_pos_iff.mpr hl).ne' (Real.cosh_pos _).ne'
    have h := (hL.continuousAt.div ((continuous_tanh_real.comp hL).continuousAt) htn)
    have hcoe := Complex.continuous_ofReal.continuousAt.comp h
    simpa only [movingLog, affineCoord_point, Function.comp_apply] using hcoe.smul hv.continuousAt

/-- The moving logarithm in the single fixed affine chart at A. -/
noncomputable def chartLog (A : NegativeUnit E) (p q : Point E) : Lift E :=
  let X := chartUnitLift A p
  chartPush A.1 X.1 (movingLog X q)

/-- The coordinate logarithm is continuous jointly in both rays,
including coincident endpoints. -/
theorem chartLog_continuous (A : NegativeUnit E) :
    Continuous (fun z : Point E × Point E => chartLog A z.1 z.2) := by
  let X := fun z : Point E × Point E => chartUnitLift A z.1
  let N := fun z : Point E × Point E => movingLog (X z) z.2
  have hX : Continuous X := (chartUnitLift_continuous A).comp continuous_fst
  have hY := (chartUnitLift_continuous A).comp (continuous_snd :
    Continuous (fun z : Point E × Point E => z.2))
  have hN : Continuous N := by
    have h := movingLog_continuous_lifts.comp (hX.prodMk hY)
    change Continuous (fun z : Point E × Point E =>
      movingLog (X z) (point (chartUnitLift A z.2))) at h
    simpa only [point_chartUnitLift, N] using h
  have hZ : Continuous (fun z => (X z).1) := continuous_subtype_val.comp hX
  have hA : Continuous (fun z => chartScale A.1 (X z).1) :=
    (continuous_pair.comp (hZ.prodMk continuous_const)).neg
  have hB : Continuous (fun z => chartScale A.1 (N z)) :=
    (continuous_pair.comp (hN.prodMk continuous_const)).neg
  have hInv := hA.inv₀ (fun z => chartScale_ne A (X z))
  exact hInv.smul (hN.sub (hB.smul (hInv.smul hZ)))

/-- The continuous two-point chart logarithm is the initial velocity
of the actual globally minimizing segment. -/
theorem chartLog_realized (A : NegativeUnit E) {p q : Point E} (hne : p ≠ q) :
    let X := chartUnitLift A p
    let L := chDist p q
    ∃ (U : Lift E) (hu : pair U U = 1) (ho : pair U X.1 = 0),
      point (lineLift X U hu ho L) = q ∧
      HasDerivAt (fun s => (affineCoord A (point (lineLift X U hu ho (L*s)))).1)
        (chartLog A p q) 0 := by
  simpa only [point_chartUnitLift, chartLog] using
    movingLog_realized_in_chart A (chartUnitLift A p) q (by simpa using hne)

end Continuity

#print axioms affineCoord_hasDerivAt
#print axioms movingLog_realized_in_chart
#print axioms chartLog_continuous
#print axioms chartLog_realized

end KKM.ComplexHyperbolic
