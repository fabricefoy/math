import ComplexHyperbolicAffineCalculus
import TangentChord

/-! The fixed-chart tangent cone of a complex-hyperbolic convex set.
The proof uses the exact change of affine representative at the
moving base point. -/

open Complex Set Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace KKM.ComplexHyperbolic

open PositiveTangentCone TangentChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Closure under all globally minimizing chord segments. -/
def ChordConvex (Q : Set (Point E)) : Prop :=
  ∀ (X : NegativeUnit E) (U : Lift E) (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (L : ℝ), point X ∈ Q → point (lineLift X U hu ho L) ∈ Q →
    ∀ s ∈ Icc 0 L, point (lineLift X U hu ho s) ∈ Q

noncomputable def chartValue (A : NegativeUnit E) (p : Point E) : Lift E :=
  (affineCoord A p).1

theorem chartValue_injective (A : NegativeUnit E) : Function.Injective (chartValue A) := by
  intro p q h
  have he : affineCoord A p = affineCoord A q := Subtype.ext h
  simpa only [affineRay_affineCoord] using congrArg (affineRay A) he

abbrev chartImage (A : NegativeUnit E) (Q : Set (Point E)) : Set (Lift E) :=
  chartValue A '' Q

theorem chartValue_self (X : NegativeUnit E) : chartValue X (point X) = 0 := by
  rw [chartValue, affineCoord_point]
  simp [affineVector, X.property]

@[simp] theorem chartLog_self (A : NegativeUnit E) (p : Point E) : chartLog A p p = 0 := by
  have h := movingLog_self (chartUnitLift A p)
  rw [point_chartUnitLift] at h
  simp [chartLog, h, chartPush, chartScale]

theorem chartLog_mem_arcVelocities (A : NegativeUnit E) {Q : Set (Point E)}
    (hQ : ChordConvex Q) {p q : Point E} (hp : p ∈ Q) (hq : q ∈ Q) :
    chartLog A p q ∈ arcVelocities (chartImage A Q) (chartValue A p) := by
  by_cases h : p = q
  · subst q
    rw [chartLog_self]
    exact ⟨fun _ => chartValue A p, rfl, hasDerivAt_const _ _,
      Eventually.of_forall (fun _ => ⟨p, hp, rfl⟩)⟩
  obtain ⟨U, hu, ho, hend, hd⟩ := chartLog_realized A h
  let X := chartUnitLift A p
  let L := chDist p q
  let f := fun s => chartValue A (point (lineLift X U hu ho (L*s)))
  letI : MetricSpace (Point E) := metricSpace
  have hL : 0 ≤ L := dist_nonneg (x := p) (y := q)
  refine ⟨f, ?_, hd, ?_⟩
  · simp [f, X]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hs' : L*s ∈ Icc 0 L :=
      ⟨mul_nonneg hL hs.1.le, mul_le_of_le_one_right hL hs.2.le⟩
    refine ⟨_, hQ X U hu ho L ?_ (hend.symm ▸ hq) _ hs', rfl⟩
    simpa only [X, point_chartUnitLift] using hp

theorem chartRep_eq_add_value (A X : NegativeUnit E) :
    chartRep A.1 X.1 = A.1 + chartValue A (point X) := by
  rw [chartValue, affineCoord_point, affineVector_eq_chartRep]
  abel

private theorem chartPush_sub_base (A X : NegativeUnit E) (q : Point E) :
    chartPush A.1 X.1 (A.1 + chartValue A q) =
      (chartScale A.1 X.1)⁻¹ • (chartValue A q - chartValue A (point X)) := by
  have hw : chartScale A.1 (A.1 + chartValue A q) = 1 := by
    have he := chartRep_eq_add_value A (chartUnitLift A q)
    rw [point_chartUnitLift] at he
    rw [← he, chartScale_rep]
  rw [chartPush, hw, one_smul, chartRep_eq_add_value]
  congr 1
  abel

/-- The scalar relating a displacement in the fixed chart to the
differential of the displacement in the chart centered at X. -/
noncomputable def chartDisplacementFactor (A X : NegativeUnit E) (w : Lift E) : ℂ :=
  (chartScale X.1 (A.1 + w))⁻¹ * (chartScale A.1 X.1)⁻¹

theorem chartDisplacementFactor_at_base (A X : NegativeUnit E) :
    chartDisplacementFactor A X (chartValue A (point X)) = 1 := by
  rw [chartDisplacementFactor, ← chartRep_eq_add_value, chartRep, chartScale_smul]
  have hx : chartScale X.1 X.1 = 1 := by simp [chartScale, X.property]
  rw [hx, mul_one, inv_inv, mul_inv_cancel₀ (chartScale_ne A X)]

theorem chartDisplacementFactor_continuousAt (A X : NegativeUnit E) :
    ContinuousAt (chartDisplacementFactor A X) (chartValue A (point X)) := by
  let f := fun w : Lift E => chartScale X.1 (A.1+w)
  have hc : Continuous f := by
    exact (continuous_pair.comp ((continuous_const.add continuous_id).prodMk continuous_const)).neg
  have hn : f (chartValue A (point X)) ≠ 0 := by
    change chartScale X.1 (A.1 + chartValue A (point X)) ≠ 0
    have hx : chartScale X.1 X.1 = 1 := by simp [chartScale, X.property]
    rw [← chartRep_eq_add_value, chartRep, chartScale_smul, hx, mul_one]
    exact inv_ne_zero (chartScale_ne A X)
  exact (hc.continuousAt.inv₀ hn).mul continuousAt_const

/-- The transition between centered and fixed coordinates differs
from its differential by an explicit scalar which is one at the base. -/
theorem chartPush_centered_displacement (A X : NegativeUnit E) (q : Point E) :
    chartPush A.1 X.1 (chartValue X q) =
      chartDisplacementFactor A X (chartValue A q) •
        (chartValue A q - chartValue A (point X)) := by
  let Y := chartUnitLift A q
  have hY : point Y = q := point_chartUnitLift A q
  have he : A.1 + chartValue A q = chartRep A.1 Y.1 := by
    rw [chartRep_eq_add_value, hY]
  have hm : chartValue X q = affineVector X (A.1 + chartValue A q) := by
    rw [he, chartRep, affineVector_smul X (inv_ne_zero (chartScale_ne A Y))]
    rw [← hY]
    exact affineCoord_point X Y
  have ha : chartPush A.1 X.1 (-X.1) = 0 := by
    rw [← neg_one_smul ℂ X.1, chartPush_smul, chartPush_self A X, smul_zero]
  rw [hm, affineVector_eq_chartRep, sub_eq_add_neg, chartPush_add, ha, add_zero,
    chartRep, chartPush_smul, chartPush_sub_base, smul_smul, chartDisplacementFactor]

private theorem chartPush_centered_mem_logCone (A : NegativeUnit E) {Q : Set (Point E)}
    {p q : Point E} (hp : p ∈ Q) (hq : q ∈ Q) {r : ℝ} (hr : 0 ≤ r) :
    r • chartPush A.1 (chartUnitLift A p).1 (chartValue (chartUnitLift A p) q) ∈
      positiveLogCone (chartLog A p) Q := by
  let X := chartUnitLift A p
  change r • chartPush A.1 X.1 (chartValue X q) ∈ _
  have hX : point X = p := point_chartUnitLift A p
  by_cases hpq : p = q
  · have hzero : chartValue X q = 0 := by rw [← hpq, ← hX, chartValue_self]
    rw [hzero, show chartPush A.1 X.1 0 = 0 by simp [chartPush, chartScale], smul_zero]
    exact subset_closure ⟨p, hp, 0, le_rfl, zero_smul _ _⟩
  · letI : MetricSpace (Point E) := metricSpace
    let L := chDist (point X) q
    have hL : 0 < L := dist_pos.mpr (hX ▸ hpq)
    have ht : 0 < Real.tanh L := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hL) (Real.cosh_pos _)
    let c := L / Real.tanh L
    have hc : 0 < c := div_pos hL ht
    apply subset_closure
    refine ⟨q, hq, r / c, div_nonneg hr hc.le, ?_⟩
    change (r / c) • chartPush A.1 X.1 ((c : ℂ) • chartValue X q) =
      r • chartPush A.1 X.1 (chartValue X q)
    rw [chartPush_smul, show (c : ℂ) • chartPush A.1 X.1 (chartValue X q) =
      c • chartPush A.1 X.1 (chartValue X q) from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm, smul_smul, div_mul_cancel₀ _ hc.ne']

/-- The closed one-sided tangent cone in any fixed affine chart is
the closure of the nonnegative rays through the actual two-point logs. -/
theorem chart_tangentCone_eq_logCone (A : NegativeUnit E) {Q : Set (Point E)}
    (hQ : ChordConvex Q) {p : Point E} (hp : p ∈ Q) :
    tangentCone (chartImage A Q) (chartValue A p) = positiveLogCone (chartLog A p) Q := by
  let X := chartUnitLift A p
  have hX : point X = p := point_chartUnitLift A p
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro v ⟨f, hf₀, hf, hfQ⟩
    have hf' : Tendsto (fun s : ℝ => s⁻¹ • (f s - chartValue A p)) (𝓝[>] 0) (𝓝 v) := by
      simpa only [slope_def_field, zero_add, hf₀] using hf.tendsto_slope_zero_right
    have hc : Tendsto (fun s => chartDisplacementFactor A X (f s)) (𝓝[>] 0) (𝓝 1) := by
      have h := (chartDisplacementFactor_continuousAt A X).comp_of_eq hf.continuousAt
        (hf₀.trans (congrArg (chartValue A) hX.symm))
      simpa only [Function.comp_apply, hf₀, ← hX, chartDisplacementFactor_at_base] using
        h.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto
        (fun s : ℝ => chartDisplacementFactor A X (f s) • (s⁻¹ • (f s - chartValue A p)))
        (𝓝[>] 0) (𝓝 v) := by
      simpa only [one_smul] using hc.smul hf'
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [hfQ, self_mem_nhdsWithin] with s hs hs₀
    obtain ⟨q, hq, hqf⟩ := hs
    rw [smul_comm, ← hqf, ← hX, ← chartPush_centered_displacement]
    rw [hX]
    exact chartPush_centered_mem_logCone A hp hq (inv_nonneg.mpr (le_of_lt hs₀))
  · apply closure_minimal _ isClosed_closure
    rintro v ⟨q, hq, r, hr, rfl⟩
    have hp' : chartValue A p ∈ chartImage A Q := ⟨p, hp, rfl⟩
    exact smul_mem_tangentCone hp' hr (subset_closure (chartLog_mem_arcVelocities A hQ hp hq))

section ClosedHull

noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- The intersection of the closed geodesically convex sets
containing the generating rays. -/
def closedGeodesicHull (generators : Set (Point E)) : Set (Point E) :=
  {p | ∀ Q : Set (Point E), generators ⊆ Q → IsClosed Q → ChordConvex Q → p ∈ Q}

theorem subset_closedGeodesicHull (generators : Set (Point E)) :
    generators ⊆ closedGeodesicHull generators :=
  fun _ hp _ h _ _ => h hp

theorem isClosed_closedGeodesicHull (generators : Set (Point E)) :
    IsClosed (closedGeodesicHull generators) := by
  apply isClosed_of_closure_subset
  intro p hp Q hgen hclosed hconv
  have hs : closedGeodesicHull generators ⊆ Q := fun _ h => h Q hgen hclosed hconv
  exact closure_minimal hs hclosed hp

theorem closedHull_chordConvex (generators : Set (Point E)) :
    ChordConvex (closedGeodesicHull generators) := by
  intro X U hu ho L hx hy t ht Q hgen hclosed hconv
  exact hconv X U hu ho L (hx Q hgen hclosed hconv) (hy Q hgen hclosed hconv) t ht

theorem chart_closedHull_tangentCone (A : NegativeUnit E) {generators : Set (Point E)}
    {p : Point E} (hp : p ∈ closedGeodesicHull generators) :
    tangentCone (chartImage A (closedGeodesicHull generators)) (chartValue A p) =
      positiveLogCone (chartLog A p) (closedGeodesicHull generators) :=
  chart_tangentCone_eq_logCone A (closedHull_chordConvex generators) hp

end ClosedHull

#print axioms chartLog_mem_arcVelocities
#print axioms chart_tangentCone_eq_logCone
#print axioms chart_closedHull_tangentCone

end KKM.ComplexHyperbolic
