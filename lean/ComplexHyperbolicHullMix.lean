import ComplexHyperbolicHullCone
import ComplexHullFan

/-! Phase-aligned positive joins and their one-sided velocities in
the centered affine chart. -/

open Complex Set Filter
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.ComplexHyperbolic

open TangentChord ComplexHullBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A raw negative representative of a ray in Q. -/
def RepresentsIn (Q : Set (Point E)) (Y : Lift E) : Prop :=
  ∃ y : NegativeUnit E, ∃ a : ℂ, a ≠ 0 ∧ Y = a • y.1 ∧ point y ∈ Q

theorem representsIn_unit {Q : Set (Point E)} (y : NegativeUnit E) (h : point y ∈ Q) :
    RepresentsIn Q y.1 := ⟨y, 1, one_ne_zero, (one_smul ℂ y.1).symm, h⟩

theorem RepresentsIn.smul {Q : Set (Point E)} {Y : Lift E} (h : RepresentsIn Q Y)
    {c : ℂ} (hc : c ≠ 0) : RepresentsIn Q (c • Y) := by
  obtain ⟨y, a, ha, rfl, hy⟩ := h
  exact ⟨y, c * a, mul_ne_zero hc ha, smul_smul _ _ _, hy⟩

theorem representsIn_affine {Q : Set (Point E)} (A : NegativeUnit E) {p : Point E}
    (hp : p ∈ Q) : RepresentsIn Q (A.1 + chartValue A p) := by
  let Y := chartUnitLift A p
  have hY : point Y = p := point_chartUnitLift A p
  have he := chartRep_eq_add_value A Y
  rw [hY] at he
  exact ⟨Y, (chartScale A.1 Y.1)⁻¹, inv_ne_zero (chartScale_ne A Y), he.symm, hY ▸ hp⟩

/-- Phase alignment can absorb a strictly positive factor into the
weight of the second endpoint. -/
noncomputable def phaseMix (P Z : Lift E) (a b : ℝ) : Lift E :=
  (a : ℂ) • P + (((b : ℂ) * (-pair P Z))) • Z

private theorem pair_mul_phase (X Y : NegativeUnit E) {c : ℂ}
    (hc : ‖c‖ = 1) {d : ℝ} (h : pair X.1 Y.1 = -(d : ℂ)) :
    (-pair X.1 (c • Y.1)) • (c • Y.1) = (d : ℂ) • Y.1 := by
  rw [pair_smul_right, h, smul_smul]
  have h1 : c * conj c = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hc, one_pow, ofReal_one]
  congr 1
  linear_combination (d : ℂ) * h1

private theorem phaseMix_unit_mem (Q : Set (Point E)) (hQ : ChordConvex Q)
    (X Y : NegativeUnit E) (hx : point X ∈ Q) (hy : point Y ∈ Q) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : RepresentsIn Q (phaseMix X.1 Y.1 a b) := by
  by_cases hxy : point X = point Y
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val hxy.symm)
    have hc' := norm_factor_of_neg_units (x := Y) (y := X) hc.symm
    have he := pair_mul_phase X X hc' X.property
    refine ⟨X, ((a+b : ℝ) : ℂ), ofReal_ne_zero.mpr (add_pos ha hb).ne', ?_, hx⟩
    unfold phaseMix
    rw [← hc, ← smul_smul, he, ofReal_one, one_smul, ofReal_add, add_smul]
  · obtain ⟨U, hu, ho, hend⟩ := minimizing_chord_lift_from X (point Y) hxy
    let L := chDist (point X) (point Y)
    let Z := lineLift X U hu ho L
    have hz : point Z = point Y := hend
    letI : MetricSpace (Point E) := metricSpace
    have hL : 0 < L := dist_pos.mpr hxy
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val hz.symm)
    have hc' := norm_factor_of_neg_units (x := Y) (y := Z) hc.symm
    have hxz : pair X.1 Z.1 = -(Real.cosh L : ℂ) := by
      simpa only [line_zero, zero_sub, Real.cosh_neg] using line_pair X hu ho 0 L
    have he := pair_mul_phase X Z hc' hxz
    let W := phaseMix X.1 Y.1 a b
    have hW : W = (a : ℂ) • X.1 + ((b * Real.cosh L : ℝ) : ℂ) • Z.1 := by
      change phaseMix X.1 Y.1 a b = _
      unfold phaseMix
      rw [← hc, ← smul_smul, he, ofReal_mul, smul_smul]
    have hw0 : W ≠ 0 := by
      intro hz0
      have hp := congrArg (fun v => (pair v X.1).re) hW
      have hzx : pair Z.1 X.1 = -(Real.cosh L : ℂ) := by
        rw [pair_conj X.1 Z.1, hxz, map_neg, conj_ofReal]
      simp only [hz0, pair_zero_left, zero_re, pair_add_left, pair_smul_left, X.property,
        hzx, add_re, mul_re, ofReal_re, ofReal_im, neg_re, one_re, neg_im, zero_mul, sub_zero] at hp
      nlinarith [mul_pos (mul_pos hb (Real.cosh_pos L)) (Real.cosh_pos L)]
    have hedge : EdgeLift X.1 Z.1 W :=
      ⟨a, b*Real.cosh L, ha.le, (mul_pos hb (Real.cosh_pos L)).le,
        add_pos ha (mul_pos hb (Real.cosh_pos L)), 1, one_ne_zero, by simpa only [one_smul] using hW⟩
    obtain ⟨t, ht, d, hd⟩ := edgeLift_represented_on_segment Real.continuous_sinh Real.sinh_zero
      hL (fun _ h => Real.sinh_pos_iff.mpr h.1) (fun s _ => line_eq_positive_mix X.1 U hL s) hedge
    refine ⟨lineLift X U hu ho t, d, ?_, hd, hQ X U hu ho L hx (hz.symm ▸ hy) t ht⟩
    intro hzero
    exact hw0 (by rw [hd, hzero, zero_smul])

theorem phaseMix_mem (Q : Set (Point E)) (hQ : ChordConvex Q)
    {P Z : Lift E} (hP : RepresentsIn Q P) (hZ : RepresentsIn Q Z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RepresentsIn Q (phaseMix P Z a b) := by
  obtain ⟨X, k, hk, rfl, hX⟩ := hP
  obtain ⟨Y, l, hl, rfl, hY⟩ := hZ
  have he : phaseMix (k • X.1) (l • Y.1) a b =
      k • phaseMix X.1 Y.1 a (b * normSq l) := by
    simp only [phaseMix, pair_smul_left, pair_smul_right, smul_smul, smul_add, ofReal_mul]
    rw [← mul_conj]
    congr 2 <;> ring
  rw [he]
  exact (phaseMix_unit_mem Q hQ X Y hX hY ha (mul_pos hb (normSq_pos.mpr hl))).smul hk

theorem chartValue_horizontal (X : NegativeUnit E) (p : Point E) :
    pair (chartValue X p) X.1 = 0 := (affineCoord X p).property.1

section Closure

noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- The topological closure of a geodesically convex set is
geodesically convex in the global negative-line metric. -/
theorem chordConvex_closure {Q : Set (Point E)} (hQ : ChordConvex Q) :
    ChordConvex (closure Q) := by
  intro X U hu ho L hX hY t ht
  rcases ht.1.eq_or_lt with he | ht₀
  · rw [← he, lineLift_zero]
    exact hX
  rcases ht.2.eq_or_lt with rfl | htL
  · exact hY
  let Y := lineLift X U hu ho L
  let W := lineLift X U hu ho t
  have hL : 0 < L := ht₀.trans htL
  let a := Real.sinh (L - t) / Real.sinh L
  let b := (Real.sinh t / Real.sinh L) / Real.cosh L
  have ha : 0 < a := div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr htL)) (Real.sinh_pos_iff.mpr hL)
  have hb : 0 < b := div_pos
    (div_pos (Real.sinh_pos_iff.mpr ht₀) (Real.sinh_pos_iff.mpr hL)) (Real.cosh_pos L)
  let lift (A : NegativeUnit E) (p : Point E) := A.1 + chartValue A p
  have hlift (A : NegativeUnit E) : Continuous (lift A) :=
    continuous_const.add (continuous_subtype_val.comp (affineCoord_continuous A))
  have hself (A : NegativeUnit E) : lift A (point A) = A.1 := by simp [lift, chartValue_self]
  let M (p : Point E × Point E) := phaseMix (lift X p.1) (lift Y p.2) a b
  have hm : Continuous M := by
    unfold M phaseMix
    exact (continuous_const.smul ((hlift X).comp continuous_fst)).add
      ((continuous_const.mul (continuous_pair.comp
        (((hlift X).comp continuous_fst).prodMk ((hlift Y).comp continuous_snd))).neg).smul
        ((hlift Y).comp continuous_snd))
  have hpw : M (point X, point Y) = W.1 := by
    change phaseMix (lift X (point X)) (lift Y (point Y)) a b = line X.1 U t
    have hXY : pair X.1 Y.1 = -(Real.cosh L : ℂ) := by
      simpa only [Y, line_zero, zero_sub, Real.cosh_neg] using line_pair X hu ho 0 L
    have he : (b : ℂ) * (Real.cosh L : ℂ) = (↑(Real.sinh t / Real.sinh L) : ℂ) := by
      rw [← ofReal_mul]
      exact_mod_cast div_mul_cancel₀ (Real.sinh t / Real.sinh L) (Real.cosh_pos L).ne'
    rw [hself, hself, phaseMix, hXY, neg_neg, he, line_eq_positive_mix X.1 U hL t]
    rfl
  let F := affineVector X ∘ M
  have hF : ContinuousAt F (point X, point Y) := by
    have he (v : Lift E) : affineVector X v = (-pair v X.1)⁻¹ • v - X.1 := by
      rw [affineVector_eq_chartRep, chartRep, chartScale]
    have hp : Continuous (fun v : Lift E => -pair v X.1) :=
      (continuous_pair.comp (continuous_id.prodMk continuous_const)).neg
    have hc := ((hp.continuousAt (x := W.1)).inv₀ (neg_ne_zero.mpr (pair_ne_zero X W))).smul
      (continuousAt_id (x := W.1))
    have hv : ContinuousAt (affineVector X) W.1 := by
      rw [show affineVector X = fun v => (-pair v X.1)⁻¹ • v - X.1 from funext he]
      exact hc.sub continuousAt_const
    exact hv.comp_of_eq hm.continuousAt hpw
  have hmapped : MapsTo F (Q ×ˢ Q) (chartImage X Q) := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    obtain ⟨Y', k, hk, he, hy⟩ := phaseMix_mem Q hQ
      (representsIn_affine X hp) (representsIn_affine Y hq) ha hb
    exact ⟨point Y', hy, by
      change chartValue X (point Y') = affineVector X (M (p, q))
      rw [chartValue, affineCoord_point, show M (p,q) = _ from he, affineVector_smul X hk]⟩
  have hpair : (point X, point Y) ∈ closure (Q ×ˢ Q) := by
    rw [closure_prod_eq]
    exact ⟨hX, hY⟩
  have himg := closure_mono hmapped.image_subset (mem_closure_image hF hpair)
  change F (point X, point Y) ∈ _ at himg
  rw [show F (point X, point Y) = chartValue X (point W) by
    change affineVector X (M (point X, point Y)) = _
    rw [hpw, chartValue, affineCoord_point]] at himg
  have hi : Topology.IsInducing (chartValue X) :=
    Topology.IsInducing.subtypeVal.comp (affineChart X).isEmbedding.isInducing
  exact (hi.closure_eq_preimage_closure_image Q).symm ▸ himg

/-- The ordinary geodesic hull, characterized by its containing
geodesically convex sets. -/
def ordinaryGeodesicHull (generators : Set (Point E)) : Set (Point E) :=
  {p | ∀ Q : Set (Point E), generators ⊆ Q → ChordConvex Q → p ∈ Q}

theorem closure_ordinaryGeodesicHull (generators : Set (Point E)) :
    closure (ordinaryGeodesicHull generators) = closedGeodesicHull generators := by
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_closedGeodesicHull generators)
    exact fun p hp Q hgen _ hconv => hp Q hgen hconv
  · have hconv : ChordConvex (ordinaryGeodesicHull generators) := by
      intro X U hu ho L hx hy t ht Q hgen hQ
      exact hQ X U hu ho L (hx Q hgen hQ) (hy Q hgen hQ) t ht
    intro p hp
    exact hp _ (fun _ hx => subset_closure (fun _ hgen _ => hgen hx))
      isClosed_closure (chordConvex_closure hconv)

theorem chart_ordinaryHull_closure_tangentCone (A : NegativeUnit E)
    {generators : Set (Point E)} {p : Point E} (hp : p ∈ closure (ordinaryGeodesicHull generators)) :
    tangentCone (chartImage A (closure (ordinaryGeodesicHull generators))) (chartValue A p) =
      PositiveTangentCone.positiveLogCone (chartLog A p) (closure (ordinaryGeodesicHull generators)) := by
  rw [closure_ordinaryGeodesicHull] at hp ⊢
  exact chart_closedHull_tangentCone A hp

end Closure

theorem chart_arc_horizontal (X : NegativeUnit E) {Q : Set (Point E)} {v : Lift E}
    (hv : v ∈ arcVelocities (chartImage X Q) 0) : pair v X.1 = 0 := by
  obtain ⟨f, hf₀, hf, hfQ⟩ := hv
  have hg := pair_hasDerivAt_first hf X.1
  have hlim : Tendsto (fun s : ℝ => s⁻¹ • pair (f s) X.1) (𝓝[>] 0) (𝓝 (pair v X.1)) := by
    simpa only [slope_def_field, hf₀, pair_zero_left, zero_add, sub_zero] using hg.tendsto_slope_zero_right
  have he : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[>] 0] (fun s => s⁻¹ • pair (f s) X.1) := by
    filter_upwards [hfQ] with s hs
    obtain ⟨p, _, hp⟩ := hs
    rw [← hp, chartValue_horizontal, smul_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he)

theorem chart_tangentCone_horizontal (X : NegativeUnit E) {Q : Set (Point E)} :
    tangentCone (chartImage X Q) 0 ⊆ {v | pair v X.1 = 0} := by
  apply closure_minimal (fun _ hv => chart_arc_horizontal X hv)
  exact isClosed_eq (continuous_pair.comp (continuous_id.prodMk continuous_const)) continuous_const

private theorem pair_hasDerivAt_both {f g : ℝ → Lift E} {v w : Lift E} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s => pair (f s) (g s)) (pair v (g t) + pair (f t) w) t := by
  have hf₁ := (ContinuousLinearMap.fst ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t hf
  have hf₂ := (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t hf
  have hg₁ := (ContinuousLinearMap.fst ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t hg
  have hg₂ := (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t hg
  have hd := (hg₂.inner ℂ hf₂).sub (hf₁.mul
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg₁))
  change HasDerivAt (fun s => pair (f s) (g s))
    (⟪(g t).2, v.2⟫_ℂ + ⟪w.2, (f t).2⟫_ℂ -
      (v.1 * conj (g t).1 + (f t).1 * conj w.1)) t at hd
  convert hd using 1
  simp only [pair]
  ring

/-- A raw lift curve can be projected to a one-sided chart arc;
the derivative kills the component in the current negative line. -/
theorem center_arc_of_raw {Q : Set (Point E)} (X : NegativeUnit E)
    {f : ℝ → Lift E} {c : ℂ} (hc : c ≠ 0) (hf₀ : f 0 = c • X.1)
    {D : Lift E} (hf : HasDerivAt f D 0)
    (hfQ : ∀ᶠ s in 𝓝[>] (0 : ℝ), RepresentsIn Q (f s)) :
    c⁻¹ • horizontalProjection X.1 D ∈ arcVelocities (chartImage X Q) 0 := by
  have hscale : chartScale X.1 (f 0) = c := by rw [hf₀, chartScale_smul]; simp [chartScale, X.property]
  have hre : chartRep X.1 (f 0) = X.1 := by
    rw [chartRep, hscale, hf₀, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h := (chartRep_raw_hasDerivAt (A := X) hf (by rwa [hscale])).sub_const X.1
  refine ⟨fun s => affineVector X (f s), ?_, ?_, ?_⟩
  · change affineVector X (f 0) = 0
    rw [affineVector_eq_chartRep, hre, sub_self]
  · have he : chartPush X.1 (f 0) D = c⁻¹ • horizontalProjection X.1 D := by
      rw [chartPush, hscale, hre, chartScale, neg_smul, sub_neg_eq_add, horizontalProjection]
    rw [he] at h
    simpa only [affineVector_eq_chartRep] using h
  · filter_upwards [hfQ] with s hs
    obtain ⟨y, k, hk, he, hy⟩ := hs
    exact ⟨point y, hy, by rw [chartValue, affineCoord_point, he, affineVector_smul X hk]⟩

/-- Taking a positive join of two centered arcs gives the
arithmetic mean of their velocities at the common base point. -/
theorem chart_arc_midpoint {Q : Set (Point E)} (hQ : ChordConvex Q) (X : NegativeUnit E)
    {v w : Lift E} (hv : v ∈ arcVelocities (chartImage X Q) 0)
    (hw : w ∈ arcVelocities (chartImage X Q) 0) :
    (2 : ℝ)⁻¹ • (v + w) ∈ arcVelocities (chartImage X Q) 0 := by
  have hvo := chart_arc_horizontal X hv
  have hwo := chart_arc_horizontal X hw
  obtain ⟨f, hf₀, hf, hfQ⟩ := hv
  obtain ⟨g, hg₀, hg, hgQ⟩ := hw
  let P := fun s => X.1 + f s
  let Z := fun s => X.1 + g s
  have hp₀ : P 0 = X.1 := by simp [P, hf₀]
  have hz₀ : Z 0 = X.1 := by simp [Z, hg₀]
  have hp : HasDerivAt P v 0 := hf.const_add _
  have hz : HasDerivAt Z w 0 := hg.const_add _
  have hcoeff₀ : -pair (P 0) (Z 0) = 1 := by rw [hp₀, hz₀, X.property, neg_neg]
  have hcoeff : HasDerivAt (fun s => -pair (P s) (Z s)) 0 0 := by
    have hh : pair X.1 w = 0 := by rw [pair_conj w X.1, hwo, map_zero]
    simpa only [hp₀, hz₀, hvo, hh, add_zero, neg_zero] using (pair_hasDerivAt_both hp hz).neg
  have hder : HasDerivAt (fun s => phaseMix (P s) (Z s) 1 1) (v + w) 0 := by
    simpa only [phaseMix, ofReal_one, one_smul, one_mul, hcoeff₀, zero_smul, add_zero] using
      hp.add (hcoeff.smul hz)
  have hbase : phaseMix (P 0) (Z 0) 1 1 = (2 : ℂ) • X.1 := by
    simp only [phaseMix, ofReal_one, one_smul, one_mul, hp₀, hz₀, X.property, neg_neg, two_smul]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), RepresentsIn Q (phaseMix (P s) (Z s) 1 1) := by
    filter_upwards [hfQ, hgQ] with s hs ht
    obtain ⟨p, hp, hp'⟩ := hs
    obtain ⟨q, hq, hq'⟩ := ht
    exact phaseMix_mem Q hQ
      (show RepresentsIn Q (P s) by simpa only [P, hp'] using representsIn_affine X hp)
      (show RepresentsIn Q (Z s) by simpa only [Z, hq'] using representsIn_affine X hq)
      zero_lt_one zero_lt_one
  have hh := center_arc_of_raw X (by norm_num : (2 : ℂ) ≠ 0) hbase hder hmem
  have he : horizontalProjection X.1 (v + w) = v + w := by
    simp only [horizontalProjection, pair_add_left, hvo, hwo, add_zero, zero_smul]
  rw [he] at hh
  convert hh using 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  norm_num

theorem chart_tangentCone_add {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q)
    {v w : Lift E} (hv : v ∈ tangentCone (chartImage X Q) 0)
    (hw : w ∈ tangentCone (chartImage X Q) 0) :
    v + w ∈ tangentCone (chartImage X Q) 0 := by
  let K := tangentCone (chartImage X Q) 0
  let A := arcVelocities (chartImage X Q) 0
  have h0 : (0 : Lift E) ∈ chartImage X Q := ⟨point X, hx, chartValue_self X⟩
  have hmaps : MapsTo (fun pq : Lift E × Lift E => pq.1 + pq.2) (A ×ˢ A) K := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    change p + q ∈ K
    have hh := smul_mem_tangentCone h0 (by norm_num : (0 : ℝ) ≤ 2)
      (subset_closure (chart_arc_midpoint hQ X hp hq))
    rwa [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hh
  have hclosed : IsClosed ((fun pq : Lift E × Lift E => pq.1 + pq.2) ⁻¹' K) :=
    (tangentCone_closed _ _).preimage (continuous_fst.add continuous_snd)
  have hpair : (v, w) ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq]
    exact ⟨hv, hw⟩
  exact closure_minimal hmaps hclosed hpair

/-- The derivative of a two-sided ray curve, in both orientations. -/
theorem center_lineality_of_raw {Q : Set (Point E)} (X : NegativeUnit E)
    {f : ℝ → Lift E} {c : ℂ} (hc : c ≠ 0) (hf₀ : f 0 = c • X.1)
    {D : Lift E} (hf : HasDerivAt f D 0)
    (hfQ : ∀ᶠ s in 𝓝 (0 : ℝ), RepresentsIn Q (f s)) :
    c⁻¹ • horizontalProjection X.1 D ∈ tangentCone (chartImage X Q) 0 ∧
      -(c⁻¹ • horizontalProjection X.1 D) ∈ tangentCone (chartImage X Q) 0 := by
  constructor
  · exact subset_closure (center_arc_of_raw X hc hf₀ hf (hfQ.filter_mono nhdsWithin_le_nhds))
  · have hn : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hD : HasDerivAt (fun s => f (-s)) (-D) 0 := by
      simpa only [neg_smul, one_smul] using hf.scomp_of_eq 0 hn (neg_zero).symm
    have hQ' : ∀ᶠ s in 𝓝[>] (0 : ℝ), RepresentsIn Q (f (-s)) := by
      have ht : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_zero] using hn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ht.eventually hfQ
    have h := center_arc_of_raw X hc (f := fun s => f (-s)) (by simpa only [neg_zero]) hD hQ'
    have he : horizontalProjection X.1 (-D) = -horizontalProjection X.1 D := by
      unfold horizontalProjection
      rw [show pair (-D) X.1 = -pair D X.1 by
        simpa only [neg_one_smul, neg_mul, one_mul] using pair_smul_left (-1) D X.1,
        neg_smul, neg_add]
    rw [he, smul_neg] at h
    exact subset_closure h

theorem phaseMix_hasDerivAt_right {Z : ℝ → Lift E} {T : Lift E} {t : ℝ}
    (hZ : HasDerivAt Z T t) (P : Lift E) (a b : ℝ) :
    HasDerivAt (fun s => phaseMix P (Z s) a b)
      (((b : ℂ) * (-pair P (Z t))) • T + ((b : ℂ) * (-pair P T)) • Z t) t := by
  exact (((pair_hasDerivAt_second hZ P).neg.const_mul (b : ℂ)).smul hZ).const_add _

/-- Vary the foot of a positive join while keeping its anchor fixed.
The two oriented fan velocities belong to the actual chart cone. -/
theorem phaseMix_fan_lineality {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) {P : Lift E} (hP : RepresentsIn Q P)
    {Z : ℝ → Lift E} {T : Lift E} (hZ : HasDerivAt Z T 0)
    (hZQ : ∀ᶠ s in 𝓝 (0 : ℝ), RepresentsIn Q (Z s))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℂ} (hc : c ≠ 0)
    (hX : phaseMix P (Z 0) a b = c • X.1) :
    let V := c⁻¹ • horizontalProjection X.1
      (((b : ℂ) * (-pair P (Z 0))) • T + ((b : ℂ) * (-pair P T)) • Z 0)
    V ∈ tangentCone (chartImage X Q) 0 ∧ -V ∈ tangentCone (chartImage X Q) 0 := by
  apply center_lineality_of_raw X hc hX (phaseMix_hasDerivAt_right hZ P a b)
  filter_upwards [hZQ] with s hs
  exact phaseMix_mem Q hQ hP hs ha hb

/-- Direction obtained by changing the foot with the anchor moved
by `δ` towards it. The same point of the open fan is retained. -/
theorem displaced_anchor_fan_lineality {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) {B : Lift E} (hB : RepresentsIn Q B)
    (Z : NegativeUnit E) {z : ℝ → Lift E} {T : Lift E}
    (hz : z 0 = Z.1) (hT : HasDerivAt z T 0)
    (hzQ : ∀ᶠ s in 𝓝 (0 : ℝ), RepresentsIn Q (z s))
    {d a g δ c : ℝ} (hd : 0 < d) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hg : a * δ < g) (hc : 0 < c)
    (hBZ : pair B Z.1 = -(d : ℂ)) (hZT : pair Z.1 T = 0)
    (hX : (a : ℂ) • B + (g : ℂ) • Z.1 = (c : ℂ) • X.1) :
    let V := horizontalProjection X.1 (T - (pair B T / ((d + δ : ℝ) : ℂ)) • Z.1)
    V ∈ tangentCone (chartImage X Q) 0 ∧ -V ∈ tangentCone (chartImage X Q) 0 := by
  let P := B + (δ : ℂ) • Z.1
  let b := (g - a * δ) / (d + δ)
  have hdδ := add_pos_of_pos_of_nonneg hd hδ
  have hb : 0 < b := div_pos (sub_pos.mpr hg) hdδ
  have hz0 : RepresentsIn Q Z.1 := hz ▸ hzQ.self_of_nhds
  have hP : RepresentsIn Q P := by
    rcases hδ.eq_or_lt with he | he
    · simpa [P, ← he] using hB
    · have h := phaseMix_mem Q hQ hB hz0 zero_lt_one (div_pos he hd)
      have hδd : (δ : ℂ) / (d : ℂ) * (d : ℂ) = (δ : ℂ) :=
        div_mul_cancel₀ _ (ofReal_ne_zero.mpr hd.ne')
      simpa only [phaseMix, ofReal_one, one_smul, hBZ, neg_neg, ofReal_div, hδd, P] using h
  have hPZ : -pair P Z.1 = ((d + δ : ℝ) : ℂ) := by
    simp only [P, pair_add_left, pair_smul_left, hBZ, Z.property, mul_neg, mul_one, ofReal_add]
    ring
  have hPT : pair P T = pair B T := by
    simp only [P, pair_add_left, pair_smul_left, hZT, mul_zero, add_zero]
  have hmul : b * (d + δ) = g - a * δ := div_mul_cancel₀ _ hdδ.ne'
  have hmul' : (b : ℂ) * ((d + δ : ℝ) : ℂ) = ((g - a * δ : ℝ) : ℂ) := by
    rw [← ofReal_mul, hmul]
  have hf : phaseMix P (z 0) a b = (c : ℂ) • X.1 := by
    rw [hz, phaseMix, hPZ, hmul']
    dsimp only [P]
    rw [smul_add, add_assoc, smul_smul, ← add_smul, ← ofReal_mul,
      ← ofReal_add, add_sub_cancel, hX]
  have h := phaseMix_fan_lineality hQ X hP hT hzQ ha hb (ofReal_ne_zero.mpr hc.ne') hf
  dsimp only at h ⊢
  rw [hz, hPZ, hPT, hmul'] at h
  let r := g - a * δ
  let V := T - (pair B T / ((d + δ : ℝ) : ℂ)) • Z.1
  have hder : (r : ℂ) • T + ((b : ℂ) * (-pair B T)) • Z.1 = (r : ℂ) • V := by
    dsimp only [V]
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    change _ = -((↑(g - a * δ) : ℂ) * (pair B T / ↑(d + δ)))
    rw [← hmul']
    let D : ℂ := ↑(d + δ)
    have hD : D ≠ 0 := ofReal_ne_zero.mpr hdδ.ne'
    change (b : ℂ) * (-pair B T) = -(((b : ℂ) * D) * (pair B T / D))
    rw [show ((b : ℂ) * D) * (pair B T / D) =
      (b : ℂ) * (pair B T * (D * D⁻¹)) by rw [div_eq_mul_inv]; ring,
      mul_inv_cancel₀ hD, mul_one, mul_neg]
  have hproj : horizontalProjection X.1 ((r : ℂ) • V) =
      (r : ℂ) • horizontalProjection X.1 V := by
    simp only [horizontalProjection, pair_smul_left, smul_add, smul_smul]
  rw [hder, hproj, smul_smul, ← ofReal_inv, ← ofReal_mul] at h
  have hs : ((↑(c⁻¹ * r) : ℂ) • horizontalProjection X.1 V) =
      (c⁻¹ * r) • horizontalProjection X.1 V :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) (c⁻¹ * r) _).symm
  rw [hs] at h
  have hp : (0 : Lift E) ∈ chartImage X Q := by
    obtain ⟨Y, k, hk, he, hy⟩ := phaseMix_mem Q hQ hP hz0 ha hb
    have he' : phaseMix P Z.1 a b = (c : ℂ) • X.1 := by rwa [hz] at hf
    have hY : point X = point Y := by
      apply Subtype.ext
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨(c : ℂ)⁻¹ * k, ?_⟩
      calc
        ((c : ℂ)⁻¹ * k) • Y.1 = (c : ℂ)⁻¹ • phaseMix P Z.1 a b := by rw [he, smul_smul]
        _ = X.1 := by rw [he', smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hc.ne'), one_smul]
    exact ⟨point X, hY ▸ hy, chartValue_self X⟩
  have hpos : 0 < c⁻¹ * r := mul_pos (inv_pos.mpr hc) (sub_pos.mpr hg)
  have h₁ := smul_mem_tangentCone hp (inv_nonneg.mpr hpos.le) h.1
  have h₂ := smul_mem_tangentCone hp (inv_nonneg.mpr hpos.le) h.2
  rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h₁
  rw [← smul_neg, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h₂
  exact ⟨h₁, h₂⟩

/-- A radial weight variation stays on the old minimizing chord. -/
theorem radial_fan_lineality {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) {B Z : Lift E} (hB : RepresentsIn Q B) (hZ : RepresentsIn Q Z)
    {d a g c : ℝ} (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) (hc : 0 < c)
    (hBZ : pair B Z = -(d : ℂ))
    (hX : (a : ℂ) • B + (g : ℂ) • Z = (c : ℂ) • X.1) :
    horizontalProjection X.1 Z ∈ tangentCone (chartImage X Q) 0 ∧
      -horizontalProjection X.1 Z ∈ tangentCone (chartImage X Q) 0 := by
  let f := fun s : ℝ => (a : ℂ) • B + ((g + c*s : ℝ) : ℂ) • Z
  have hf₀ : f 0 = (c : ℂ) • X.1 := by simpa only [f, mul_zero, add_zero] using hX
  have hcoef : HasDerivAt (fun s : ℝ => g + c*s) c 0 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add g
  have hd' : HasDerivAt f ((c : ℂ) • Z) 0 :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcoef).smul_const Z).const_add _
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, 0 < g + c*s := by
    have hh := hcoef.continuousAt.eventually (Ioi_mem_nhds (show 0 < g+c*0 by simpa using hg))
    exact hh
  have hmem : ∀ᶠ s : ℝ in 𝓝 0, RepresentsIn Q (f s) := by
    filter_upwards [hsmall] with s hs
    have he : ((g + c*s : ℝ) : ℂ) / (d : ℂ) * (d : ℂ) = ((g + c*s : ℝ) : ℂ) :=
      div_mul_cancel₀ _ (ofReal_ne_zero.mpr hd.ne')
    simpa only [f, phaseMix, hBZ, neg_neg, ofReal_div, he] using
      phaseMix_mem Q hQ hB hZ ha (div_pos hs hd)
  have hr := center_lineality_of_raw X (ofReal_ne_zero.mpr hc.ne') hf₀ hd' hmem
  have he : (c : ℂ)⁻¹ • horizontalProjection X.1 ((c : ℂ) • Z) =
      horizontalProjection X.1 Z := by
    simp only [horizontalProjection, pair_smul_left, smul_add, smul_smul,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr hc.ne'), one_smul,
      ← mul_assoc, one_mul]
  simpa only [he] using hr

private theorem pair_project_horizontal {X N : Lift E} (h : pair X N = 0) (v : Lift E) :
    pair (horizontalProjection X v) N = pair v N := by
  simp only [horizontalProjection, pair_add_left, pair_smul_left, h, mul_zero, add_zero]

/-- The two-sided directions of the centered cone form a real subspace. -/
noncomputable def chartLineality {Q : Set (Point E)} (hQ : ChordConvex Q) (X : NegativeUnit E)
    (hx : point X ∈ Q) : Submodule ℝ (Lift E) where
  carrier := {v | v ∈ tangentCone (chartImage X Q) 0 ∧ -v ∈ tangentCone (chartImage X Q) 0}
  zero_mem' := by
    have hz := zero_mem_tangentCone (show (0 : Lift E) ∈ chartImage X Q from
      ⟨point X, hx, chartValue_self X⟩)
    exact ⟨hz, by simpa only [neg_zero] using hz⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨chart_tangentCone_add hQ X hx hp.1 hq.1,
      by simpa only [neg_add] using chart_tangentCone_add hQ X hx hp.2 hq.2⟩
  smul_mem' := by
    intro r v hv
    have hz : (0 : Lift E) ∈ chartImage X Q := ⟨point X, hx, chartValue_self X⟩
    rcases le_or_gt 0 r with hr | hr
    · exact ⟨smul_mem_tangentCone hz hr hv.1,
        by simpa only [smul_neg] using smul_mem_tangentCone hz hr hv.2⟩
    · exact ⟨by simpa only [neg_smul, smul_neg, neg_neg] using
          smul_mem_tangentCone hz (neg_nonneg.mpr hr.le) hv.2,
        by simpa only [neg_smul] using smul_mem_tangentCone hz (neg_nonneg.mpr hr.le) hv.1⟩

private theorem complex_smul_mem_of_im_ne {L : Submodule ℝ (Lift E)} {v : Lift E} {z : ℂ}
    (hv : v ∈ L) (hz : z • v ∈ L) (hi : z.im ≠ 0) (w : ℂ) : w • v ∈ L := by
  have hr (r : ℝ) (u : Lift E) (hu : u ∈ L) : (r : ℂ) • u ∈ L := by
    exact (show r • u = (r : ℂ) • u from RCLike.real_smul_eq_coe_smul (K := ℂ) r u) ▸
      L.smul_mem r hu
  have him : (z.im : ℂ) • (I • v) ∈ L := by
    have he : ((z.im : ℂ) * I) = z - (z.re : ℂ) := by
      apply Complex.ext <;> simp [mul_re, mul_im]
    simpa only [smul_smul, he, sub_smul] using L.sub_mem hz (hr z.re v hv)
  have hI : I • v ∈ L := by
    simpa only [smul_smul, ← mul_assoc, ← ofReal_inv, ← ofReal_mul,
      inv_mul_cancel₀ hi, ofReal_one, one_mul]
      using hr z.im⁻¹ _ him
  have he : (w.re : ℂ) + (w.im : ℂ) * I = w := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  simpa only [smul_smul, ← add_smul, he] using L.add_mem (hr w.re _ hv) (hr w.im _ hI)

/-- At a non-real open fan point the lineality contains the
projected complex radial line and the projected real foot direction. -/
theorem fan_plane_mem_chartLineality {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {B : Lift E} (hB : RepresentsIn Q B)
    (Z : NegativeUnit E) {z : ℝ → Lift E} {T : Lift E}
    (hz : z 0 = Z.1) (hT : HasDerivAt z T 0)
    (hzQ : ∀ᶠ s in 𝓝 (0 : ℝ), RepresentsIn Q (z s))
    {d a g c : ℝ} (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) (hc : 0 < c)
    (hBZ : pair B Z.1 = -(d : ℂ)) (hZT : pair Z.1 T = 0) (hBT : (pair B T).im ≠ 0)
    (hX : (a : ℂ) • B + (g : ℂ) • Z.1 = (c : ℂ) • X.1) :
    (∀ w : ℂ, w • horizontalProjection X.1 Z.1 ∈ chartLineality hQ X hx) ∧
    horizontalProjection X.1 T ∈ chartLineality hQ X hx := by
  let K := chartLineality hQ X hx
  let V := horizontalProjection X.1 Z.1
  let W := horizontalProjection X.1 T
  have hz0 : RepresentsIn Q Z.1 := hz ▸ hzQ.self_of_nhds
  have hv : V ∈ K := radial_fan_lineality hQ X hB hz0 hd ha hg hc hBZ hX
  let δ := g / (2*a)
  have hδ : 0 < δ := div_pos hg (mul_pos (by norm_num) ha)
  have hag : a*δ < g := by
    have he : a*δ = g/2 := by dsimp [δ]; field_simp [ha.ne']; ring
    linarith
  have hdδ : 0 < d + δ := add_pos hd hδ
  have hdisp {x : ℝ} (hx₀ : 0 ≤ x) (hxg : a*x < g) :
      W - (pair B T / ((d+x : ℝ) : ℂ)) • V ∈ K := by
    have h := displaced_anchor_fan_lineality hQ X hB Z hz hT hzQ hd ha hx₀ hxg hc hBZ hZT hX
    have he (k : ℂ) : horizontalProjection X.1 (T - k • Z.1) = W - k • V := by
      simp only [W, V, horizontalProjection, pair_sub_left, pair_smul_left,
        sub_smul, smul_add, smul_smul]
      abel
    rw [he] at h
    exact h
  have h₀ := hdisp (le_refl (0 : ℝ)) (by simpa only [mul_zero] using hg)
  rw [add_zero] at h₀
  have h₁ := hdisp hδ.le hag
  let k := pair B T / (d : ℂ) - pair B T / ((d+δ : ℝ) : ℂ)
  have hkv : k • V ∈ K := by
    have hh := K.sub_mem h₁ h₀
    rwa [show (W - (pair B T / ((d+δ : ℝ) : ℂ)) • V) - (W - (pair B T / (d : ℂ)) • V)
      = k • V by dsimp only [k]; rw [sub_smul]; abel] at hh
  have hk : k.im ≠ 0 := by
    intro he
    dsimp only [k] at he
    rw [sub_im, div_ofReal_im, div_ofReal_im] at he
    have he' : (pair B T).im * δ = 0 := by
      field_simp [hd.ne', hdδ.ne'] at he
      linear_combination he
    exact hBT ((mul_eq_zero.mp he').resolve_right hδ.ne')
  have hline := complex_smul_mem_of_im_ne hv hkv hk
  refine ⟨hline, ?_⟩
  have hW := K.add_mem h₀ (hline (pair B T / (d : ℂ)))
  rwa [sub_add_cancel] at hW

/-- Saturate a horizontal wall to the inward half-space using one
strictly positive test direction and properness in the horizontal space. -/
theorem chart_halfspace_of_wall {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) (N : Lift E)
    (hwall : ∀ v : Lift E, pair v X.1 = 0 → (pair v N).re = 0 →
      v ∈ chartLineality hQ X hx)
    (hproper : tangentCone (chartImage X Q) 0 ≠ {v | pair v X.1 = 0})
    {w : Lift E} (hw : w ∈ tangentCone (chartImage X Q) 0) (hwpos : 0 < (pair w N).re) :
    tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re} := by
  classical
  let K := tangentCone (chartImage X Q) 0
  have hz : (0 : Lift E) ∈ chartImage X Q := ⟨point X, hx, chartValue_self X⟩
  have hpair (s : ℝ) (v u : Lift E) : pair (s • v) u = (s : ℂ) * pair v u := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), pair_smul_left]
    rfl
  have hside (u : Lift E) (hu : u ∈ K) (hun : (pair u N).re ≠ 0)
      (v : Lift E) (hvo : pair v X.1 = 0) (hs : 0 ≤ (pair v N).re / (pair u N).re) :
      v ∈ K := by
    let s := (pair v N).re / (pair u N).re
    have hv : pair (v - s • u) X.1 = 0 := by
      rw [pair_sub_left, hpair, hvo, chart_tangentCone_horizontal X hu, mul_zero, sub_zero]
    have hn : (pair (v - s • u) N).re = 0 := by
      rw [pair_sub_left, hpair, sub_re, re_ofReal_mul, div_mul_cancel₀ _ hun, sub_self]
    have hm := chart_tangentCone_add hQ X hx (hwall _ hv hn).1 (smul_mem_tangentCone hz hs hu)
    rwa [sub_add_cancel] at hm
  have hpositive : {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re} ⊆ K := by
    intro v hv
    exact hside w hw hwpos.ne' v hv.1 (div_nonneg hv.2 hwpos.le)
  apply Subset.antisymm _ hpositive
  intro u hu
  refine ⟨chart_tangentCone_horizontal X hu, ?_⟩
  by_contra! hnegative
  apply hproper
  refine Subset.antisymm (chart_tangentCone_horizontal X) ?_
  intro v hv
  rcases le_or_gt 0 (pair v N).re with h | h
  · exact hpositive ⟨hv, h⟩
  · exact hside u hu hnegative.ne v hv (div_pos_of_neg_of_neg h hnegative).le

/-- The fan derivatives supply the entire wall when the two
horizontal complex directions span and the normal is aligned. -/
theorem fan_wall_mem_chartLineality {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {V W N : Lift E}
    (hV : ∀ w : ℂ, w • V ∈ chartLineality hQ X hx) (hW : W ∈ chartLineality hQ X hx)
    (hspan : ∀ v : Lift E, pair v X.1 = 0 → ∃ a b : ℂ, v = a • V + b • W)
    (hVN : pair V N = 0) (hWN : (pair W N).re = 0) (hWi : (pair W N).im ≠ 0) :
    ∀ v : Lift E, pair v X.1 = 0 → (pair v N).re = 0 → v ∈ chartLineality hQ X hx := by
  intro v hv hN
  obtain ⟨a, b, rfl⟩ := hspan v hv
  simp only [pair_add_left, pair_smul_left, hVN, mul_zero, zero_add, mul_re, hWN,
    zero_sub, neg_eq_zero] at hN
  have hb : b.im = 0 := (mul_eq_zero.mp hN).resolve_right hWi
  have he : (b.re : ℂ) = b := Complex.ext rfl hb.symm
  apply (chartLineality hQ X hx).add_mem (hV a)
  exact (show b.re • W = b • W by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact congrArg (fun k : ℂ => k • W) he) ▸
      (chartLineality hQ X hx).smul_mem b.re hW

/-- A horizontal inward support of the actual cone at an open fan
point is Hermitian-orthogonal to the original radial chord plane,
and real-orthogonal to the foot derivative. -/
theorem support_aligns_with_fan {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {B : Lift E} (hB : RepresentsIn Q B)
    (Z : NegativeUnit E) {z : ℝ → Lift E} {T : Lift E}
    (hz : z 0 = Z.1) (hT : HasDerivAt z T 0)
    (hzQ : ∀ᶠ s in 𝓝 (0 : ℝ), RepresentsIn Q (z s))
    {d a g c : ℝ} (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) (hc : 0 < c)
    (hBZ : pair B Z.1 = -(d : ℂ)) (hZT : pair Z.1 T = 0)
    (hBT : (pair B T).im ≠ 0)
    (hX : (a : ℂ) • B + (g : ℂ) • Z.1 = (c : ℂ) • X.1)
    {N : Lift E} (hNX : pair N X.1 = 0)
    (hN : ∀ v ∈ tangentCone (chartImage X Q) 0, 0 ≤ (pair v N).re) :
    pair B N = 0 ∧ pair Z.1 N = 0 ∧ (pair T N).re = 0 := by
  have hXN : pair X.1 N = 0 := by rw [pair_conj N X.1, hNX, map_zero]
  have htight (v : Lift E) (hv : v ∈ tangentCone (chartImage X Q) 0 ∧
      -v ∈ tangentCone (chartImage X Q) 0) : (pair v N).re = 0 := by
    have hp := hN _ hv.1
    have hn := hN _ hv.2
    rw [← neg_one_smul ℂ v, pair_smul_left, neg_mul, one_mul, neg_re] at hn
    linarith
  obtain ⟨hV, hW⟩ := fan_plane_mem_chartLineality hQ X hx hB Z hz hT hzQ
    hd ha hg hc hBZ hZT hBT hX
  have hZR := htight _ (hV 1)
  rw [one_smul, pair_project_horizontal hXN] at hZR
  have hZI := htight _ (hV I)
  rw [pair_smul_left, pair_project_horizontal hXN] at hZI
  have hZIm : (pair Z.1 N).im = 0 := by
    simpa only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_eq_zero] using hZI
  have hZ : pair Z.1 N = 0 := Complex.ext hZR hZIm
  have hB' : pair B N = 0 := by
    have he := congrArg (fun v => pair v N) hX
    simp only [pair_add_left, pair_smul_left, hZ, hXN, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (ofReal_ne_zero.mpr ha.ne')
  exact ⟨hB', hZ, by simpa only [pair_project_horizontal hXN] using htight _ hW⟩

#print axioms phaseMix_mem
#print axioms closure_ordinaryGeodesicHull
#print axioms chart_ordinaryHull_closure_tangentCone
#print axioms center_arc_of_raw
#print axioms chart_tangentCone_add
#print axioms phaseMix_fan_lineality
#print axioms displaced_anchor_fan_lineality
#print axioms fan_plane_mem_chartLineality
#print axioms chart_halfspace_of_wall
#print axioms fan_wall_mem_chartLineality
#print axioms support_aligns_with_fan

end KKM.ComplexHyperbolic
