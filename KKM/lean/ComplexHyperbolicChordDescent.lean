import ComplexHyperbolicFanHalfspace
import ComplexHullTransportedPolar

/-! Pullback of an actual boundary support through a positive join with a
fixed anchor on a hyperbolic chord. -/

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace KKM.ComplexHyperbolic

open TangentChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- A pulled-back horizontal polar can be tested on the closed
centered chart cone. The vector need not have unit length. -/
def CenteredPolar (Q : Set (Point E)) (X : NegativeUnit E) (N : Lift E) : Prop :=
  ∀ v ∈ tangentCone (chartImage X Q) 0, 0 ≤ (pair v N).re

private theorem pair_with_horizontalProjection {X N : Lift E} (h : pair X N = 0) (v : Lift E) :
    pair (horizontalProjection X v) N = pair v N := by
  simp only [horizontalProjection, pair_add_left, pair_smul_left, h, mul_zero, add_zero]

@[simp] private theorem pair_neg_second (u v : Lift E) : pair u (-v) = -pair u v := by
  rw [← neg_one_smul ℂ v, pair_smul_right, map_neg, map_one, neg_mul, one_mul]

private theorem velocity_eq_line (X U : Lift E) (t : ℝ) :
    velocity X U t = line U X t := by simp only [velocity, line, add_comm]

theorem centeredPolar_of_arc {Q : Set (Point E)} (X : NegativeUnit E) (N : Lift E)
    (h : ∀ v ∈ arcVelocities (chartImage X Q) 0, 0 ≤ (pair v N).re) :
    CenteredPolar Q X N :=
  closure_minimal (fun v hv => h v hv)
    (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_pair.comp (continuous_id.prodMk continuous_const))))

theorem centeredPolar_frontier {Q : Set (Point E)} (X : NegativeUnit E)
    (hx : point X ∈ Q) {N : Lift E} (hN : N ≠ 0) (hNX : pair N X.1 = 0)
    (h : CenteredPolar Q X N) : point X ∈ frontier Q := by
  refine ⟨subset_closure hx, ?_⟩
  intro hi
  have hneg : pair (-N) X.1 = 0 := by
    rw [← neg_one_smul ℂ N, pair_smul_left, hNX, mul_zero]
  have hn := h _ (subset_closure (centered_arc_of_interior X hi hneg))
  rw [← neg_one_smul ℂ N, pair_smul_left, neg_mul, one_mul, neg_re] at hn
  have hp := horizontal_pos (x := X.1) (v := N) (by rw [X.property]; norm_num) hNX hN
  linarith

theorem supports_of_centeredPolar {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {N : Lift E} (hNX : pair N X.1 = 0)
    (h : CenteredPolar Q X N) : Supports Q X.1 N := by
  intro Y hy
  have hXN : pair X.1 N = 0 := by rw [pair_conj N X.1, hNX, map_zero]
  have he := h _ (chartValue_mem_centered_cone hQ X hx hy)
  rw [chartValue, affineCoord_point, affineVector, pair_sub_left, pair_smul_left, hXN, sub_zero,
    neg_mul, Complex.inv_def] at he
  have he' : -(conj (pair Y.1 X.1) * (↑(normSq (pair Y.1 X.1))⁻¹ : ℂ) * pair Y.1 N) =
      (↑(normSq (pair Y.1 X.1))⁻¹ : ℂ) * (-(pair Y.1 N * conj (pair Y.1 X.1))) := by ring
  rw [he', re_ofReal_mul, neg_re] at he
  exact nonneg_of_mul_nonneg_right he (inv_pos.mpr (normSq_pos.mpr (pair_ne_zero X Y)))

theorem centeredPolar_of_supports {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {N : Lift E} (hNX : pair N X.1 = 0)
    (h : Supports Q X.1 N) : CenteredPolar Q X N := by
  have hXN : pair X.1 N = 0 := by rw [pair_conj N X.1, hNX, map_zero]
  unfold CenteredPolar
  rw [← chartValue_self X, chart_tangentCone_eq_logCone X hQ hx]
  apply closure_minimal _ (isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_pair.comp (continuous_id.prodMk continuous_const))))
  rintro v ⟨q, hq, s, hs, rfl⟩
  obtain ⟨r, hr, he⟩ := chartLog_at_center_pos_smul X q
  have hv : 0 ≤ (pair (chartValue X q) N).re := by
    let Y := chartUnitLift X q
    have hY : point Y = q := point_chartUnitLift X q
    have hsign := h Y (hY.symm ▸ hq)
    rw [← hY, chartValue, affineCoord_point, affineVector, pair_sub_left, pair_smul_left,
      hXN, sub_zero, neg_mul, Complex.inv_def]
    have he' : -(conj (pair Y.1 X.1) * (↑(normSq (pair Y.1 X.1))⁻¹ : ℂ) * pair Y.1 N) =
        (↑(normSq (pair Y.1 X.1))⁻¹ : ℂ) * (-(pair Y.1 N * conj (pair Y.1 X.1))) := by ring
    rw [he', re_ofReal_mul, neg_re]
    exact mul_nonneg (inv_nonneg.mpr (normSq_nonneg _)) hsign
  change 0 ≤ (pair (s • chartLog X (point X) q) N).re
  rw [he, RCLike.real_smul_eq_coe_smul (K := ℂ) s,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r, pair_smul_left, pair_smul_left]
  change 0 ≤ ((s : ℂ) * ((r : ℂ) * pair (chartValue X q) N)).re
  rw [re_ofReal_mul, re_ofReal_mul]
  exact mul_nonneg hs (mul_nonneg hr.le hv)

theorem supportPair_phase (X N Y : Lift E) (c : ℂ) :
    supportPair (c • X) (c • N) Y = normSq c * supportPair X N Y := by
  unfold supportPair
  simp only [pair_smul_right, map_mul, conj_conj]
  rw [show (conj c * pair Y N) * (c * conj (pair Y X)) =
    (c * conj c) * (pair Y N * conj (pair Y X)) by ring,
    mul_conj, re_ofReal_mul, mul_neg]

/-- The pullback factor of the characteristic component, with the
common positive interpolation weight removed. -/
noncomputable def chordPullbackFactor (t r : ℝ) : ℝ :=
  Real.cosh t - Real.sinh t * Real.tanh r

theorem chordPullbackFactor_pos (t r : ℝ) : 0 < chordPullbackFactor t r := by
  have h : chordPullbackFactor t r = Real.cosh (r-t) / Real.cosh r := by
    rw [chordPullbackFactor, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
    field_simp [(Real.cosh_pos r).ne']
    ring
  rw [h]
  exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem chordPullbackFactor_ne {t r s : ℝ} (ht : 0 < t) (hr : r < s) :
    chordPullbackFactor t r ≠ chordPullbackFactor t s := by
  have h : Real.tanh s - Real.tanh r = Real.sinh (s-r) / (Real.cosh r * Real.cosh s) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
    field_simp [(Real.cosh_pos r).ne', (Real.cosh_pos s).ne']
    left
    ring
  have hp := div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hr))
    (mul_pos (Real.cosh_pos r) (Real.cosh_pos s))
  rw [← h] at hp
  have hs := Real.sinh_pos_iff.mpr ht
  intro e
  unfold chordPullbackFactor at e
  nlinarith [mul_pos hs hp]

private theorem pair_line_velocity (X : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) (r t : ℝ) :
    pair (line X.1 U r) (velocity X.1 U t) = (Real.sinh (r-t) : ℂ) := by
  have ho' : pair X.1 U = 0 := by rw [pair_conj U X.1, ho, map_zero]
  simp only [line, velocity, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
    conj_ofReal, hu, ho, ho', X.property, mul_zero, zero_mul, add_zero, zero_add,
    mul_neg, mul_one, Real.sinh_sub, ofReal_sub, ofReal_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- Pull a polar at time t back to the initial cone by varying the
initial endpoint of the join to an anchor at r > t. -/
theorem pullback_centeredPolar {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) {U P : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (hPX : pair P X.1 = 0) (hPU : pair P U = 0)
    {t r k : ℝ} (ht : 0 < t) (htr : t < r)
    (hy : point (lineLift X U hu ho r) ∈ Q)
    (hN : CenteredPolar Q (lineLift X U hu ho t)
      (P + (I * (k : ℂ)) • velocity X.1 U t)) :
    CenteredPolar Q X (P + (I * ((k * chordPullbackFactor t r : ℝ) : ℂ)) • U) := by
  let Y := lineLift X U hu ho r
  let B := lineLift X U hu ho t
  let N := P + (I * (k : ℂ)) • velocity X.1 U t
  let a := Real.sinh (r-t) / Real.sinh r
  let b := (Real.sinh t / Real.sinh r) / Real.cosh r
  have hr := ht.trans htr
  have hsr := Real.sinh_pos_iff.mpr hr
  have hcr := Real.cosh_pos r
  have ha : 0 < a := div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr htr)) hsr
  have hb : 0 < b := div_pos (div_pos (Real.sinh_pos_iff.mpr ht) hsr) hcr
  have hXY : pair X.1 Y.1 = -(Real.cosh r : ℂ) := by
    simpa only [Y, line_zero, zero_sub, Real.cosh_neg] using line_pair X hu ho 0 r
  have hcos : (b : ℂ) * (Real.cosh r : ℂ) = (↑(Real.sinh t / Real.sinh r) : ℂ) := by
    rw [← ofReal_mul]
    exact congrArg Complex.ofReal (div_mul_cancel₀ _ hcr.ne')
  have hbase : phaseMix X.1 Y.1 a b = B.1 := by
    rw [phaseMix, hXY, neg_neg, hcos]
    exact (line_eq_positive_mix X.1 U hr t).symm
  have hPB : pair P B.1 = 0 := by
    change pair P (line X.1 U t) = 0
    simp [line, hPX, hPU]
  have hNB : pair N B.1 = 0 := by
    simp only [N, pair_add_left, hPB, pair_smul_left]
    rw [show B.1 = line X.1 U t from rfl, velocity_horizontal X hu ho, mul_zero, add_zero]
  have hBN : pair B.1 N = 0 := by rw [pair_conj N B.1, hNB, map_zero]
  have hYP : pair Y.1 P = 0 := by
    have hPY : pair P Y.1 = 0 := by
      change pair P (line X.1 U r) = 0
      simp [line, hPX, hPU]
    rw [pair_conj P Y.1, hPY, map_zero]
  have hYN : pair Y.1 N = -I * (k : ℂ) * (Real.sinh (r-t) : ℂ) := by
    rw [show N = P + (I * (k : ℂ)) • velocity X.1 U t from rfl,
      pair_add_right, hYP, zero_add, pair_smul_right]
    change conj (I * (k : ℂ)) * pair (line X.1 U r) (velocity X.1 U t) = _
    rw [pair_line_velocity X hu ho, map_mul, conj_I, conj_ofReal]
  have hrho : a * Real.cosh t - b * Real.sinh r * Real.sinh (r-t) =
      a * chordPullbackFactor t r := by
    dsimp [a, b, chordPullbackFactor]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hsr.ne', hcr.ne']
    ring
  apply centeredPolar_of_arc
  intro v hv
  have hvX := chart_arc_horizontal X hv
  rcases hv with ⟨f, hf0, hf, hfQ⟩
  let F (e : ℝ) := X.1 + f e
  let D := (a : ℂ) • v + ((b : ℂ) * (-pair v Y.1)) • Y.1
  have hF : HasDerivAt F v 0 := hf.const_add _
  have hder : HasDerivAt (fun e => phaseMix (F e) Y.1 a b) D 0 := by
    exact (hF.const_smul (a : ℂ)).add
      (((pair_hasDerivAt_first hF Y.1).neg.const_mul (b : ℂ)).smul_const Y.1)
  have hfbase : phaseMix (F 0) Y.1 a b = (1 : ℂ) • B.1 := by
    simpa only [F, hf0, add_zero, one_smul] using hbase
  have hmem : ∀ᶠ e in 𝓝[>] (0 : ℝ), RepresentsIn Q (phaseMix (F e) Y.1 a b) := by
    filter_upwards [hfQ] with e he
    obtain ⟨q, hq, hq'⟩ := he
    exact phaseMix_mem Q hQ
      (show RepresentsIn Q (F e) by simpa only [F, hq'] using representsIn_affine X hq)
      (representsIn_unit Y hy) ha hb
  have he := hN _ (subset_closure (center_arc_of_raw B one_ne_zero hfbase hder hmem))
  change 0 ≤ (pair ((1 : ℂ)⁻¹ • horizontalProjection B.1 D) N).re at he
  rw [inv_one, one_smul, pair_with_horizontalProjection hBN] at he
  have hvY : pair v Y.1 = (Real.sinh r : ℂ) * pair v U := by
    change pair v (line X.1 U r) = _
    simp only [line, pair_add_right, pair_smul_right, conj_ofReal, hvX, mul_zero, zero_add]
  have hvV : pair v (velocity X.1 U t) = (Real.cosh t : ℂ) * pair v U := by
    simp only [velocity, pair_add_right, pair_smul_right, conj_ofReal, hvX, mul_zero, zero_add]
  have hval : (pair D N).re =
      a * (pair v (P + (I * ((k * chordPullbackFactor t r : ℝ) : ℂ)) • U)).re := by
    rw [show pair D N = (a : ℂ) * pair v N + ((b : ℂ) * (-pair v Y.1)) * pair Y.1 N by
      simp only [D, pair_add_left, pair_smul_left], hvY, hYN]
    simp only [N, pair_add_right,
      pair_smul_right, hvV, map_mul, conj_I, conj_ofReal, mul_re, mul_im, add_re, add_im,
      ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add,
      I_re, I_im, neg_re, neg_im, one_mul, zero_sub, neg_zero]
    linear_combination k * (pair v U).im * hrho
  rw [hval] at he
  exact nonneg_of_mul_nonneg_right he ha

set_option maxHeartbeats 1000000 in
/-- At an interior frontier point of an actual chord, write the
horizontal polar as a constant perpendicular component plus the
characteristic direction. -/
theorem frontier_chord_polar_components [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    (X : NegativeUnit E) {U : Lift E} (hu : pair U U = 1) (ho : pair U X.1 = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L)
    (hx : point X ∈ Q) (hy : point (lineLift X U hu ho L) ∈ Q)
    (hfront : point (lineLift X U hu ho t) ∈ frontier Q) :
    ∃ (P : Lift E) (k : ℝ), pair P X.1 = 0 ∧ pair P U = 0 ∧ (P ≠ 0 ∨ k ≠ 0) ∧
      CenteredPolar Q (lineLift X U hu ho t) (P + (I * (k : ℂ)) • velocity X.1 U t) := by
  let B := lineLift X U hu ho t
  let V := velocity X.1 U t
  obtain ⟨N, hNne, hNB, hN⟩ := centered_cone_support_of_frontier hQ hclosed B hfront
  have hVB : pair V B.1 = 0 := velocity_horizontal X hu ho t
  have hVV : pair V V = 1 := velocity_unit X hu ho t
  have hd : HasDerivAt (fun s : ℝ => line X.1 U (t+s)) V 0 := by
    have h : HasDerivAt (fun s : ℝ => t+s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
    simpa only [one_smul] using
      (line_hasDerivAt X.1 U t).scomp_of_eq 0 h (add_zero t).symm
  have hb : line X.1 U (t+0) = (1 : ℂ) • B.1 := by rw [add_zero, one_smul]; rfl
  have hmem : ∀ᶠ s : ℝ in 𝓝 0, RepresentsIn Q (line X.1 U (t+s)) := by
    have h : Continuous (fun s : ℝ => t+s) := continuous_const.add continuous_id
    have hh : ∀ᶠ s : ℝ in 𝓝 0, t+s ∈ Ioo 0 L := by
      have he : t + (0 : ℝ) ∈ Ioo 0 L := by simpa only [add_zero] using And.intro ht htL
      exact h.continuousAt.eventually (isOpen_Ioo.mem_nhds he)
    exact hh.mono fun s hs => representsIn_unit (lineLift X U hu ho (t+s))
      (hQ X U hu ho L hx hy _ (Ioo_subset_Icc_self hs))
  have hw := center_lineality_of_raw B one_ne_zero hb hd hmem
  have hpv : horizontalProjection B.1 V = V := by simp [horizontalProjection, hVB]
  rw [inv_one, one_smul, hpv] at hw
  have hp := hN _ hw.1
  have hn := hN _ hw.2
  rw [← neg_one_smul ℂ V, pair_smul_left, neg_mul, one_mul, neg_re] at hn
  have hzero : (pair N V).re = 0 := by
    rw [pair_conj V N, conj_re]
    linarith
  let k := (pair N V).im
  have hk : pair N V = I * (k : ℂ) := by
    apply Complex.ext <;> simp [k, hzero, mul_re, mul_im]
  let P := N - (I * (k : ℂ)) • V
  have hPB : pair P B.1 = 0 := by simp [P, pair_sub_left, hNB, hVB]
  have hPV : pair P V = 0 := by simp [P, pair_sub_left, hVV, hk]
  have hXi : X.1 = line B.1 V (-t) := by
    rw [show V = line U X.1 t from velocity_eq_line _ _ _]
    change X.1 = line (line X.1 U t) (line U X.1 t) (-t)
    rw [line_translate, add_neg_cancel, line_zero]
  have hUi : U = line V B.1 (-t) := by
    rw [show V = line U X.1 t from velocity_eq_line _ _ _]
    change U = line (line U X.1 t) (line X.1 U t) (-t)
    rw [line_translate, add_neg_cancel, line_zero]
  have hsum : N = P + (I * (k : ℂ)) • V := by dsimp only [P]; rw [sub_add_cancel]
  refine ⟨P, k, ?_, ?_, ?_, ?_⟩
  · rw [hXi]; simp [line, hPB, hPV]
  · rw [hUi]; simp [line, hPB, hPV]
  · by_cases hP : P = 0
    · right
      intro hk0
      exact hNne (by rw [hsum, hP, hk0, ofReal_zero, mul_zero, zero_smul, zero_add])
    · exact Or.inl hP
  · rw [← hsum]
    exact hN

private theorem reverse_line (X U : Lift E) (L s : ℝ) :
    line (line X U L) (-velocity X U L) s = line X U (L-s) := by
  rw [show L-s = L+(-s) by ring, ← line_translate]
  rw [velocity_eq_line]
  simp [line, Real.cosh_neg, Real.sinh_neg, neg_smul, smul_neg]
  abel

private theorem reverse_velocity (X U : Lift E) (L s : ℝ) :
    velocity (line X U L) (-velocity X U L) s = -velocity X U (L-s) := by
  rw [show L-s = L+(-s) by ring]
  simp only [velocity_eq_line]
  rw [← line_translate]
  simp [line, Real.cosh_neg, Real.sinh_neg, neg_smul, smul_neg, neg_add]
  abel

private theorem neg_velocity_unit (X : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) (L : ℝ) :
    pair (-velocity X.1 U L) (-velocity X.1 U L) = 1 := by
  rw [← neg_one_smul ℂ (velocity X.1 U L), pair_smul_left, pair_smul_right,
    velocity_unit X hu ho]
  simp

private theorem neg_velocity_horizontal (X : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) (L : ℝ) :
    pair (-velocity X.1 U L) (lineLift X U hu ho L).1 = 0 := by
  rw [← neg_one_smul ℂ (velocity X.1 U L), pair_smul_left]
  change -1 * pair (velocity X.1 U L) (line X.1 U L) = 0
  rw [velocity_horizontal X hu ho, mul_zero]

/-- Pull a polar at time t to the terminal endpoint, using a
reversed anchor r units of distance from that endpoint. -/
theorem pullback_terminal_centeredPolar {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) {U P : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (hPX : pair P X.1 = 0) (hPU : pair P U = 0)
    {t L r k : ℝ} (htL : t < L) (hr : L-t < r)
    (hz : point (lineLift X U hu ho (L-r)) ∈ Q)
    (hN : CenteredPolar Q (lineLift X U hu ho t)
      (P + (I * (k : ℂ)) • velocity X.1 U t)) :
    CenteredPolar Q (lineLift X U hu ho L)
      (P + (I * ((k * chordPullbackFactor (L-t) r : ℝ) : ℂ)) • velocity X.1 U L) := by
  let Y := lineLift X U hu ho L
  let V := -velocity X.1 U L
  have hVV : pair V V = 1 := neg_velocity_unit X hu ho L
  have hVY : pair V Y.1 = 0 := neg_velocity_horizontal X hu ho L
  have hPY : pair P Y.1 = 0 := by change pair P (line X.1 U L) = 0; simp [line, hPX, hPU]
  have hPV : pair P V = 0 := by
    dsimp only [V]
    rw [← neg_one_smul ℂ (velocity X.1 U L)]
    simp [velocity, hPX, hPU]
  have hrev (s : ℝ) : lineLift Y V hVV hVY s = lineLift X U hu ho (L-s) :=
    Subtype.ext (reverse_line X.1 U L s)
  have hvelocity (s : ℝ) : velocity Y.1 V s = -velocity X.1 U (L-s) :=
    reverse_velocity X.1 U L s
  have hN' : CenteredPolar Q (lineLift Y V hVV hVY (L-t))
      (P + (I * ((-k : ℝ) : ℂ)) • velocity Y.1 V (L-t)) := by
    rw [hrev, hvelocity, sub_sub_cancel, ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg]
    exact hN
  have hy' : point (lineLift Y V hVV hVY r) ∈ Q := by rw [hrev]; exact hz
  have hp := pullback_centeredPolar hQ Y hVV hVY hPY hPV (sub_pos.mpr htL) hr hy' hN'
  simpa only [V, neg_mul, ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg] using hp

private theorem mixed_normal_ne_zero {P U : Lift E} {k : ℝ}
    (hu : pair U U = 1) (hPU : pair P U = 0) (hn : P ≠ 0 ∨ k ≠ 0) :
    P + (I * (k : ℂ)) • U ≠ 0 := by
  intro he
  have h := congrArg (fun v => pair v U) he
  simp only [pair_add_left, pair_smul_left, hPU, hu, mul_one, zero_add, pair_zero_left] at h
  have hk := ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_left I_ne_zero)
  rw [hk, ofReal_zero, mul_zero, zero_smul, add_zero] at he
  exact hn.elim (fun hP => hP he) (fun hK => hK hk)

omit [InnerProductSpace ℂ E] in
private theorem split_pos_mul {P : Lift E} {k : ℝ} (hn : P ≠ 0 ∨ k ≠ 0)
    {r : ℝ} (hr : 0 < r) : P ≠ 0 ∨ k * r ≠ 0 :=
  hn.imp_right (fun hk => mul_ne_zero hk hr.ne')

theorem frontier_endpoints_of_actual_chord [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    (X : NegativeUnit E) {U : Lift E} (hu : pair U U = 1) (ho : pair U X.1 = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L)
    (hx : point X ∈ Q) (hy : point (lineLift X U hu ho L) ∈ Q)
    (hfront : point (lineLift X U hu ho t) ∈ frontier Q) :
    point X ∈ frontier Q ∧ point (lineLift X U hu ho L) ∈ frontier Q := by
  obtain ⟨P, k, hPX, hPU, hne, hpolar⟩ :=
    frontier_chord_polar_components hQ hclosed X hu ho ht htL hx hy hfront
  have hY : pair P (lineLift X U hu ho L).1 = 0 := by
    change pair P (line X.1 U L) = 0
    simp [line, hPX, hPU]
  have hV : pair P (velocity X.1 U L) = 0 := by simp [velocity, hPX, hPU]
  have hstart := pullback_centeredPolar hQ X hu ho hPX hPU ht htL hy hpolar
  have h0 : point (lineLift X U hu ho (L-L)) ∈ Q := by rw [sub_self, lineLift_zero]; exact hx
  have hend := pullback_terminal_centeredPolar hQ X hu ho hPX hPU htL
    (show L-t < L by linarith) h0 hpolar
  refine ⟨centeredPolar_frontier X hx
    (mixed_normal_ne_zero hu hPU (split_pos_mul hne (chordPullbackFactor_pos t L))) ?_ hstart,
    centeredPolar_frontier _ hy
      (mixed_normal_ne_zero (velocity_unit X hu ho L) hV
        (split_pos_mul hne (chordPullbackFactor_pos (L-t) L))) ?_ hend⟩
  · simp only [pair_add_left, pair_smul_left, hPX, ho, mul_zero, zero_add]
  · change pair (P + _ • velocity X.1 U L) (line X.1 U L) = 0
    rw [pair_add_left, pair_smul_left, velocity_horizontal X hu ho, mul_zero, add_zero]
    exact hY

/-- A nonzero horizontal polar of a half-space is a strictly
positive real multiple of its inward normal. -/
theorem horizontal_polar_pos_multiple (X : NegativeUnit E) {N M : Lift E}
    (hNX : pair N X.1 = 0) (hMX : pair M X.1 = 0)
    (hN : N ≠ 0) (hM : M ≠ 0)
    (h : ∀ v : Lift E, pair v X.1 = 0 → 0 ≤ (pair v N).re → 0 ≤ (pair v M).re) :
    ∃ r : ℝ, 0 < r ∧ M = (r : ℂ) • N := by
  have hx : (pair X.1 X.1).re < 0 := by rw [X.property]; norm_num
  have hNN := horizontal_pos hx hNX hN
  let r := (pair N M).re / (pair N N).re
  have hr : 0 ≤ r := div_nonneg (h N hNX hNN.le) hNN.le
  let D := M - (r : ℂ) • N
  have hDX : pair D X.1 = 0 := by
    simp only [D, pair_sub_left, pair_smul_left, hMX, hNX, mul_zero, sub_zero]
  have hDN : (pair D N).re = 0 := by
    rw [show D = _ from rfl, pair_sub_left, pair_smul_left, sub_re, re_ofReal_mul,
      pair_conj N M, conj_re, show r * (pair N N).re = (pair N M).re from
        div_mul_cancel₀ _ hNN.ne', sub_self]
  have hp := h D hDX hDN.symm.le
  have hNeg : pair (-D) X.1 = 0 := by rw [← neg_one_smul ℂ D, pair_smul_left, hDX, mul_zero]
  have hNegN : 0 ≤ (pair (-D) N).re := by
    rw [← neg_one_smul ℂ D, pair_smul_left, neg_mul, one_mul, neg_re, hDN, neg_zero]
  have hn := h (-D) hNeg hNegN
  rw [← neg_one_smul ℂ D, pair_smul_left, neg_mul, one_mul, neg_re] at hn
  have hDM : (pair D M).re = 0 := by linarith
  have hDD : (pair D D).re = 0 := by
    change (pair D (M - (r : ℂ) • N)).re = 0
    simp only [pair_sub_right, pair_smul_right, conj_ofReal, sub_re,
      re_ofReal_mul, hDM, hDN, mul_zero, sub_zero]
  have hD : D = 0 := by
    by_cases h0 : D = 0
    · exact h0
    · exact ((horizontal_pos hx hDX h0).ne' hDD).elim
  have he : M = (r : ℂ) • N := sub_eq_zero.mp hD
  have hr' : r ≠ 0 := by
    intro hz
    rw [hz, ofReal_zero, zero_smul] at he
    exact hM he
  exact ⟨r, lt_of_le_of_ne hr hr'.symm, he⟩

/-- Change the unit lift of a fan endpoint without changing the
Hermitian kernel detected by its horizontal polars. -/
theorem phase_shifted_halfspace_kernel {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X Y : NegativeUnit E) (hx : point X ∈ Q) (hy : point Y ∈ Q) {z : ℂ} (hz : z ≠ 0)
    (hYX : Y.1 = z • X.1) {N M F Z : Lift E}
    (hNX : pair N X.1 = 0) (hN : N ≠ 0) (hFN : pair F N = 0) (hZN : pair Z N = 0)
    (hK : tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re})
    (hMY : pair M Y.1 = 0) (hM : M ≠ 0) (hP : CenteredPolar Q Y M) :
    pair F M = 0 ∧ pair Z M = 0 := by
  let M' := z⁻¹ • M
  have he : z • M' = M := by dsimp only [M']; rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hMX : pair M X.1 = 0 := by
    rw [hYX, pair_smul_right] at hMY
    exact (mul_eq_zero.mp hMY).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hz)
  have hM'X : pair M' X.1 = 0 := by simp only [M', pair_smul_left, hMX, mul_zero]
  have hM' : M' ≠ 0 := by
    intro e
    rw [e, smul_zero] at he
    exact hM he.symm
  have hS := supports_of_centeredPolar hQ Y hy hMY hP
  have hS' : Supports Q X.1 M' := by
    intro W hW
    have h := hS W hW
    rw [hYX, ← he, supportPair_phase] at h
    exact nonneg_of_mul_nonneg_right h (normSq_pos.mpr hz)
  have hp := centeredPolar_of_supports hQ X hx hM'X hS'
  obtain ⟨r, _, hr⟩ := horizontal_polar_pos_multiple X hNX hM'X hN hM' (by
    intro v hv hsign
    apply hp
    rw [hK]
    exact ⟨hv, hsign⟩)
  constructor
  · rw [← he, hr, pair_smul_right, pair_smul_right, hFN, mul_zero, mul_zero]
  · rw [← he, hr, pair_smul_right, pair_smul_right, hZN, mul_zero, mul_zero]

set_option maxHeartbeats 1200000 in
/-- Starting at a half-space boundary point, two anchors force
separation of the constant and characteristic components. The
terminal polar is obtained on the actual chord as well. -/
theorem halfspace_boundary_chord_split [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    (X : NegativeUnit E) {U N : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) (hNX : pair N X.1 = 0) (hN : N ≠ 0)
    (hK : tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re})
    {t L : ℝ} (ht : 0 < t) (htL : t < L)
    (hx : point X ∈ Q) (hy : point (lineLift X U hu ho L) ∈ Q)
    (hfront : point (lineLift X U hu ho t) ∈ frontier Q) :
    (pair U N = 0 ∧ pair N (lineLift X U hu ho L).1 = 0 ∧
      CenteredPolar Q (lineLift X U hu ho L) N) ∨
      (∃ k : ℝ, k ≠ 0 ∧ N = (I * (k : ℂ)) • U ∧
        ∃ j : ℝ, j ≠ 0 ∧ CenteredPolar Q (lineLift X U hu ho L)
          ((I * (j : ℂ)) • velocity X.1 U L)) := by
  obtain ⟨P, k, hPX, hPU, hne, hpolar⟩ :=
    frontier_chord_polar_components hQ hclosed X hu ho ht htL hx hy hfront
  have hpull (r : ℝ) (hr : t < r) (hrL : r ≤ L) :=
    pullback_centeredPolar hQ X hu ho hPX hPU ht hr
      (hQ X U hu ho L hx hy r ⟨(ht.trans hr).le, hrL⟩) hpolar
  have hpull' (r : ℝ) (hr : t < r) (hrL : r ≤ L) :
      ∃ s : ℝ, 0 < s ∧ P + (I * ((k * chordPullbackFactor t r : ℝ) : ℂ)) • U = (s : ℂ) • N := by
    apply horizontal_polar_pos_multiple X hNX _ hN
      (mixed_normal_ne_zero hu hPU (split_pos_mul hne (chordPullbackFactor_pos t r)))
    · intro v hv hsign
      apply hpull r hr hrL v
      rw [hK]
      exact ⟨hv, hsign⟩
    · simp only [pair_add_left, pair_smul_left, hPX, ho, mul_zero, zero_add]
  obtain ⟨s, hs, hstart⟩ := hpull' L htL le_rfl
  have h0 : point (lineLift X U hu ho (L-L)) ∈ Q := by rw [sub_self, lineLift_zero]; exact hx
  have hend := pullback_terminal_centeredPolar hQ X hu ho hPX hPU htL
    (show L-t < L by linarith) h0 hpolar
  by_cases hP : P = 0
  · have hk : k ≠ 0 := hne.resolve_left (not_ne_iff.mpr hP)
    refine Or.inr ⟨(k * chordPullbackFactor t L) / s,
      div_ne_zero (mul_ne_zero hk (chordPullbackFactor_pos t L).ne') hs.ne', ?_,
      k * chordPullbackFactor (L-t) L, mul_ne_zero hk (chordPullbackFactor_pos (L-t) L).ne', ?_⟩
    · rw [hP, zero_add] at hstart
      have h := congrArg (fun v : Lift E => (s : ℂ)⁻¹ • v) hstart
      simp only [smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hs.ne'), one_smul] at h
      rw [ofReal_div, div_eq_mul_inv, ← mul_assoc, mul_comm (I * ↑(k * chordPullbackFactor t L))]
      exact h.symm
    · simpa only [hP, zero_add] using hend
  · let r := (t+L)/2
    have htr : t < r := by dsimp [r]; linarith
    have hrL : r < L := by dsimp [r]; linarith
    obtain ⟨s', hs', he⟩ := hpull' r htr hrL.le
    have hUP : pair U P = 0 := by rw [pair_conj P U, hPU, map_zero]
    have hPP : pair P P ≠ 0 := by
      have hp := horizontal_pos (by rw [X.property]; norm_num) hPX hP
      intro hp0
      rw [hp0, zero_re] at hp
      exact (lt_irrefl _ hp)
    have h₁ := congrArg (fun v => pair v P) hstart
    have h₂ := congrArg (fun v => pair v P) he
    simp only [pair_add_left, pair_smul_left, hUP, mul_zero, add_zero] at h₁ h₂
    have hNP : pair N P ≠ 0 := by intro e; rw [e, mul_zero] at h₁; exact hPP h₁
    have hss : (s' : ℂ) = (s : ℂ) := mul_right_cancel₀ hNP (h₂.symm.trans h₁)
    rw [hss, ← hstart] at he
    have he' := congrArg (fun v => pair v U) he
    simp only [pair_add_left, pair_smul_left, hPU, hu, mul_one, zero_add] at he'
    have hc := ofReal_inj.mp (mul_left_cancel₀ I_ne_zero he')
    have hk : k = 0 := by
      by_cases hk : k = 0
      · exact hk
      · exact ((chordPullbackFactor_ne ht hrL) (mul_left_cancel₀ hk hc)).elim
    simp only [hk, zero_mul, ofReal_zero, mul_zero, zero_smul, add_zero] at hstart hend
    have hUP' : pair U N = 0 := by
      have e := congrArg (fun v => pair U v) hstart
      change pair U P = pair U ((s : ℂ) • N) at e
      rw [hUP, pair_smul_right, conj_ofReal] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (ofReal_ne_zero.mpr hs.ne')
    have hNU : pair N U = 0 := by rw [pair_conj U N, hUP', map_zero]
    have hNy : pair N (lineLift X U hu ho L).1 = 0 := by
      change pair N (line X.1 U L) = 0
      simp [line, hNX, hNU]
    refine Or.inl ⟨hUP', hNy, ?_⟩
    intro v hv
    have hh := hend v hv
    rw [hstart, pair_smul_right, conj_ofReal, re_ofReal_mul] at hh
    exact nonneg_of_mul_nonneg_right hh hs

open ComplexHullBoundary (AlignedFan EdgeLift)

/-- Endpoint data furnished by the generator edges and the checked
half-space at a second open boundary fan point. -/
def BoundaryFanEndpoint (Q : Set (Point E)) (A B C : Lift E) (Y : NegativeUnit E) : Prop :=
  (EdgeLift B ((-pair B A) • A) Y.1 ∨ EdgeLift B ((-pair B C) • C) Y.1 ∨ EdgeLift A C Y.1) ∨
    ∃ F Z : Lift E, (F = A ∨ F = B ∨ F = C) ∧
      (F = B → EdgeLift A C Z) ∧ (pair Z F).im = 0 ∧ (pair Z F).re < 0 ∧
      EdgeLift F Z Y.1 ∧ ∀ M : Lift E, pair M Y.1 = 0 → M ≠ 0 →
        CenteredPolar Q Y M → pair F M = 0 ∧ pair Z M = 0

private theorem real_rescale_alignedFan {A B C Z N : Lift E}
    (F : AlignedFan form (-1) A B C Z N) {r : ℝ} (hr : r ≠ 0) :
    AlignedFan form (-1) A B C Z ((r : ℂ) • N) := by
  refine { F with
    normal_B := ?_
    normal_Z := ?_
    normal_A := ?_
    normal_C := ?_
    normal_norm := ?_ }
  · change pair ((r : ℂ) • N) B = 0
    rw [pair_smul_left, show pair N B = 0 from F.normal_B, mul_zero]
  · change pair ((r : ℂ) • N) Z = 0
    rw [pair_smul_left, show pair N Z = 0 from F.normal_Z, mul_zero]
  · change (pair ((r : ℂ) • N) A).re = 0
    rw [pair_smul_left, re_ofReal_mul, show (pair N A).re = 0 from F.normal_A, mul_zero]
  · change (pair ((r : ℂ) • N) C).re = 0
    rw [pair_smul_left, re_ofReal_mul, show (pair N C).re = 0 from F.normal_C, mul_zero]
  · change pair ((r : ℂ) • N) ((r : ℂ) • N) ≠ 0
    rw [pair_smul_left, pair_smul_right, conj_ofReal]
    exact mul_ne_zero (ofReal_ne_zero.mpr hr)
      (mul_ne_zero (ofReal_ne_zero.mpr hr) F.normal_norm)

set_option maxHeartbeats 1500000 in
/-- An actual boundary chord from an aligned open fan can reach a
generator edge or another open fan only on the original fan chord. -/
theorem aligned_boundary_chord_endpoint [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    {A B C Z N : Lift E} (F : AlignedFan form (-1) A B C Z N)
    (hAN : pair A N ≠ 0) (hCN : pair C N ≠ 0)
    (X : NegativeUnit E) {U : Lift E} (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (hNX : pair N X.1 = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : X.1 = (a : ℂ) • B + (b : ℂ) • Z)
    (hK : tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re})
    {t L : ℝ} (ht : 0 < t) (htL : t < L) (hx : point X ∈ Q)
    (hy : point (lineLift X U hu ho L) ∈ Q)
    (hfront : point (lineLift X U hu ho t) ∈ frontier Q)
    (he : BoundaryFanEndpoint Q A B C (lineLift X U hu ho L)) :
    EdgeLift B Z (lineLift X U hu ho L).1 := by
  let Y := lineLift X U hu ho L
  have hN : N ≠ 0 := by
    intro h
    exact F.normal_norm (by rw [h, form_apply, pair_zero_left])
  have hYNne : Y.1 ≠ 0 := by
    intro h
    have hy' := Y.property
    rw [h, pair_zero_left] at hy'
    norm_num at hy'
  have hNB : pair B N = 0 := by rw [pair_conj N B, show pair N B = 0 from F.normal_B, map_zero]
  have hNZ : pair Z N = 0 := by rw [pair_conj N Z, show pair N Z = 0 from F.normal_Z, map_zero]
  obtain ⟨g, d, hg, hd, hZ⟩ := F.foot
  rcases halfspace_boundary_chord_split hQ hclosed X hu ho hNX hN hK ht htL hx hy hfront with
    ⟨_, hNY, hpolar⟩ | ⟨k, hk, hNk, j, hj, hpolar⟩
  · rcases he with he | ⟨B', Z', hB', hZ', him, hsign, hYedge, hkernel⟩
    · have hYN : pair Y.1 N = 0 := by rw [pair_conj N Y.1, hNY, map_zero]
      exact ComplexHullBoundary.orthogonal_edge_endpoint form hAN hNB hCN
        (ofReal_ne_zero.mpr hd.ne') hZ hNZ
        (neg_ne_zero.mpr (fun e => F.pair_BA (by rw [form_apply, e, zero_im])))
        (neg_ne_zero.mpr (fun e => F.pair_BC (by rw [form_apply, e, zero_im]))) hYNne hYN he
    · obtain ⟨hBM, hZM⟩ := hkernel N hNY hN hpolar
      have hZim : (pair Z B).im = 0 := by
        rw [pair_conj B Z, conj_im, show (pair B Z).im = 0 from F.pair_BZ, neg_zero]
      have hZsign : 0 < (-1 : ℝ) * (pair Z B).re := by
        rw [pair_conj B Z, conj_re]
        exact F.pair_BZ_sign
      have hZ'sign : 0 < (-1 : ℝ) * (pair Z' B').re := by simpa using neg_pos.mpr hsign
      exact ComplexHullBoundary.orthogonal_fan_endpoint form hAN hCN
        (ofReal_ne_zero.mpr hd.ne') hZ hNZ hZim hZsign hB' hZ'
        (one_smul ℂ N).symm one_ne_zero hBM hZM him hZ'sign hYedge
  · let N' := (-I) • U
    have hI : I • N' = U := by
      dsimp only [N']
      rw [smul_smul, show I * (-I) = (1 : ℂ) by simp, one_smul]
    have hscale : N' = (((-k)⁻¹ : ℝ) : ℂ) • N := by
      rw [hNk, smul_smul, ofReal_inv, ofReal_neg, inv_neg]
      dsimp only [N']
      apply congrArg (fun z : ℂ => z • U)
      calc
        -I = -((k : ℂ)⁻¹ * (k : ℂ)) * I := by rw [inv_mul_cancel₀ (ofReal_ne_zero.mpr hk)]; ring
        _ = -((k : ℂ)⁻¹) * (I * (k : ℂ)) := by ring
    have F' : AlignedFan form (-1) A B C Z N' := by
      rw [hscale]
      exact real_rescale_alignedFan F (inv_ne_zero (neg_ne_zero.mpr hk))
    have hex := ComplexHullBoundary.hyperbolic_characteristic_exclusion form F' ha hb (ht.trans htL).ne'
    dsimp only at hex
    rw [← hX, ← line_eq_characteristic, ← normal_eq_characteristic, hI] at hex
    have hnormal : parallelNormal X.1 U 0 (-I) L = (-I) • velocity X.1 U L := by
      simp only [parallelNormal, zero_add]
    have he' := hex.no_endpoint
    simp only [form_apply, ofReal_neg, ofReal_one, neg_one_mul, hnormal] at he'
    exfalso
    apply he'
    rcases he with he | ⟨B', Z', hB', _, _, _, _, hkernel⟩
    · exact he.imp_right (fun e => e.imp_right Or.inl)
    · let V := velocity X.1 U L
      have hVY : pair V Y.1 = 0 := velocity_horizontal X hu ho L
      have hVV : pair V V = 1 := velocity_unit X hu ho L
      have hpY : pair ((I * (j : ℂ)) • V) Y.1 = 0 := by
        rw [pair_smul_left, hVY, mul_zero]
      have hpne : (I * (j : ℂ)) • V ≠ 0 := by
        have h := mixed_normal_ne_zero hVV (pair_zero_left V)
          (Or.inr hj : (0 : Lift E) ≠ 0 ∨ j ≠ 0)
        simpa only [zero_add] using h
      have hB'V := (hkernel _ hpY hpne hpolar).1
      rw [pair_smul_right] at hB'V
      have hBV : pair B' V = 0 := (mul_eq_zero.mp hB'V).resolve_left
        ((map_ne_zero (starRingEnd ℂ)).mpr (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hj)))
      have hVB : pair V B' = 0 := by rw [pair_conj B' V, hBV, map_zero]
      have hz : pair ((-I) • V) B' = 0 := by rw [pair_smul_left, hVB, mul_zero]
      apply Or.inr; apply Or.inr; apply Or.inr
      rcases hB' with rfl | rfl | rfl
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr hz)

private theorem tight_edge_of_centeredPolar {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {N T : Lift E} (hNX : pair N X.1 = 0)
    (hs : CenteredPolar Q X N)
    (he : ∀ᶠ e : ℝ in 𝓝 0, RepresentsIn Q (X.1 + (e : ℂ) • T)) :
    (pair T N).re = 0 := by
  have hXN : pair X.1 N = 0 := by rw [pair_conj N X.1, hNX, map_zero]
  have hS := supports_of_centeredPolar hQ X hx hNX hs
  have htight : supportPair X.1 N X.1 = 0 := by simp [supportPair, hXN]
  have he' : ∀ᶠ e : ℝ in 𝓝 0, ∃ y : NegativeUnit E, ∃ a : ℂ,
      point y ∈ Q ∧ X.1 + (e : ℂ) • T = a • y.1 :=
    he.mono fun _ ⟨y, a, _, eq, hy⟩ => ⟨y, a, hy, eq⟩
  have h := edge_variation_of_support hS htight he'
  change (pair T N * conj (pair X.1 X.1) + pair X.1 N * conj (pair T X.1)).re = 0 at h
  simpa only [X.property, hXN, map_neg, map_one, zero_mul, add_zero, mul_neg, mul_one,
    neg_re, neg_eq_zero] using h

set_option maxHeartbeats 1200000 in
/-- The two-anchor test for distinct edges. The endpoint lifts are
written in a common vertex's affine chart, and the signed phase and
edge tangents are those of the actual incoming and outgoing edges. -/
theorem distinct_open_edges_no_frontier [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    (X : NegativeUnit E) {U : Lift E} (hu : pair U U = 1) (ho : pair U X.1 = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L)
    (hx : point X ∈ Q) (hy : point (lineLift X U hu ho L) ∈ Q)
    {A v w : Lift E} {a b mag : ℝ} {phase : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hmag : mag ≠ 0) (hphase : phase.im ≠ 0) (him : (pair v U).im ≠ 0)
    (hspan : Submodule.span ℂ ({A, v, w} : Set (Lift E)) = ⊤)
    (hX : X.1 = (mag : ℂ) • (A + (a : ℂ) • v))
    (hY : (lineLift X U hu ho L).1 = phase • (A + (b : ℂ) • w))
    (heX : ∀ᶠ e : ℝ in 𝓝 0, RepresentsIn Q (X.1 + (e : ℂ) • v))
    (heY : ∀ᶠ e : ℝ in 𝓝 0,
      RepresentsIn Q ((lineLift X U hu ho L).1 + (e : ℂ) • (phase • w))) :
    point (lineLift X U hu ho t) ∉ frontier Q := by
  intro hfront
  let Y := lineLift X U hu ho L
  obtain ⟨P, k, hPX, hPU, hne, hs⟩ :=
    frontier_chord_polar_components hQ hclosed X hu ho ht htL hx hy hfront
  have htight (r : ℝ) (hr : t < r) (hrL : r ≤ L) :
      (pair v P).re + k * chordPullbackFactor t r * (pair v U).im = 0 := by
    have hp := pullback_centeredPolar hQ X hu ho hPX hPU ht hr
      (hQ X U hu ho L hx hy r ⟨(ht.trans hr).le, hrL⟩) hs
    have hN : pair (P + (I * ((k * chordPullbackFactor t r : ℝ) : ℂ)) • U) X.1 = 0 := by
      simp only [pair_add_left, pair_smul_left, hPX, ho, mul_zero, zero_add]
    have h := tight_edge_of_centeredPolar hQ X hx hN hp heX
    simpa only [pair_add_right, pair_smul_right, map_mul, conj_I, conj_ofReal,
      add_re, mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im,
      one_mul, zero_mul, mul_zero, zero_sub, neg_neg, zero_add, add_zero,
      neg_zero, neg_one_mul, neg_mul, sub_neg_eq_add] using h
  let r := (t+L)/2
  have htr : t < r := by dsimp [r]; linarith
  have hrL : r < L := by dsimp [r]; linarith
  have e₀ := htight r htr hrL.le
  have e₁ := htight L htL le_rfl
  have e : k * (chordPullbackFactor t r - chordPullbackFactor t L) * (pair v U).im = 0 := by
    linear_combination e₀ - e₁
  have hk := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right him)).resolve_right
    (sub_ne_zero.mpr (chordPullbackFactor_ne ht hrL))
  have hv : (pair v P).re = 0 := by simpa only [hk, zero_mul, add_zero] using e₀
  have hP : P ≠ 0 := hne.resolve_right (not_ne_iff.mpr hk)
  have hPY : pair P Y.1 = 0 := by
    change pair P (line X.1 U L) = 0
    simp [line, hPX, hPU]
  have h0 : point (lineLift X U hu ho (L-L)) ∈ Q := by rw [sub_self, lineLift_zero]; exact hx
  have hend := pullback_terminal_centeredPolar hQ X hu ho hPX hPU htL
    (show L-t < L by linarith) h0 hs
  have hEnd : CenteredPolar Q Y P := by
    simpa only [hk, zero_mul, ofReal_zero, mul_zero, zero_smul, add_zero] using hend
  have hw := tight_edge_of_centeredPolar hQ Y hy hPY hEnd heY
  have hXP : pair X.1 P = 0 := by rw [pair_conj P X.1, hPX, map_zero]
  have hYP : pair Y.1 P = 0 := by rw [pair_conj P Y.1, hPY, map_zero]
  have hXA : pair (A + (a : ℂ) • v) P = 0 := by
    rw [hX, pair_smul_left] at hXP
    exact (mul_eq_zero.mp hXP).resolve_left (ofReal_ne_zero.mpr hmag)
  have hYA : pair (A + (b : ℂ) • w) P = 0 := by
    rw [show Y.1 = _ from hY, pair_smul_left] at hYP
    exact (mul_eq_zero.mp hYP).resolve_left (fun h => hphase (by rw [h, zero_im]))
  have hPP := ComplexHullBoundary.constant_normal_annihilates_span form ha hb hphase hXA hYA hv hw
    (show P ∈ Submodule.span ℂ ({A, v, w} : Set (Lift E)) by rw [hspan]; trivial)
  have hpos := horizontal_pos (by rw [X.property]; norm_num) hPX hP
  rw [form_apply] at hPP
  rw [hPP, zero_re] at hpos
  exact lt_irrefl _ hpos

set_option maxHeartbeats 1200000 in
/-- The old fan's real and Hermitian incidences follow from its two
aligned minimizing segments and the checked half-space normal. -/
theorem alignedFan_of_edge_lifts (A B : NegativeUnit E)
    {U N : Lift E} (hu : pair U U = 1) (ho : pair U A.1 = 0)
    {t L d : ℝ} (ht : 0 < t) (htL : t < L) (hd : 0 < d)
    (hBZ : pair B.1 (line A.1 U t) = -(d : ℂ)) (hBT : (pair B.1 (line U A.1 t)).im ≠ 0)
    (hBN : pair B.1 N = 0) (hZN : pair (line A.1 U t) N = 0)
    (hTNr : (pair (line U A.1 t) N).re = 0) (hTNi : (pair (line U A.1 t) N).im ≠ 0)
    (hNN : pair N N ≠ 0) :
    AlignedFan form (-1) A.1 B.1 (line A.1 U L) (line A.1 U t) N ∧
      pair A.1 N ≠ 0 ∧ pair (line A.1 U L) N ≠ 0 := by
  let Z := line A.1 U t
  let T := line U A.1 t
  let C := line A.1 U L
  change pair B.1 Z = -(d : ℂ) at hBZ
  change pair Z N = 0 at hZN
  change (pair B.1 T).im ≠ 0 at hBT
  change (pair T N).re = 0 at hTNr
  change (pair T N).im ≠ 0 at hTNi
  have hL : 0 < L := ht.trans htL
  have hat : A.1 = line Z T (-t) := by
    dsimp only [Z, T]
    rw [line_translate, add_neg_cancel, line_zero]
  have hct : C = line Z T (L-t) := by
    dsimp only [C, Z, T]
    rw [line_translate, add_sub_cancel]
  have hAZ : pair A.1 Z = -(Real.cosh t : ℂ) := by
    simpa only [Z, line_zero, zero_sub, Real.cosh_neg] using line_pair A hu ho 0 t
  have hCZ : pair C Z = -(Real.cosh (L-t) : ℂ) := line_pair A hu ho L t
  have hBA : (pair B.1 A.1).im = -(Real.sinh t) * (pair B.1 T).im := by
    conv_lhs => rw [hat]
    simp only [line, pair_add_right, pair_smul_right, conj_ofReal, hBZ, add_im,
      im_ofReal_mul, neg_im, ofReal_im, neg_zero, mul_zero, zero_add, Real.sinh_neg]
  have hBC : (pair B.1 C).im = Real.sinh (L-t) * (pair B.1 T).im := by
    rw [hct]
    simp only [line, pair_add_right, pair_smul_right, conj_ofReal, hBZ, add_im,
      im_ofReal_mul, neg_im, ofReal_im, neg_zero, mul_zero, zero_add]
  have hAN : pair A.1 N = (Real.sinh (-t) : ℂ) * pair T N := by
    conv_lhs => rw [hat]
    simp only [line, pair_add_left, pair_smul_left, hZN, mul_zero, zero_add]
  have hCN : pair C N = (Real.sinh (L-t) : ℂ) * pair T N := by
    rw [hct]
    simp only [line, pair_add_left, pair_smul_left, hZN, mul_zero, zero_add]
  have hTne : pair T N ≠ 0 := fun e => hTNi (by rw [e, zero_im])
  have hst := (Real.sinh_pos_iff.mpr ht).ne'
  have hsLt := (Real.sinh_pos_iff.mpr (sub_pos.mpr htL)).ne'
  refine ⟨?_, ?_, ?_⟩
  · refine { conjugate_symm := pair_conj
             sign_ne := by norm_num
             foot := ?_
             apex_norm := ?_
             pair_BZ := ?_
             pair_BZ_sign := ?_
             pair_AZ := ?_
             pair_AZ_sign := ?_
             pair_CZ := ?_
             pair_CZ_sign := ?_
             pair_BA := ?_
             pair_BC := ?_
             normal_B := ?_
             normal_Z := ?_
             normal_A := ?_
             normal_C := ?_
             normal_norm := hNN }
    · exact ⟨_, _, div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr htL)) (Real.sinh_pos_iff.mpr hL),
        div_pos (Real.sinh_pos_iff.mpr ht) (Real.sinh_pos_iff.mpr hL),
        line_eq_positive_mix A.1 U hL t⟩
    · simp [form_apply, B.property]
    · change (pair B.1 Z).im = 0
      simp [hBZ]
    · change 0 < (-1 : ℝ) * (pair B.1 Z).re
      simpa [hBZ] using hd
    · change (pair A.1 Z).im = 0
      simp [hAZ]
    · change 0 < (-1 : ℝ) * (pair A.1 Z).re
      simpa [hAZ] using Real.cosh_pos t
    · change (pair C Z).im = 0
      rw [hCZ, neg_im, ofReal_im, neg_zero]
    · change 0 < (-1 : ℝ) * (pair C Z).re
      rw [hCZ, neg_re, ofReal_re, neg_one_mul, neg_neg]
      exact Real.cosh_pos (L-t)
    · change (pair B.1 A.1).im ≠ 0
      rw [hBA]
      exact mul_ne_zero (neg_ne_zero.mpr hst) hBT
    · change (pair B.1 C).im ≠ 0
      rw [hBC]
      exact mul_ne_zero hsLt hBT
    · rw [form_apply, pair_conj B.1 N, hBN, map_zero]
    · rw [form_apply, pair_conj Z N, hZN, map_zero]
    · rw [form_apply, pair_conj A.1 N, conj_re, hAN, re_ofReal_mul, hTNr, mul_zero]
    · rw [form_apply, pair_conj C N, conj_re, hCN, re_ofReal_mul, hTNr, mul_zero]
  · rw [hAN, Real.sinh_neg, ofReal_neg]
    exact mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hst)) hTne
  · rw [hCN]
    exact mul_ne_zero (ofReal_ne_zero.mpr hsLt) hTne

set_option maxHeartbeats 1600000 in
/-- Supported-chord descent in the closure of the ordinary three-point
hull. The initial polar, and its aligned fan incidences, are constructed
from the two actual minimizing segments that define the open fan. -/
theorem ordinaryHull_aligned_boundary_chord_in_fan [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (A B : NegativeUnit E)
    {U R : Lift E} (hu : pair U U = 1) (ho : pair U A.1 = 0)
    (hR : pair R R = 1) (hRB : pair R B.1 = 0)
    {t L s K : ℝ} (ht : 0 < t) (htL : t < L) (hs : 0 < s) (hsK : s < K)
    (hFoot : lineLift B R hR hRB K = lineLift A U hu ho t)
    (hind : LinearIndependent ℂ (![B.1, A.1, line A.1 U L] : Fin 3 → Lift E))
    (hBT : (pair B.1 (line U A.1 t)).im ≠ 0) :
    let X := lineLift B R hR hRB s
    let C := lineLift A U hu ho L
    let Q := closure (ordinaryGeodesicHull {point A, point B, point C})
    ∀ V : Lift E, ∀ hv : pair V V = 1, ∀ hV : pair V X.1 = 0,
      ∀ m M : ℝ, 0 < m → m < M →
      point (lineLift X V hv hV M) ∈ Q →
      point (lineLift X V hv hV m) ∈ frontier Q →
      BoundaryFanEndpoint Q A.1 B.1 C.1 (lineLift X V hv hV M) →
      ∀ u ∈ Icc 0 M, point (lineLift X V hv hV u) ∈
        (fun r => point (lineLift B R hR hRB r)) '' Icc 0 K := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let X := lineLift B R hR hRB s
  let Z := lineLift A U hu ho t
  let C := lineLift A U hu ho L
  let Q := closure (ordinaryGeodesicHull {point A, point B, point C})
  have hclosed : IsClosed Q := isClosed_closure
  have hQ : ChordConvex Q := by
    dsimp only [Q]
    rw [closure_ordinaryGeodesicHull]
    exact closedHull_chordConvex _
  have hp (p : Point E) (hp : p ∈ ({point A, point B, point C} : Set (Point E))) : p ∈ Q :=
    subset_closure (fun _ h _ => h hp)
  have hFZ : lineLift B R hR hRB K = Z := hFoot
  have hZq : point Z ∈ Q := hQ A U hu ho L (hp _ (by simp)) (hp (point C) (by simp)) t
    ⟨ht.le, htL.le⟩
  have hXq : point X ∈ Q :=
    hQ B R hR hRB K (hp _ (by simp)) (hFoot.symm ▸ hZq) s ⟨hs.le, hsK.le⟩
  have hK0 := hs.trans hsK
  have hBZ : pair B.1 Z.1 = -(Real.cosh K : ℂ) := by
    rw [← hFZ]
    simpa only [line_zero, zero_sub, Real.cosh_neg] using line_pair B hR hRB 0 K
  let a := Real.sinh (K-s) / Real.sinh K
  let g := Real.sinh s / Real.sinh K
  have ha : 0 < a := div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hsK)) (Real.sinh_pos_iff.mpr hK0)
  have hg : 0 < g := div_pos (Real.sinh_pos_iff.mpr hs) (Real.sinh_pos_iff.mpr hK0)
  have hXZ : X.1 = (a : ℂ) • B.1 + (g : ℂ) • Z.1 := by
    rw [← hFZ]
    exact line_eq_positive_mix B.1 R hK0 s
  change ∀ V : Lift E, ∀ hv : pair V V = 1, ∀ hV : pair V X.1 = 0, _
  intro V hv hV m M hm hmM hY hfront hEnd u hu'
  let Y := lineLift X V hv hV M
  have hXfront := (frontier_endpoints_of_actual_chord hQ hclosed X hv hV hm hmM hXq hY hfront).1
  obtain ⟨N, hNX, hBN, hZN, hTNr, hTNi, hK, _⟩ :=
    ordinaryHull_aligned_fan_halfspace hDim A B X U hu ho ht htL hind
      (Real.cosh_pos K) ha hg zero_lt_one hBZ hBT
      (by rw [ofReal_one, one_smul]; exact hXZ.symm) hXfront
  have hN : N ≠ 0 := fun e => hTNi (by rw [e, pair_zero_right, zero_im])
  have hNN : pair N N ≠ 0 := by
    intro e
    have hp := horizontal_pos (by rw [X.property]; norm_num) hNX hN
    rw [e, zero_re] at hp
    exact lt_irrefl _ hp
  obtain ⟨F, hAN, hCN⟩ := alignedFan_of_edge_lifts A B hu ho ht htL (Real.cosh_pos K)
    hBZ hBT hBN hZN hTNr hTNi hNN
  have hEdge := aligned_boundary_chord_endpoint hQ hclosed F hAN hCN X hv hV hNX ha hg
    hXZ hK hm hmM hXq hY hfront hEnd
  change EdgeLift B.1 Z.1 Y.1 at hEdge
  rw [← hFZ] at hEdge
  have huM : chDist (point X) (point (lineLift X V hv hV u)) +
      chDist (point (lineLift X V hv hV u)) (point Y) = chDist (point X) (point Y) := by
    change chDist (point X) (point (lineLift X V hv hV u)) +
      chDist (point (lineLift X V hv hV u)) (point (lineLift X V hv hV M)) =
        chDist (point X) (point (lineLift X V hv hV M))
    rw [show point X = point (lineLift X V hv hV 0) by rw [lineLift_zero]]
    simp only [chDist_lineLift X hv hV, zero_sub, abs_neg, abs_of_nonneg hu'.1,
      abs_of_nonpos (sub_nonpos.mpr hu'.2), abs_of_nonneg (hm.trans hmM).le]
    ring
  exact subchord_stays_in_fan B hR hRB hK0 ⟨s, ⟨hs.le, hsK.le⟩, rfl⟩
    (point_on_segment_of_edgeLift B Y hR hRB hK0 hEdge) huM

#print axioms frontier_endpoints_of_actual_chord
#print axioms halfspace_boundary_chord_split
#print axioms aligned_boundary_chord_endpoint
#print axioms distinct_open_edges_no_frontier
#print axioms alignedFan_of_edge_lifts
#print axioms ordinaryHull_aligned_boundary_chord_in_fan

#print axioms pullback_centeredPolar
#print axioms frontier_chord_polar_components
#print axioms pullback_terminal_centeredPolar

end KKM.ComplexHyperbolic
