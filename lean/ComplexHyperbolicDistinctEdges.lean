import ComplexHyperbolicChordDescent

/-! The phase and two-sided edge directions in a common vertex's
affine chart. -/

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace KKM.ComplexHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

set_option maxHeartbeats 1000000 in
/-- The nonreal affine pairing controls both the alignment phase
and the imaginary tangent test on the actual joining chord. -/
theorem distinct_edge_phase (A X : NegativeUnit E) {U v w : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (hvA : pair v A.1 = 0) (hwA : pair w A.1 = 0) (hd : (pair v w).im ≠ 0)
    {a b magnitude L : ℝ} {phase : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hm : magnitude ≠ 0)
    (hX : X.1 = (magnitude : ℂ) • (A.1 + (a : ℂ) • v))
    (hY : (lineLift X U hu ho L).1 = phase • (A.1 + (b : ℂ) • w)) :
    phase.im ≠ 0 ∧ (pair v U).im ≠ 0 := by
  let Y := lineLift X U hu ho L
  let H := (-1 : ℂ) + ((a*b : ℝ) : ℂ) * pair v w
  have hAv : pair A.1 v = 0 := by rw [pair_conj v A.1, hvA, map_zero]
  have hAw : pair A.1 w = 0 := by rw [pair_conj w A.1, hwA, map_zero]
  have hXY : pair X.1 Y.1 = -(Real.cosh L : ℂ) := by
    simpa only [Y, line_zero, zero_sub, Real.cosh_neg] using line_pair X hu ho 0 L
  have hEq : (magnitude : ℂ) * conj phase * H = -(Real.cosh L : ℂ) := by
    rw [← hXY, hX, show Y.1 = _ from hY]
    simp only [pair_smul_left, pair_smul_right, pair_add_left, pair_add_right, conj_ofReal,
      hvA, hAw, A.property, mul_zero, add_zero, zero_add, H, ofReal_mul]
    ring
  have hHi : H.im ≠ 0 := by
    dsimp only [H]
    simp only [add_im, neg_im, one_im, neg_zero, zero_add, im_ofReal_mul]
    exact mul_ne_zero (mul_ne_zero ha hb) hd
  have hH : H ≠ 0 := fun e => hHi (by rw [e, zero_im])
  have hden : magnitude * normSq H ≠ 0 := mul_ne_zero hm (normSq_pos.mpr hH).ne'
  let r := -Real.cosh L / (magnitude * normSq H)
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Real.cosh_pos L).ne') hden
  have hp : phase = (r : ℂ) * H := by
    have e := congrArg conj hEq
    simp only [map_mul, conj_ofReal, conj_conj, map_neg] at e
    have e' := congrArg (fun z : ℂ => H * z) e
    change H * ((magnitude : ℂ) * phase * conj H) = H * (-(Real.cosh L : ℂ)) at e'
    rw [show H * ((magnitude : ℂ) * phase * conj H) =
      phase * ((magnitude : ℂ) * (H * conj H)) by ring, mul_conj, ← ofReal_mul] at e'
    dsimp only [r]
    rw [ofReal_div, ofReal_neg]
    apply (mul_right_cancel₀ (ofReal_ne_zero.mpr hden))
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hden)]
    exact e'.trans (mul_comm _ _)
  have htest := ComplexHullBoundary.aligned_edge_nonreal (σ := -1) (s := a) (t := b)
    (μ := r) (p := 0) (d := pair v w) (by norm_num) ha hb hr hd
  have hpim : phase.im ≠ 0 := by
    rw [hp]
    simpa only [H, ofReal_neg, ofReal_one] using htest.1
  have hvYi : (pair v Y.1).im ≠ 0 := by
    rw [show Y.1 = _ from hY, pair_smul_right, pair_add_right, pair_smul_right,
      conj_ofReal, hvA, zero_add, hp, map_mul, conj_ofReal]
    simpa only [ofReal_neg, ofReal_one, ofReal_zero, sub_zero, H] using htest.2
  have hvXi : (pair v X.1).im = 0 := by
    rw [hX, pair_smul_right, pair_add_right, hvA, zero_add, pair_smul_right,
      conj_ofReal, conj_ofReal, im_ofReal_mul, im_ofReal_mul, pair_self_im, mul_zero, mul_zero]
  have hVi : (pair v U).im ≠ 0 := by
    intro e
    apply hvYi
    change (pair v (line X.1 U L)).im = 0
    rw [line, pair_add_right, pair_smul_right, pair_smul_right, conj_ofReal, conj_ofReal,
      add_im, im_ofReal_mul, im_ofReal_mul, hvXi, e, mul_zero, mul_zero, add_zero]
  exact ⟨hpim, hVi⟩

private theorem affine_edge_represents {Q : Set (Point E)} (hQ : ChordConvex Q)
    (A : NegativeUnit E) (hA : point A ∈ Q) {v : Lift E} (hvA : pair v A.1 = 0)
    (hV : RepresentsIn Q (A.1+v)) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    RepresentsIn Q (A.1 + (a : ℂ) • v) := by
  have hAv : pair A.1 v = 0 := by rw [pair_conj v A.1, hvA, map_zero]
  have h := phaseMix_mem Q hQ (representsIn_unit A hA) hV (sub_pos.mpr ha.2) ha.1
  have he : phaseMix A.1 (A.1 + v) (1-a) a = A.1 + (a : ℂ) • v := by
    rw [phaseMix, pair_add_right, A.property, hAv, add_zero, neg_neg, mul_one, smul_add,
      ← add_assoc, ← add_smul, ← ofReal_add, sub_add_cancel, ofReal_one, one_smul]
  rwa [he] at h

set_option maxHeartbeats 1200000 in
/-- Distinct affine edges of the closed hull cannot be joined along
the frontier. The test-ray perturbations are inside the actual edges. -/
theorem distinct_affine_edges_no_frontier [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    (A X : NegativeUnit E) {U v w : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (hvA : pair v A.1 = 0) (hwA : pair w A.1 = 0) (hd : (pair v w).im ≠ 0)
    (hspan : Submodule.span ℂ ({(A : Lift E), v, w} : Set (Lift E)) = ⊤)
    (hA : point A ∈ Q) (hv : RepresentsIn Q (A.1+v)) (hw : RepresentsIn Q (A.1+w))
    {t L a b magnitude : ℝ} {phase : ℂ} (ht : 0 < t) (htL : t < L)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hm : magnitude ≠ 0)
    (hx : point X ∈ Q) (hy : point (lineLift X U hu ho L) ∈ Q)
    (hX : X.1 = (magnitude : ℂ) • (A.1 + (a : ℂ) • v))
    (hY : (lineLift X U hu ho L).1 = phase • (A.1 + (b : ℂ) • w)) :
    point (lineLift X U hu ho t) ∉ frontier Q := by
  obtain ⟨hphase, hIm⟩ := distinct_edge_phase A X hu ho hvA hwA hd ha.1.ne' hb.1.ne' hm hX hY
  have hp : phase ≠ 0 := fun e => hphase (by rw [e, zero_im])
  have hleft : Continuous (fun e : ℝ => a + e/magnitude) :=
    continuous_const.add (continuous_id.div_const _)
  have ha' : ∀ᶠ e : ℝ in 𝓝 0, a + e/magnitude ∈ Ioo 0 1 := by
    apply hleft.continuousAt.eventually (isOpen_Ioo.mem_nhds _)
    simpa only [zero_div, add_zero] using ha
  have hright : Continuous (fun e : ℝ => b + e) := continuous_const.add continuous_id
  have hb' : ∀ᶠ e : ℝ in 𝓝 0, b + e ∈ Ioo 0 1 := by
    apply hright.continuousAt.eventually (isOpen_Ioo.mem_nhds _)
    simpa only [add_zero] using hb
  apply distinct_open_edges_no_frontier hQ hclosed X hu ho ht htL hx hy
    ha.1.ne' hb.1.ne' hm hphase hIm hspan hX hY
  · filter_upwards [ha'] with e he
    have h := (affine_edge_represents hQ A hA hvA hv he).smul (ofReal_ne_zero.mpr hm)
    have he' : (magnitude : ℂ) * ((a + e/magnitude : ℝ) : ℂ) =
        (magnitude : ℂ) * (a : ℂ) + (e : ℂ) := by
      rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, mul_add, mul_comm magnitude (e/magnitude),
        div_mul_cancel₀ _ hm]
    rw [hX, smul_add] 
    simpa only [smul_add, smul_smul, he', add_smul, add_assoc] using h
  · filter_upwards [hb'] with e he
    have h := (affine_edge_represents hQ A hA hwA hw he).smul hp
    rw [hY, smul_add]
    simp only [smul_add, smul_smul, ofReal_add, mul_add, add_smul, add_assoc] at h ⊢
    rw [mul_comm (e : ℂ) phase]
    exact h

#print axioms distinct_affine_edges_no_frontier

end KKM.ComplexHyperbolic
