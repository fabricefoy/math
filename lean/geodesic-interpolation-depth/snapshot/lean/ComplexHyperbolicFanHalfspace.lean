import ComplexHyperbolicFanFrontier

/-! The inward half-space at a non-real open fan point in a complex
hyperbolic plane. The projected radial and foot directions give its
wall, and a nearby point on the actual edge chooses the orientation. -/

open Complex Set Filter
open scoped ComplexConjugate Topology

namespace KKM.ComplexHyperbolic

open TangentChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

private noncomputable def horizontalProjectionLinear (X : NegativeUnit E) :
    Lift E →ₗ[ℂ] Lift E where
  toFun := horizontalProjection X.1
  map_add' v w := by
    simp only [horizontalProjection, pair_add_left, add_smul]
    abel
  map_smul' r v := by
    simp [horizontalProjection, smul_add, smul_smul]

private theorem pair_projected_left {X N : Lift E} (hXN : pair X N = 0) (v : Lift E) :
    pair (horizontalProjection X v) N = pair v N := by
  simp only [horizontalProjection, pair_add_left, pair_smul_left, hXN, mul_zero, add_zero]

section Frame

variable [FiniteDimensional ℂ E]

/-- The projected radial and foot vectors form a complex basis of the
horizontal plane, and the aligned normal is obtained by one orthogonalization. -/
theorem aligned_fan_frame (hDim : Module.finrank ℂ E = 2)
    (X : NegativeUnit E) (B Z : Lift E) (T : Lift E)
    (hIndependent : LinearIndependent ℂ (![B, Z, T] : Fin 3 → Lift E))
    {a g c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hX : (a : ℂ) • B + (g : ℂ) • Z = (c : ℂ) • X.1) :
    let V := horizontalProjection X.1 Z
    let W := horizontalProjection X.1 T
    (∀ v : Lift E, pair v X.1 = 0 → ∃ α β : ℂ, v = α • V + β • W) ∧
      ∃ N : Lift E, pair N X.1 = 0 ∧ pair B N = 0 ∧ pair Z N = 0 ∧
        (pair T N).re = 0 ∧ (pair T N).im ≠ 0 := by
  classical
  dsimp only
  let P := horizontalProjectionLinear X
  let V := P Z
  let W := P T
  let b := basisOfLinearIndependentOfCardEqFinrank hIndependent (by
    rw [Module.finrank_prod, Module.finrank_self, hDim, Fintype.card_fin])
  have hb : ⇑b = (![B, Z, T] : Fin 3 → Lift E) :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbB : b 0 = B := congrFun hb 0
  have hbZ : b 1 = Z := congrFun hb 1
  have hbT : b 2 = T := congrFun hb 2
  have hB0 : b.repr B 0 = 1 := by rw [← hbB, Basis.repr_self]; simp
  have hZ0 : b.repr Z 0 = 0 := by rw [← hbZ, Basis.repr_self]; simp
  have hB2 : b.repr B 2 = 0 := by rw [← hbB, Basis.repr_self]; simp
  have hZ2 : b.repr Z 2 = 0 := by rw [← hbZ, Basis.repr_self]; simp
  have hT2 : b.repr T 2 = 1 := by rw [← hbT, Basis.repr_self]; simp
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hX0 : (a : ℂ) = (c : ℂ) * b.repr X.1 0 := by
    have h := congrArg (fun v => b.repr v 0) hX
    simpa only [map_smul, map_add, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hB0, hZ0, mul_one, mul_zero, add_zero] using h
  have hX2 : b.repr X.1 2 = 0 := by
    have h := congrArg (fun v => b.repr v 2) hX
    simp only [map_smul, map_add, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hB2, hZ2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc'
  have hX0ne : b.repr X.1 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hX0
    exact ha' hX0
  have hVne : V ≠ 0 := by
    intro he
    change Z + pair Z X.1 • X.1 = 0 at he
    have h := congrArg (fun v => b.repr v 0) he
    simp only [map_smul, map_add, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, smul_eq_mul, hZ0, zero_add] at h
    rw [(mul_eq_zero.mp h).resolve_right hX0ne, zero_smul, add_zero] at he
    exact b.ne_zero 1 (hbZ.trans he)
  have hV2 : b.repr V 2 = 0 := by
    change b.repr (Z + pair Z X.1 • X.1) 2 = 0
    simp [hZ2, hX2]
  have hW2 : b.repr W 2 = 1 := by
    change b.repr (T + pair T X.1 • X.1) 2 = 1
    simp [hT2, hX2]
  have hPX : P X.1 = 0 := by change X.1 + pair X.1 X.1 • X.1 = 0; simp [X.property]
  have hPB : P B = (-(g : ℂ) / (a : ℂ)) • V := by
    have h : (a : ℂ) • P B + (g : ℂ) • V = 0 := by
      simpa only [map_add, map_smul, hPX, smul_zero, V] using congrArg P hX
    have he := congrArg (fun v : Lift E => (a : ℂ)⁻¹ • v) (eq_neg_of_add_eq_zero_left h)
    simpa only [smul_neg, smul_smul, inv_mul_cancel₀ ha', one_smul, div_eq_mul_inv,
      neg_mul, neg_smul, mul_comm (a : ℂ)⁻¹ (g : ℂ)] using he
  refine ⟨?_, ?_⟩
  · intro v hv
    have h := b.sum_repr v
    rw [Fin.sum_univ_three, hbB, hbZ, hbT] at h
    have he := congrArg P h
    have hv' : P v = v := by
      change v + pair v X.1 • X.1 = v
      rw [hv, zero_smul, add_zero]
    simp only [map_add, map_smul, hv', hPB, V, W] at he
    refine ⟨b.repr v 0 * (-(g : ℂ) / (a : ℂ)) + b.repr v 1, b.repr v 2, ?_⟩
    simpa only [add_smul, smul_smul] using he.symm
  · have hXV : pair V X.1 = 0 := pair_horizontal X Z
    have hXW : pair W X.1 = 0 := pair_horizontal X T
    have hneg : (pair X.1 X.1).re < 0 := by rw [X.property]; norm_num
    have hVV : pair V V ≠ 0 := by
      intro e
      have hp := horizontal_pos hneg hXV hVne
      rw [e, zero_re] at hp
      exact lt_irrefl _ hp
    let k := pair W V / pair V V
    let D := W - k • V
    have hDne : D ≠ 0 := by
      intro he
      have h := congrArg (fun v => b.repr v 2) he
      simp only [D, map_sub, map_smul, map_zero, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.zero_apply, smul_eq_mul, hW2, hV2, mul_zero, sub_zero] at h
      exact one_ne_zero h
    have hDX : pair D X.1 = 0 := by
      simp only [D, pair_sub_left, pair_smul_left, hXV, hXW, mul_zero, sub_zero]
    have hDV : pair D V = 0 := by
      simp only [D, k, pair_sub_left, pair_smul_left, div_mul_cancel₀ _ hVV, sub_self]
    have hVD : pair V D = 0 := by rw [pair_conj D V, hDV, map_zero]
    let N := I • D
    have hNX : pair N X.1 = 0 := by simp [N, hDX]
    have hXN : pair X.1 N = 0 := by rw [pair_conj N X.1, hNX, map_zero]
    have hVN : pair V N = 0 := by simp [N, hVD]
    have hZN : pair Z N = 0 := by
      change pair (horizontalProjection X.1 Z) N = 0 at hVN
      rwa [pair_projected_left hXN] at hVN
    have hBN : pair B N = 0 := by
      have he := congrArg (fun v => pair v N) hX
      simp only [pair_add_left, pair_smul_left, hZN, hXN, mul_zero, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left ha'
    have hWN : pair W N = -I * pair D D := by
      have he : W = D + k • V := by dsimp only [D]; rw [sub_add_cancel]
      calc
        pair W N = pair D N + pair (k • V) N := by rw [he, pair_add_left]
        _ = _ := by simp [N, pair_smul_right, hVD]
    have hTN : pair T N = -I * pair D D := by
      change pair (horizontalProjection X.1 T) N = _ at hWN
      rwa [pair_projected_left hXN] at hWN
    have hDD := horizontal_pos hneg hDX hDne
    refine ⟨N, hNX, hBN, hZN, ?_, ?_⟩
    · simp [hTN, mul_re]
    · simp only [hTN, neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      exact neg_ne_zero.mpr hDD.ne'

end Frame

/-- A point on the open edge gives a strictly signed displacement
against either choice of aligned normal. -/
theorem edge_ray_off_fan_wall (X Z : NegativeUnit E) {B T N : Lift E}
    (hTT : pair T T = 1) (hTZ : pair T Z.1 = 0)
    {d a g c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hBZ : pair B Z.1 = -(d : ℂ)) (hBT : (pair B T).im ≠ 0)
    (hX : (a : ℂ) • B + (g : ℂ) • Z.1 = (c : ℂ) • X.1)
    (hNX : pair N X.1 = 0) (hZN : pair Z.1 N = 0)
    (hTNr : (pair T N).re = 0) (hTNi : (pair T N).im ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (pair (chartValue X (point (lineLift Z T hTT hTZ s))) N).re ≠ 0 := by
  have hXZ : pair Z.1 B = -(d : ℂ) := by rw [pair_conj B Z.1, hBZ, map_neg, conj_ofReal]
  have hZX : (pair Z.1 X.1).im = 0 := by
    have h := congrArg (fun v => (pair Z.1 v).im) hX
    simp only [pair_add_right, pair_smul_right, conj_ofReal, hXZ, Z.property,
      add_im, im_ofReal_mul, neg_im, ofReal_im, one_im, neg_zero, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc.ne'
  have hTB : (pair T B).im ≠ 0 := by
    rw [pair_conj B T, conj_im]
    exact neg_ne_zero.mpr hBT
  have hTX : (pair T X.1).im ≠ 0 := by
    have h := congrArg (fun v => (pair T v).im) hX
    simp only [pair_add_right, pair_smul_right, conj_ofReal, hTZ, add_im,
      im_ofReal_mul, zero_im, mul_zero, add_zero] at h
    intro he
    rw [he, mul_zero] at h
    exact (mul_ne_zero ha.ne' hTB) h
  have hXN : pair X.1 N = 0 := by rw [pair_conj N X.1, hNX, map_zero]
  let Y := lineLift Z T hTT hTZ s
  have hYX : (pair Y.1 X.1).im ≠ 0 := by
    change (pair (line Z.1 T s) X.1).im ≠ 0
    simp only [line, pair_add_left, pair_smul_left, add_im, im_ofReal_mul, hZX, mul_zero, zero_add]
    exact mul_ne_zero (Real.sinh_pos_iff.mpr hs).ne' hTX
  have hYN : pair Y.1 N = (Real.sinh s : ℂ) * pair T N := by
    change pair (line Z.1 T s) N = _
    simp only [line, pair_add_left, pair_smul_left, hZN, mul_zero, zero_add]
  have hYNr : (pair Y.1 N).re = 0 := by rw [hYN, re_ofReal_mul, hTNr, mul_zero]
  have hYNi : (pair Y.1 N).im ≠ 0 := by
    rw [hYN, im_ofReal_mul]
    exact mul_ne_zero (Real.sinh_pos_iff.mpr hs).ne' hTNi
  change (pair (chartValue X (point Y)) N).re ≠ 0
  rw [chartValue, affineCoord_point, affineVector, pair_sub_left, pair_smul_left, hXN, sub_zero,
    neg_mul, mul_comm (pair Y.1 X.1)⁻¹, ← div_eq_mul_inv, neg_re, div_re, hYNr, zero_mul,
    zero_div, zero_add]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hYNi hYX) (normSq_pos.mpr (pair_ne_zero X Y)).ne')

private theorem pair_neg_right (u v : Lift E) : pair u (-v) = -pair u v := by
  rw [← neg_one_smul ℂ v, pair_smul_right, map_neg, map_one, neg_mul, one_mul]

set_option maxHeartbeats 1000000 in
/-- The actual cone at a non-real open fan point is the inward
half-space in the horizontal plane. A nearby ray on its edge
selects the sign of the aligned normal. -/
theorem aligned_fan_halfspace [FiniteDimensional ℂ E] (hDim : Module.finrank ℂ E = 2)
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    (X B Z : NegativeUnit E) (hfront : point X ∈ frontier Q) (hB : point B ∈ Q)
    (T : Lift E) (hTT : pair T T = 1) (hTZ : pair T Z.1 = 0)
    (hEdge : ∀ᶠ s : ℝ in 𝓝 0, point (lineLift Z T hTT hTZ s) ∈ Q)
    (hIndependent : LinearIndependent ℂ (![B.1, Z.1, T] : Fin 3 → Lift E))
    {d a g c : ℝ} (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) (hc : 0 < c)
    (hBZ : pair B.1 Z.1 = -(d : ℂ)) (hBT : (pair B.1 T).im ≠ 0)
    (hX : (a : ℂ) • B.1 + (g : ℂ) • Z.1 = (c : ℂ) • X.1) :
    ∃ N : Lift E, pair N X.1 = 0 ∧ pair B.1 N = 0 ∧ pair Z.1 N = 0 ∧
      (pair T N).re = 0 ∧ (pair T N).im ≠ 0 ∧
      tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re} ∧
      ∃ s : ℝ, 0 < s ∧ point (lineLift Z T hTT hTZ s) ∈ Q ∧
        0 < (pair (chartValue X (point (lineLift Z T hTT hTZ s))) N).re := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hx : point X ∈ Q := hclosed.closure_eq ▸ hfront.1
  have hproper := centered_cone_proper_of_frontier hQ hclosed X hfront
  obtain ⟨hspan, N, hNX, hBN, hZN, hTNr, hTNi⟩ :=
    aligned_fan_frame hDim X B.1 Z.1 T hIndependent ha hc hX
  let z (s : ℝ) := (lineLift Z T hTT hTZ s).1
  have hz₀ : z 0 = Z.1 := line_zero Z.1 T
  have hz' : HasDerivAt z T 0 := by
    have hcos : HasDerivAt (fun s : ℝ => (Real.cosh s : ℂ)) (Real.sinh 0 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cosh 0)
    have hsin : HasDerivAt (fun s : ℝ => (Real.sinh s : ℂ)) (Real.cosh 0 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_sinh 0)
    simpa only [z, lineLift, line, Real.sinh_zero, Real.cosh_zero, ofReal_zero, ofReal_one,
      zero_smul, one_smul, zero_add] using (hcos.smul_const Z.1).add (hsin.smul_const T)
  have hzQ : ∀ᶠ s : ℝ in 𝓝 0, RepresentsIn Q (z s) :=
    hEdge.mono fun s hs => representsIn_unit (lineLift Z T hTT hTZ s) hs
  have hZT : pair Z.1 T = 0 := by rw [pair_conj T Z.1, hTZ, map_zero]
  obtain ⟨hV, hW⟩ := fan_plane_mem_chartLineality hQ X hx (representsIn_unit B hB)
    Z hz₀ hz' hzQ hd ha hg hc hBZ hZT hBT hX
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp hEdge
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hy : point (lineLift Z T hTT hTZ s) ∈ Q := he (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    exact half_lt_self hr)
  let w := chartValue X (point (lineLift Z T hTT hTZ s))
  have hw : w ∈ tangentCone (chartImage X Q) 0 := chartValue_mem_centered_cone hQ X hx hy
  have hwne : (pair w N).re ≠ 0 :=
    edge_ray_off_fan_wall X Z hTT hTZ ha hc hBZ hBT hX hNX hZN hTNr hTNi hs
  have finish (M : Lift E) (hMX : pair M X.1 = 0) (hBM : pair B.1 M = 0)
      (hZM : pair Z.1 M = 0) (hTMr : (pair T M).re = 0) (hTMi : (pair T M).im ≠ 0)
      (hpos : 0 < (pair w M).re) :
      pair M X.1 = 0 ∧ pair B.1 M = 0 ∧ pair Z.1 M = 0 ∧
        (pair T M).re = 0 ∧ (pair T M).im ≠ 0 ∧
        tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v M).re} ∧
        ∃ s : ℝ, 0 < s ∧ point (lineLift Z T hTT hTZ s) ∈ Q ∧
          0 < (pair (chartValue X (point (lineLift Z T hTT hTZ s))) M).re := by
    have hXM : pair X.1 M = 0 := by rw [pair_conj M X.1, hMX, map_zero]
    have hwall := fan_wall_mem_chartLineality hQ X hx hV hW hspan
      (by rw [pair_projected_left hXM, hZM])
      (by rw [pair_projected_left hXM, hTMr])
      (by rw [pair_projected_left hXM]; exact hTMi)
    exact ⟨hMX, hBM, hZM, hTMr, hTMi,
      chart_halfspace_of_wall hQ X hx M hwall hproper hw hpos, s, hs, hy, hpos⟩
  rcases lt_or_gt_of_ne hwne with hn | hp
  · refine ⟨-N, finish (-N) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [← neg_one_smul ℂ N, pair_smul_left, hNX, mul_zero]
    · rw [pair_neg_right, hBN, neg_zero]
    · rw [pair_neg_right, hZN, neg_zero]
    · rw [pair_neg_right, neg_re, hTNr, neg_zero]
    · rw [pair_neg_right, neg_im]; exact neg_ne_zero.mpr hTNi
    · rw [pair_neg_right, neg_re]; exact neg_pos.mpr hn
  · exact ⟨N, finish N hNX hBN hZN hTNr hTNi hp⟩

theorem line_translate (A U : Lift E) (t s : ℝ) :
    line (line A U t) (line U A t) s = line A U (t + s) := by
  simp only [line, Real.cosh_add, Real.sinh_add, ofReal_add, ofReal_mul,
    smul_add, smul_smul, add_smul]
  module

private theorem line_tangent_unit (A : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U A.1 = 0) (t : ℝ) :
    pair (line U A.1 t) (line U A.1 t) = 1 := by
  have ho' : pair A.1 U = 0 := by rw [pair_conj U A.1, ho, map_zero]
  have he : pair (line U A.1 t) (line U A.1 t) =
      ((Real.cosh t ^ 2 - Real.sinh t ^ 2 : ℝ) : ℂ) := by
    simp only [line, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
      conj_ofReal, A.property, hu, ho, ho', mul_zero, zero_mul, mul_neg, mul_one, add_zero,
      zero_add, ofReal_sub, ofReal_pow]
    ring
  rw [he, Real.cosh_sq_sub_sinh_sq, ofReal_one]

private theorem line_tangent_horizontal (A : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U A.1 = 0) (t : ℝ) :
    pair (line U A.1 t) (line A.1 U t) = 0 := by
  have ho' : pair A.1 U = 0 := by rw [pair_conj U A.1, ho, map_zero]
  simp only [line, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
    conj_ofReal, A.property, hu, ho, ho', mul_zero, zero_mul, mul_neg, mul_one, add_zero, zero_add]
  ring

private theorem fan_frame_independent [FiniteDimensional ℂ E] (hDim : Module.finrank ℂ E = 2)
    (A B : NegativeUnit E) (U : Lift E) (L t : ℝ)
    (hind : LinearIndependent ℂ (![B.1, A.1, line A.1 U L] : Fin 3 → Lift E)) :
    LinearIndependent ℂ (![B.1, line A.1 U t, line U A.1 t] : Fin 3 → Lift E) := by
  let P := (![B.1, line A.1 U t, line U A.1 t] : Fin 3 → Lift E)
  let S := Submodule.span ℂ (range P)
  have hdim : Fintype.card (Fin 3) = Module.finrank ℂ (Lift E) := by
    rw [Module.finrank_prod, Module.finrank_self, hDim, Fintype.card_fin]
  have hB : B.1 ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hZ : line A.1 U t ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hT : line U A.1 t ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hline (s : ℝ) : line (line A.1 U t) (line U A.1 t) s ∈ S :=
    S.add_mem (S.smul_mem _ hZ) (S.smul_mem _ hT)
  have hA := hline (-t)
  rw [line_translate, add_neg_cancel, line_zero] at hA
  have hC := hline (L-t)
  rw [line_translate, add_sub_cancel] at hC
  have htop : S = ⊤ := by
    apply top_unique
    rw [← hind.span_eq_top_of_card_eq_finrank hdim]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hB
    · exact hA
    · exact hC
  change LinearIndependent ℂ P
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 3) = Module.finrank ℂ S
  rw [htop, finrank_top]
  exact hdim

set_option maxHeartbeats 1000000 in
/-- The half-space specialized to the closure of the ordinary hull of
three rays. The foot and the strict sign witness lie on the original
generator edge, with parameter strictly between its endpoints. -/
theorem ordinaryHull_aligned_fan_halfspace [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (A B X : NegativeUnit E)
    (U : Lift E) (hu : pair U U = 1) (ho : pair U A.1 = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L)
    (hind : LinearIndependent ℂ (![B.1, A.1, line A.1 U L] : Fin 3 → Lift E))
    {d a g c : ℝ} (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) (hc : 0 < c)
    (hBZ : pair B.1 (line A.1 U t) = -(d : ℂ))
    (hBT : (pair B.1 (line U A.1 t)).im ≠ 0)
    (hX : (a : ℂ) • B.1 + (g : ℂ) • line A.1 U t = (c : ℂ) • X.1) :
    let C := point (lineLift A U hu ho L)
    let Q := closure (ordinaryGeodesicHull {point A, point B, C})
    point X ∈ frontier Q →
    ∃ N : Lift E, pair N X.1 = 0 ∧ pair B.1 N = 0 ∧ pair (line A.1 U t) N = 0 ∧
      (pair (line U A.1 t) N).re = 0 ∧ (pair (line U A.1 t) N).im ≠ 0 ∧
      tangentCone (chartImage X Q) 0 = {v | pair v X.1 = 0 ∧ 0 ≤ (pair v N).re} ∧
      ∃ u ∈ Ioo 0 L, 0 < (pair (chartValue X (point (lineLift A U hu ho u))) N).re := by
  let C := point (lineLift A U hu ho L)
  let Q := closure (ordinaryGeodesicHull {point A, point B, C})
  change point X ∈ frontier Q → _
  intro hfront
  have hClosed : IsClosed Q := isClosed_closure
  have hp (p : Point E) (hp : p ∈ ({point A, point B, C} : Set (Point E))) : p ∈ Q :=
    subset_closure (fun _ h _ => h hp)
  have hQ : ChordConvex Q := by
    dsimp only [Q]
    rw [closure_ordinaryGeodesicHull]
    exact closedHull_chordConvex _
  have hC (u : ℝ) (h : u ∈ Icc 0 L) : point (lineLift A U hu ho u) ∈ Q :=
    hQ A U hu ho L (hp _ (by simp)) (hp _ (by simp [C])) u h
  let Z := lineLift A U hu ho t
  let T := line U A.1 t
  have hTT : pair T T = 1 := line_tangent_unit A hu ho t
  have hTZ : pair T Z.1 = 0 := line_tangent_horizontal A hu ho t
  have hshift (s : ℝ) : lineLift Z T hTT hTZ s = lineLift A U hu ho (t+s) :=
    Subtype.ext (line_translate A.1 U t s)
  have hR : 0 < min t (L-t) := lt_min ht (sub_pos.mpr htL)
  have hEdge : ∀ᶠ s : ℝ in 𝓝 0, point (lineLift Z T hTT hTZ s) ∈ Q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at hs
    rw [hshift]
    exact hC _ ⟨by linarith [(abs_lt.mp hs.1).1], by linarith [(abs_lt.mp hs.2).2]⟩
  obtain ⟨N, hNX, hBN, hZN, hTNr, hTNi, hK, _⟩ :=
    aligned_fan_halfspace hDim hQ hClosed X B Z hfront (hp _ (by simp))
      T hTT hTZ hEdge (fan_frame_independent hDim A B U L t hind)
      hd ha hg hc hBZ hBT hX
  -- Test a parameter strictly inside this generator edge.
  let s' := (L-t)/2
  have hs' : 0 < s' := half_pos (sub_pos.mpr htL)
  have hu' : t+s' ∈ Ioo 0 L := ⟨add_pos ht hs', by dsimp [s']; linarith⟩
  have hne := edge_ray_off_fan_wall X Z hTT hTZ ha hc hBZ hBT hX hNX hZN hTNr hTNi hs'
  rw [hshift] at hne
  have hm := chartValue_mem_centered_cone hQ X (hClosed.closure_eq ▸ hfront.1)
    (hC _ (Ioo_subset_Icc_self hu'))
  rw [hK] at hm
  exact ⟨N, hNX, hBN, hZN, hTNr, hTNi, hK, t+s', hu', lt_of_le_of_ne hm.2 hne.symm⟩

#print axioms aligned_fan_frame
#print axioms edge_ray_off_fan_wall
#print axioms aligned_fan_halfspace
#print axioms ordinaryHull_aligned_fan_halfspace

end KKM.ComplexHyperbolic
