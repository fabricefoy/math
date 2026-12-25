import ComplexHyperbolicHullStages
import ComplexHyperbolicDistinctEdges

/-! The finite-stage boundary theorem for the actual global
interpolation, from oriented edge and fan lift representations. -/

open Set Complex
open scoped unitInterval ComplexConjugate LinearAlgebra.Projectivization

namespace KKM.ComplexHyperbolic

open HullStageDescent
open ComplexHullBoundary (edges fans)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- A negative-aligned endpoint is the actual unit endpoint of the
minimizing lift starting at the prescribed initial lift. -/
theorem minimizing_lift_at_aligned_endpoint (X Y : NegativeUnit E)
    (hne : point X ≠ point Y) (him : (pair Y.1 X.1).im = 0)
    (hneg : (pair Y.1 X.1).re < 0) :
    ∃ U : Lift E, ∃ hu : pair U U = 1, ∃ ho : pair U X.1 = 0,
      lineLift X U hu ho (chDist (point X) (point Y)) = Y := by
  obtain ⟨U, hu, ho, hq⟩ := minimizing_chord_lift_from X (point Y) hne
  let L := chDist (point X) (point Y)
  let Z := lineLift X U hu ho L
  have hz : point Z = point Y := hq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val hz.symm)
  have hcNorm := norm_factor_of_neg_units (x := Y) (y := Z) hc.symm
  have hcEq : pair Y.1 X.1 = c * -(Real.cosh L : ℂ) := by
    rw [← hc, pair_smul_left]
    congr 1
    change pair (line X.1 U L) X.1 = _
    simpa only [line_zero, sub_zero] using line_pair X hu ho L 0
  have hci : c.im = 0 := by
    have h := congrArg Complex.im hcEq
    simp only [mul_im, him, mul_zero, zero_add, neg_im, ofReal_im, neg_zero,
      neg_re, ofReal_re] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (neg_ne_zero.mpr (Real.cosh_pos L).ne')
  have hcr : 0 < c.re := by
    have h := congrArg Complex.re hcEq
    simp only [mul_re, neg_im, ofReal_im, neg_zero, mul_zero, sub_zero, neg_re, ofReal_re] at h
    by_contra! he
    linarith [mul_nonneg_of_nonpos_of_nonpos he (neg_nonpos.mpr (Real.cosh_pos L).le)]
  have hcre : (c.re : ℂ) = c := Complex.ext rfl hci.symm
  have hcrone : c.re = 1 := by
    rw [← hcre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcr] at hcNorm
    exact hcNorm
  have hc1 : c = 1 := by rw [← hcre, hcrone, ofReal_one]
  refine ⟨U, hu, ho, Subtype.ext ?_⟩
  rw [hc1, one_smul] at hc
  exact hc

set_option maxHeartbeats 1600000 in
/-- An open generator fan has compatible unit lifts for its
opposite edge and radial chord. -/
theorem open_fan_minimizing_lifts [FiniteDimensional ℂ E] (hDim : Module.finrank ℂ E = 2)
    {a b c z p : Point E} (hac : a ≠ c) (hbz : b ≠ z)
    (hn : (pair (chartValue (unitRep a) b) (chartValue (unitRep a) c)).im ≠ 0)
    (hspan : Submodule.span ℂ
      ({((unitRep a).1 : Lift E), chartValue (unitRep a) b, chartValue (unitRep a) c} :
        Set (Lift E)) = ⊤)
    {f g : I} (hf₀ : 0 < (f : ℝ)) (hf₁ : (f : ℝ) < 1)
    (hg₀ : 0 < (g : ℝ)) (hg₁ : (g : ℝ) < 1)
    (hf : chordFraction a c f = z) (hg : chordFraction b z g = p) :
    ∃ (A B : NegativeUnit E) (U R : Lift E)
      (hu : pair U U = 1) (ho : pair U A.1 = 0) (hR : pair R R = 1) (hRB : pair R B.1 = 0)
      (t L s K : ℝ),
      point A = a ∧ point B = b ∧ point (lineLift A U hu ho L) = c ∧
      point (lineLift A U hu ho t) = z ∧ point (lineLift B R hR hRB s) = p ∧
      0 < t ∧ t < L ∧ 0 < s ∧ s < K ∧ lineLift B R hR hRB K = lineLift A U hu ho t ∧
      LinearIndependent ℂ (![B.1, A.1, line A.1 U L] : Fin 3 → Lift E) ∧
      (pair B.1 (line U A.1 t)).im ≠ 0 := by
  let A := unitRep a
  have hA : point A = a := point_unitRep a
  obtain ⟨U, hu, ho, hC⟩ := minimizing_chord_lift_from A c (by rwa [hA])
  let L := dist a c
  have hL : 0 < L := dist_pos.mpr hac
  let C := lineLift A U hu ho L
  have hCp : point C = c := by simpa only [hA] using hC
  let t := (f : ℝ) * L
  have ht : 0 < t := mul_pos hf₀ hL
  have htL : t < L := mul_lt_of_lt_one_left hL hf₁
  let Z := lineLift A U hu ho t
  have hZp : point Z = z := by
    have he := chordFraction_of_line A hu ho hL.le f
    rw [hA, hCp, hf] at he
    exact he.symm
  obtain ⟨B, hB, hBZ⟩ := exists_aligned_unit Z (unitRep b)
  have hBp : point B = b := hB.trans (point_unitRep b)
  have hBi : (pair Z.1 B.1).im = 0 := by
    rw [pair_conj B.1 Z.1, hBZ, conj_im, neg_im, ofReal_im, neg_zero, neg_zero]
  have hBr : (pair Z.1 B.1).re < 0 := by
    rw [pair_conj B.1 Z.1, hBZ, conj_re, neg_re, ofReal_re]
    exact neg_neg_of_pos (Real.cosh_pos _)
  obtain ⟨R, hR, hRB, hFoot⟩ := minimizing_lift_at_aligned_endpoint B Z
    (by rwa [hBp, hZp]) hBi hBr
  let K := dist b z
  have hK : 0 < K := dist_pos.mpr hbz
  have hFoot' : lineLift B R hR hRB K = Z := by simpa only [hBp, hZp] using hFoot
  let s := (g : ℝ) * K
  have hs : 0 < s := mul_pos hg₀ hK
  have hsK : s < K := mul_lt_of_lt_one_left hK hg₁
  have hXp : point (lineLift B R hR hRB s) = p := by
    have he := chordFraction_of_line B hR hRB hK.le g
    rw [hFoot', hBp, hZp, hg] at he
    exact he.symm
  let v := chartValue A b
  let w := chartValue A c
  have hvA : pair v A.1 = 0 := chartValue_horizontal A b
  have hBrep := negativeUnit_affine_rep A B
  rw [hBp] at hBrep
  have hCrep := negativeUnit_affine_rep A C
  rw [hCp] at hCrep
  refine ⟨A, B, U, R, hu, ho, hR, hRB, t, L, s, K, hA, hBp, hCp, hZp, hXp,
    ht, htL, hs, hsK, hFoot', ?_, ?_⟩
  · let P := (![B.1, A.1, C.1] : Fin 3 → Lift E)
    let S := Submodule.span ℂ (range P)
    have hAS : A.1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hBS : B.1 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hCS : C.1 ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have hgeom (D : NegativeUnit E) {V : Lift E} (hD : D.1 ∈ S)
        (hRep : D.1 = chartScale A.1 D.1 • (A.1 + V)) : V ∈ S := by
      have h := S.sub_mem (S.smul_mem (chartScale A.1 D.1)⁻¹ hD) hAS
      have he := congrArg (fun x : Lift E => (chartScale A.1 D.1)⁻¹ • x - A.1) hRep
      dsimp only at he
      rw [smul_smul, inv_mul_cancel₀ (chartScale_ne A D), one_smul, add_sub_cancel_left] at he
      rwa [← he]
    have htop : S = ⊤ := by
      apply top_unique
      rw [← hspan]
      apply Submodule.span_le.mpr
      intro f hf
      simp only [mem_insert_iff, mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact hAS
      · exact hgeom B hBS hBrep
      · exact hgeom C hCS hCrep
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 3) = Module.finrank ℂ S
    rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self, hDim, Fintype.card_fin]
  · intro hi
    have hZim : (pair B.1 Z.1).im = 0 := by rw [hBZ, neg_im, ofReal_im, neg_zero]
    let T := line U A.1 t
    have hTi : (pair B.1 T).im = 0 := hi
    have hAi : (pair B.1 A.1).im = 0 := by
      conv_lhs =>
        rw [show A.1 = line Z.1 T (-t) by
          change A.1 = line (line A.1 U t) (line U A.1 t) (-t)
          rw [line_translate, add_neg_cancel, line_zero]]
      change (pair B.1 ((Real.cosh (-t) : ℂ) • Z.1 + (Real.sinh (-t) : ℂ) • T)).im = 0
      simp only [pair_add_right, pair_smul_right, conj_ofReal, add_im,
        im_ofReal_mul, hZim, hTi, mul_zero, zero_add]
    have hUi : (pair B.1 U).im = 0 := by
      conv_lhs =>
        rw [show U = line T Z.1 (-t) by
          change U = line (line U A.1 t) (line A.1 U t) (-t)
          rw [line_translate, add_neg_cancel, line_zero]]
      change (pair B.1 ((Real.cosh (-t) : ℂ) • T + (Real.sinh (-t) : ℂ) • Z.1)).im = 0
      simp only [pair_add_right, pair_smul_right, conj_ofReal, add_im,
        im_ofReal_mul, hZim, hTi, mul_zero, zero_add]
    let k := chartScale A.1 B.1
    have hBi : k.im = 0 := by
      rw [hBrep, pair_smul_left, pair_add_left, A.property, hvA, add_zero,
        mul_neg, mul_one, neg_im, neg_eq_zero] at hAi
      exact hAi
    have hk : k.re ≠ 0 := by
      intro e
      exact chartScale_ne A B (Complex.ext e hBi)
    have hAU : pair A.1 U = 0 := by rw [pair_conj U A.1, ho, map_zero]
    rw [hBrep, pair_smul_left, pair_add_left, hAU, zero_add, mul_im,
      show (chartScale A.1 B.1).im = 0 from hBi, zero_mul, add_zero] at hUi
    have hvUi := (mul_eq_zero.mp hUi).resolve_left hk
    apply hn
    change (pair v w).im = 0
    have hw : w = (Real.tanh L : ℂ) • U := by
      change chartValue A c = _
      rw [← hCp, chartValue, affineCoord_lineLift A hu ho]
    rw [hw, pair_smul_right, conj_ofReal, im_ofReal_mul, hvUi, mul_zero]

private theorem frontier_endpoints_of_chordFraction [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    {p q : Point E} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    {s : I} (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (hs : chordFraction p q s ∈ frontier Q) : p ∈ frontier Q ∧ q ∈ frontier Q := by
  obtain ⟨X, U, hu, ho, hX, hY⟩ := minimizing_chord_lift p q hpq
  let L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hY' : point (lineLift X U hu ho L) = q := hY
  have hf := chordFraction_of_line X hu ho hL.le s
  rw [hX, hY'] at hf
  have h := frontier_endpoints_of_actual_chord hQ hclosed X hu ho
    (mul_pos hs₀ hL) (mul_lt_of_lt_one_left hL hs₁) (hX ▸ hp) (hY'.symm ▸ hq) (hf ▸ hs)
  rwa [hX, hY'] at h

/-- Affine representatives of two open edges at their common vertex,
on an oriented globally minimizing chord. -/
def DistinctAffineEdgeJoin (Q : Set (Point E)) (p q : Point E) : Prop :=
  ∃ (A X : NegativeUnit E) (U v w : Lift E)
    (hu : pair U U = 1) (ho : pair U X.1 = 0)
    (L a b m : ℝ) (phase : ℂ),
    0 < L ∧ point X = p ∧ point (lineLift X U hu ho L) = q ∧
    pair v A.1 = 0 ∧ pair w A.1 = 0 ∧ (pair v w).im ≠ 0 ∧
    Submodule.span ℂ ({(A : Lift E), v, w} : Set (Lift E)) = ⊤ ∧
    point A ∈ Q ∧ RepresentsIn Q (A.1 + v) ∧ RepresentsIn Q (A.1 + w) ∧
    a ∈ Ioo 0 1 ∧ b ∈ Ioo 0 1 ∧ m ≠ 0 ∧
    X.1 = (m : ℂ) • (A.1 + (a : ℂ) • v) ∧
    (lineLift X U hu ho L).1 = phase • (A.1 + (b : ℂ) • w)

set_option maxHeartbeats 1200000 in
theorem DistinctAffineEdgeJoin.of_open_edges {Q : Set (Point E)} (A : NegativeUnit E)
    {b c p q : Point E} (hb : point A ≠ b) (hc : point A ≠ c) (hpq : p ≠ q)
    (hA : point A ∈ Q) (hbQ : b ∈ Q) (hcQ : c ∈ Q)
    (hn : (pair (chartValue A b) (chartValue A c)).im ≠ 0)
    (hspan : Submodule.span ℂ ({(A : Lift E), chartValue A b, chartValue A c} : Set (Lift E)) = ⊤)
    {s t : I} (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hp : chordFraction (point A) b s = p) (hq : chordFraction (point A) c t = q) :
    DistinctAffineEdgeJoin Q p q := by
  let X := chartUnitLift A p
  have hXp : point X = p := point_chartUnitLift A p
  obtain ⟨U, hu, ho, hY⟩ := minimizing_chord_lift_from X q (by rwa [hXp])
  let L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hYq : point (lineLift X U hu ho L) = q := by
    simpa only [hXp] using hY
  let Y := lineLift X U hu ho L
  obtain ⟨a, ha, ha'⟩ := chordFraction_affine_weight A hb s hs₀ hs₁
  obtain ⟨d, hd, hd'⟩ := chordFraction_affine_weight A hc t ht₀ ht₁
  obtain ⟨m, hm, hm'⟩ := chartUnitLift_positive_rep A p
  let phase := chartScale A.1 Y.1
  rw [hp] at ha'
  rw [hq] at hd'
  have hYrep := negativeUnit_affine_rep A Y
  rw [hYq, hd'] at hYrep
  have hXrep' : X.1 = (m : ℂ) • (A.1 + (a : ℂ) • chartValue A b) := by
    rw [← ha']
    exact hm'
  exact ⟨A, X, U, chartValue A b, chartValue A c, hu, ho, L, a, d, m, phase,
    hL, hXp, hYq, chartValue_horizontal A b, chartValue_horizontal A c, hn, hspan,
    hA, representsIn_affine A hbQ, representsIn_affine A hcQ, ha, hd, hm.ne', hXrep', hYrep⟩

theorem DistinctAffineEdgeJoin.no_frontier [FiniteDimensional ℝ E]
    {Q : Set (Point E)} (hQ : ChordConvex Q) (hclosed : IsClosed Q)
    {p q : Point E} (hp : p ∈ Q) (hq : q ∈ Q) (h : DistinctAffineEdgeJoin Q p q)
    (s : I) (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1) :
    chordFraction p q s ∉ frontier Q := by
  obtain ⟨A, X, U, v, w, hu, ho, L, a, b, m, phase, hL, hX, hY, hvA, hwA, hd, hspan,
    hA, hv, hw, ha, hb, hm, hXrep, hYrep⟩ := h
  have hf := chordFraction_of_line X hu ho hL.le s
  rw [hX, hY] at hf
  rw [hf]
  exact distinct_affine_edges_no_frontier hQ hclosed A X hu ho hvA hwA hd hspan hA hv hw
    (mul_pos hs₀ hL) (mul_lt_of_lt_one_left hL hs₁) ha hb hm (hX ▸ hp) (hY.symm ▸ hq) hXrep hYrep

/-- An oriented open fan chord at the first endpoint, together with the
edge or open-fan certificate at the second endpoint. -/
def AlignedOpenFanJoin (G : Set (Point E)) (p q : Point E) : Prop :=
  ∃ (A B : NegativeUnit E) (U R : Lift E)
    (hu : pair U U = 1) (ho : pair U A.1 = 0) (hR : pair R R = 1) (hRB : pair R B.1 = 0)
    (t L s K : ℝ) (V : Lift E) (hv : pair V V = 1)
    (hV : pair V (lineLift B R hR hRB s).1 = 0) (M : ℝ),
    let X := lineLift B R hR hRB s
    let C := lineLift A U hu ho L
    let Y := lineLift X V hv hV M
    G = {point A, point B, point C} ∧ point X = p ∧ point Y = q ∧ 0 < M ∧
    0 < t ∧ t < L ∧ 0 < s ∧ s < K ∧ lineLift B R hR hRB K = lineLift A U hu ho t ∧
    LinearIndependent ℂ (![B.1, A.1, C.1] : Fin 3 → Lift E) ∧
    (pair B.1 (line U A.1 t)).im ≠ 0 ∧
    BoundaryFanEndpoint (closure (ordinaryGeodesicHull G)) A.1 B.1 C.1 Y

private theorem AlignedOpenFanJoin.mem_fans [FiniteDimensional ℂ E] (hDim : Module.finrank ℂ E = 2)
    {G : Set (Point E)} {p q : Point E} (h : AlignedOpenFanJoin G p q)
    (s : I) (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (hq : q ∈ closure (ordinaryGeodesicHull G))
    (hfront : chordFraction p q s ∈ frontier (closure (ordinaryGeodesicHull G))) :
    chordFraction p q s ∈ fans chordFraction G := by
  obtain ⟨A, B, U, R, hu, ho, hR, hRB, t, L, a, K, V, hv, hV, M,
    hG, hX, hY, hM, ht, htL, ha, haK, hFoot, hind, hBT, hend⟩ := h
  let X := lineLift B R hR hRB a
  let Z := lineLift A U hu ho t
  let C := lineLift A U hu ho L
  let Y := lineLift X V hv hV M
  have hf := chordFraction_of_line X hv hV hM.le s
  rw [hX, show point (lineLift X V hv hV M) = q from hY] at hf
  rw [hG, ← hY] at hq
  rw [hG] at hend
  rw [hf, hG] at hfront
  have huM : (s : ℝ) * M ∈ Icc 0 M :=
    ⟨mul_nonneg s.property.1 hM.le, mul_le_of_le_one_left hM.le s.property.2⟩
  obtain ⟨r, hr, hrEq⟩ := ordinaryHull_aligned_boundary_chord_in_fan hDim A B hu ho hR hRB
    ht htL ha haK hFoot hind hBT V hv hV ((s : ℝ)*M) M
    (mul_pos hs₀ hM) (mul_lt_of_lt_one_left hM hs₁) hq hfront hend _ huM
  have hL := ht.trans htL
  have hK := ha.trans haK
  let α : I := ⟨t/L, div_nonneg ht.le hL.le, (div_le_one hL).mpr htL.le⟩
  let β : I := ⟨r/K, div_nonneg hr.1 hK.le, (div_le_one hK).mpr hr.2⟩
  have hZ : chordFraction (point A) (point C) α = point Z := by
    change chordFraction (point A) (point (lineLift A U hu ho L)) α = _
    rw [chordFraction_of_line A hu ho hL.le, show (α : ℝ) * L = t from div_mul_cancel₀ _ hL.ne']
  have hZedge : point Z ∈ edges chordFraction G := by
    have hAG : point A ∈ G := by rw [hG]; simp
    have hCG : point C ∈ G := by rw [hG]; simp [C]
    exact Or.inr ⟨point A, hAG, point C, hCG, α, hZ⟩
  have hradial : chordFraction (point B) (point Z) β = point (lineLift B R hR hRB r) := by
    have he : lineLift B R hR hRB K = Z := hFoot
    rw [← he, chordFraction_of_line B hR hRB hK.le,
      show (β : ℝ)*K = r from div_mul_cancel₀ _ hK.ne']
  exact ⟨point B, by rw [hG]; simp, point Z, hZedge, β, hradial.trans (hrEq.trans hf.symm)⟩

private theorem edge_fraction_of_mem {G : Set (Point E)} {p : Point E}
    (hp : p ∈ edges chordFraction G) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ s : I, chordFraction a b s = p := by
  rcases hp with hp | h
  · exact ⟨p, hp, p, hp, 0, chordFraction_zero p p⟩
  · exact h

private theorem edges_share_vertex {x y z a b c d : Point E}
    (ha : a ∈ ({x,y,z} : Set (Point E))) (hb : b ∈ ({x,y,z} : Set (Point E)))
    (hc : c ∈ ({x,y,z} : Set (Point E))) (hd : d ∈ ({x,y,z} : Set (Point E)))
    (hab : a ≠ b) (hcd : c ≠ d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

private theorem open_fraction_of_nongenerator {G : Set (Point E)} {a b p : Point E}
    (ha : a ∈ G) (hb : b ∈ G) (hp : p ∉ G) {s : I} (h : chordFraction a b s = p) :
    a ≠ b ∧ 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [chordFraction_self] at h
    exact hp (h ▸ ha)
  · rcases s.property.1.eq_or_lt with he | hlt
    · have hs : s = 0 := Subtype.ext he.symm
      rw [hs, chordFraction_zero] at h
      exact (hp (h ▸ ha)).elim
    · exact hlt
  · rcases s.property.2.eq_or_lt with he | hlt
    · have hs : s = 1 := Subtype.ext he
      rw [hs, chordFraction_one] at h
      exact (hp (h ▸ hb)).elim
    · exact hlt

/-- Edge coverage for three generators with nonreal affine Gram data
at every choice of the common vertex. -/
theorem edge_coverage_of_affine_triangle {Q : Set (Point E)} {x y z : Point E}
    (hsub : ({x,y,z} : Set (Point E)) ⊆ Q)
    (hdata : ∀ a ∈ ({x,y,z} : Set (Point E)), ∀ b ∈ ({x,y,z} : Set (Point E)),
      ∀ c ∈ ({x,y,z} : Set (Point E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (pair (chartValue A b) (chartValue A c)).im ≠ 0 ∧
        Submodule.span ℂ ({(A : Lift E), chartValue A b, chartValue A c} : Set (Lift E)) = ⊤) :
    let G := ({x,y,z} : Set (Point E))
    ∀ p ∈ edges chordFraction G, ∀ q ∈ edges chordFraction G, p ≠ q →
      (p ∈ G ∨ q ∈ G) ∨
      (∃ a ∈ G, ∃ b ∈ G, (∃ r : I, chordFraction a b r = p) ∧
        (∃ r : I, chordFraction a b r = q)) ∨ DistinctAffineEdgeJoin Q p q := by
  let G := ({x,y,z} : Set (Point E))
  dsimp only
  intro p hp q hq hpq
  by_cases hv : p ∈ G ∨ q ∈ G
  · exact Or.inl hv
  push_neg at hv
  obtain ⟨a, ha, b, hb, r, hr⟩ := edge_fraction_of_mem hp
  obtain ⟨c, hc, d, hd, s, hs⟩ := edge_fraction_of_mem hq
  have hab := (open_fraction_of_nongenerator ha hb hv.1 hr).1
  have hcd := (open_fraction_of_nongenerator hc hd hv.2 hs).1
  have join {u v w : Point E} (hu : u ∈ G) (hv' : v ∈ G) (hw : w ∈ G)
      {f g : I} (hf : chordFraction u v f = p) (hg : chordFraction u w g = q) :
      (∃ a ∈ G, ∃ b ∈ G, (∃ r : I, chordFraction a b r = p) ∧
        (∃ r : I, chordFraction a b r = q)) ∨ DistinctAffineEdgeJoin Q p q := by
    by_cases e : v = w
    · subst w
      exact Or.inl ⟨u, hu, v, hv', ⟨f, hf⟩, ⟨g, hg⟩⟩
    · let A := unitRep u
      obtain ⟨huv, hf₀, hf₁⟩ := open_fraction_of_nongenerator hu hv' hv.1 hf
      obtain ⟨huw, hg₀, hg₁⟩ := open_fraction_of_nongenerator hu hw hv.2 hg
      obtain ⟨hIm, hspan⟩ := hdata u hu v hv' w hw huv huw e
      have hA : point A = u := point_unitRep u
      exact Or.inr (DistinctAffineEdgeJoin.of_open_edges A (hA ▸ huv) (hA ▸ huw) hpq
        (hA ▸ hsub hu) (hsub hv') (hsub hw) hIm hspan hf₀ hf₁ hg₀ hg₁
        (hA ▸ hf) (hA ▸ hg))
  have hr' : chordFraction b a (unitInterval.symm r) = p :=
    (chordFraction_swap a b r).symm.trans hr
  have hs' : chordFraction d c (unitInterval.symm s) = q :=
    (chordFraction_swap c d s).symm.trans hs
  apply Or.inr
  rcases edges_share_vertex ha hb hc hd hab hcd with rfl | rfl | rfl | rfl
  · exact join ha hb hd hr hs
  · exact join ha hb hc hr hs'
  · exact join hb ha hd hr' hs
  · exact join hb ha hc hr' hs'

private theorem vertex_edge_join_mem_fans {G : Set (Point E)} {p q : Point E}
    (hp : p ∈ edges chordFraction G) (hq : q ∈ edges chordFraction G)
    (hv : p ∈ G ∨ q ∈ G) (s : I) : chordFraction p q s ∈ fans chordFraction G := by
  rcases hv with hp' | hq'
  · exact ⟨p, hp', q, hq, s, rfl⟩
  · exact ⟨q, hq', p, hp, unitInterval.symm s, (chordFraction_swap p q s).symm⟩

private theorem common_edge_join_mem_edge {a b p q : Point E}
    (hp : ∃ r : I, chordFraction a b r = p)
    (hq : ∃ r : I, chordFraction a b r = q) (s : I) :
    ∃ r : I, chordFraction a b r = chordFraction p q s := by
  by_cases h : a = b
  · subst b
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨r', rfl⟩ := hq
    simp only [chordFraction_self]
    exact ⟨0, trivial⟩
  obtain ⟨X, U, hu, ho, hX, hY⟩ := minimizing_chord_lift a b h
  let L := dist a b
  have hL : 0 < L := dist_pos.mpr h
  have hY' : point (lineLift X U hu ho L) = b := hY
  have hseg (w : Point E) (hw : ∃ r : I, chordFraction a b r = w) :
      w ∈ (fun r => point (lineLift X U hu ho r)) '' Icc 0 L := by
    obtain ⟨r, rfl⟩ := hw
    refine ⟨(r : ℝ)*L, ⟨mul_nonneg r.property.1 hL.le, mul_le_of_le_one_left hL.le r.property.2⟩, ?_⟩
    have hf := chordFraction_of_line X hu ho hL.le r
    rw [hX, hY'] at hf
    exact hf.symm
  have hsum : chDist p (chordFraction p q s) + chDist (chordFraction p q s) q = chDist p q := by
    change dist p (chordFraction p q s) + dist (chordFraction p q s) q = dist p q
    rw [(chordFraction_dist p q s).1, (chordFraction_dist p q s).2]; ring
  obtain ⟨r, hr, he⟩ := subchord_stays_in_fan X hu ho hL (hseg p hp) (hseg q hq) hsum
  let f : I := ⟨r/L, div_nonneg hr.1 hL.le, (div_le_one hL).mpr hr.2⟩
  have hf := chordFraction_of_line X hu ho hL.le f
  rw [hX, hY', show (f : ℝ)*L = r from div_mul_cancel₀ _ hL.ne'] at hf
  exact ⟨f, hf.trans he⟩

/-- Finite-stage equality for the actual hull. The two coverage
hypotheses concern only the oriented lift representations of generator
edges and off-edge fan points. -/
theorem ordinaryHull_attained_boundary_of_lift_coverage [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) {G : Set (Point E)} (hG : G.Nonempty) :
    let H := ordinaryGeodesicHull G
    let Q := closure H
    let D := fans chordFraction G
    (∀ p ∈ edges chordFraction G, ∀ q ∈ edges chordFraction G, p ≠ q →
      (p ∈ G ∨ q ∈ G) ∨
      (∃ a ∈ G, ∃ b ∈ G, (∃ r : I, chordFraction a b r = p) ∧
        (∃ r : I, chordFraction a b r = q)) ∨ DistinctAffineEdgeJoin Q p q) →
    (∀ p ∈ D, ∀ q ∈ D, p ∈ frontier Q → q ∈ frontier Q →
      p ∉ edges chordFraction G → p ≠ q → AlignedOpenFanJoin G p q) →
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordFraction G 2 ∩ frontier Q = D ∩ frontier Q := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let H := ordinaryGeodesicHull G
  let Q := closure H
  let D := fans chordFraction G
  dsimp only
  intro hEdge hFan
  have hQ : ChordConvex Q := by
    change ChordConvex (closure (ordinaryGeodesicHull G))
    rw [closure_ordinaryGeodesicHull]
    exact closedHull_chordConvex G
  have hclosed : IsClosed Q := isClosed_closure
  have hEdgeQ (p : Point E) (h : p ∈ edges chordFraction G) : p ∈ Q := by
    apply subset_closure
    change p ∈ ordinaryGeodesicHull G
    rw [← chordFraction_hull_eq_ordinary]
    exact mem_iUnion.mpr ⟨1, h⟩
  have hStage : hull chordFraction G ∩ frontier Q = D ∩ frontier Q := by
    apply ComplexHullBoundary.attained_boundary_eq_fans chordFraction G hG
      chordFraction_zero chordFraction_one chordFraction_self
    · intro p hp q hq s hs₀ hs₁ hne hfront
      rw [chordFraction_hull_eq_ordinary] at hp hq
      exact frontier_endpoints_of_chordFraction hQ hclosed (subset_closure hp) (subset_closure hq)
        hne hs₀ hs₁ hfront
    · intro p hp q hq s hs₀ hs₁ hne hfront
      rcases hEdge p hp q hq hne with hv | ⟨a, ha, b, hb, e₀, e₁⟩ | hd
      · exact vertex_edge_join_mem_fans hp hq hv s
      · obtain ⟨r, he⟩ := common_edge_join_mem_edge e₀ e₁ s
        exact ⟨a, ha, b, Or.inl hb, r, he⟩
      · exact (hd.no_frontier hQ hclosed (hEdgeQ p hp) (hEdgeQ q hq) s hs₀ hs₁ hfront).elim
    · intro p hp q hq hpF hqF hoff s hs₀ hs₁ hne hfront
      have hpQ : p ∈ Q := by have h := hpF.1; rwa [hclosed.closure_eq] at h
      have hqQ : q ∈ Q := by have h := hqF.1; rwa [hclosed.closure_eq] at h
      rcases hoff with h | h
      · exact (hFan p hp q hq hpF hqF h hne).mem_fans hDim s hs₀ hs₁ hqQ hfront
      · rw [chordFraction_swap]
        have h₀ : 0 < (unitInterval.symm s : ℝ) := by change 0 < 1 - (s : ℝ); linarith
        have h₁ : (unitInterval.symm s : ℝ) < 1 := by change 1 - (s : ℝ) < 1; linarith
        exact (hFan q hq p hp hqF hpF h hne.symm).mem_fans hDim _ h₀ h₁
          hpQ ((chordFraction_swap p q s) ▸ hfront)
  have hOrd : H = hull chordFraction G := (chordFraction_hull_eq_ordinary G).symm
  have he : H ∩ frontier Q = D ∩ frontier Q :=
    (congrArg (fun S : Set (Point E) => S ∩ frontier Q) hOrd).trans hStage
  exact ⟨he, ComplexHullBoundary.stage_two_boundary_eq_fans chordFraction G
    (boundary := frontier Q) hStage⟩

private theorem triangle_of_distinct_members {x y z a b c : Point E}
    (ha : a ∈ ({x,y,z} : Set (Point E))) (hb : b ∈ ({x,y,z} : Set (Point E)))
    (hc : c ∈ ({x,y,z} : Set (Point E)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({x,y,z} : Set (Point E)) = {a,b,c} := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all <;> ext p <;> simp <;> tauto

set_option maxHeartbeats 1600000 in
/-- The remaining incidence input after normalizing the starting fan
and deriving edge coverage is the representation at the other end. -/
theorem ordinaryHull_attained_boundary_of_endpoint_lifts [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (x y z : Point E)
    (hdata : ∀ a ∈ ({x,y,z} : Set (Point E)), ∀ b ∈ ({x,y,z} : Set (Point E)),
      ∀ c ∈ ({x,y,z} : Set (Point E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (pair (chartValue A b) (chartValue A c)).im ≠ 0 ∧
        Submodule.span ℂ ({(A : Lift E), chartValue A b, chartValue A c} : Set (Lift E)) = ⊤) :
    let G := ({x,y,z} : Set (Point E))
    let H := ordinaryGeodesicHull G
    let Q := closure H
    let D := fans chordFraction G
    (∀ A B C : NegativeUnit E,
      G = {point A, point B, point C} → (pair C.1 A.1).im = 0 → (pair C.1 A.1).re < 0 →
      ∀ Y : NegativeUnit E, point Y ∈ D → point Y ∈ frontier Q →
        BoundaryFanEndpoint Q A.1 B.1 C.1 Y) →
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordFraction G 2 ∩ frontier Q = D ∩ frontier Q := by
  let G := ({x,y,z} : Set (Point E))
  let Q := closure (ordinaryGeodesicHull G)
  dsimp only
  intro hEndpoint
  have hsub : G ⊆ Q := fun _ hp => subset_closure (fun _ h _ => h hp)
  apply ordinaryHull_attained_boundary_of_lift_coverage hDim (show G.Nonempty from ⟨x, by simp [G]⟩)
    (edge_coverage_of_affine_triangle hsub hdata)
  intro p hp q hq _ hqF hpOff hpq
  obtain ⟨b, hb, foot, hfoot, g, hg⟩ := hp
  obtain ⟨a, ha, c, hc, f, hf⟩ := edge_fraction_of_mem hfoot
  have hbEdge : b ∈ edges chordFraction G := Or.inl hb
  obtain ⟨hbfoot, hg₀, hg₁⟩ := open_fraction_of_nongenerator hbEdge hfoot hpOff hg
  have hfootOff : foot ∉ G := by
    intro h
    exact hpOff (Or.inr ⟨b, hb, foot, h, g, hg⟩)
  obtain ⟨hac, hf₀, hf₁⟩ := open_fraction_of_nongenerator ha hc hfootOff hf
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨r, hr⟩ := common_edge_join_mem_edge ⟨0, chordFraction_zero a c⟩ ⟨f, hf⟩ g
    exact hpOff (Or.inr ⟨a, ha, c, hc, r, hr.trans hg⟩)
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨r, hr⟩ := common_edge_join_mem_edge ⟨1, chordFraction_one a b⟩ ⟨f, hf⟩ g
    exact hpOff (Or.inr ⟨a, ha, b, hb, r, hr.trans hg⟩)
  obtain ⟨hn, hspan⟩ := hdata a ha b hb c hc hab hac hbc
  obtain ⟨A, B, U, R, hu, ho, hR, hRB, t, L, s, K, hA, hB, hC, hZ, hX,
    ht, htL, hs, hsK, hFoot, hind, hBT⟩ :=
    open_fan_minimizing_lifts hDim hac hbfoot hn hspan hf₀ hf₁ hg₀ hg₁ hf hg
  let X := lineLift B R hR hRB s
  let C := lineLift A U hu ho L
  have hG : G = {point A, point B, point C} := by
    rw [hA, hB, show point C = c from hC]
    exact triangle_of_distinct_members ha hb hc hab hac hbc
  obtain ⟨V, hv, hV, hY⟩ := minimizing_chord_lift_from X q (by rwa [hX])
  let M := dist p q
  let Y := lineLift X V hv hV M
  have hYq : point Y = q := by
    change point (lineLift X V hv hV (chDist p q)) = q
    rwa [hX] at hY
  have hCA : pair C.1 A.1 = -(Real.cosh L : ℂ) := by
    simpa only [C, line_zero, sub_zero] using line_pair A hu ho L 0
  have hCi : (pair C.1 A.1).im = 0 := by rw [hCA, neg_im, ofReal_im, neg_zero]
  have hCr : (pair C.1 A.1).re < 0 := by
    rw [hCA, neg_re, ofReal_re]
    exact neg_neg_of_pos (Real.cosh_pos L)
  exact ⟨A, B, U, R, hu, ho, hR, hRB, t, L, s, K, V, hv, hV, M, hG, hX, hYq,
    dist_pos.mpr hpq, ht, htL, hs, hsK, hFoot, hind, hBT,
    hEndpoint A B C hG hCi hCr Y (hYq ▸ hq) (hYq ▸ hqF)⟩

private theorem fraction_edgeLift_aligned (X Y W : NegativeUnit E) {s : I}
    (hs : chordFraction (point X) (point Y) s = point W)
    (hi : (pair Y.1 X.1).im = 0) (hr : (pair Y.1 X.1).re < 0) :
    ComplexHullBoundary.EdgeLift X.1 Y.1 W.1 := by
  by_cases hne : point X = point Y
  · rw [← hne, chordFraction_self] at hs
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
      (congrArg Subtype.val hs.symm)
    refine ⟨1, 0, zero_le_one, le_rfl, by norm_num, k, ?_, by simpa using hk.symm⟩
    have hn := norm_factor_of_neg_units (x := W) (y := X) hk.symm
    exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  obtain ⟨U, hu, ho, he⟩ := minimizing_lift_at_aligned_endpoint X Y hne hi hr
  have hl : 0 < chDist (point X) (point Y) := dist_pos.mpr hne
  have hd := chordFraction_dist (point X) (point Y) s
  rw [hs] at hd
  have hsum : chDist (point X) (point W) + chDist (point W) (point Y) =
      chDist (point X) (point Y) := by
    change dist (point X) (point W) + dist (point W) (point Y) = dist (point X) (point Y)
    rw [hd.1, hd.2]; ring
  have he' := edgeLift_of_distance_sum X hu ho hl W (by rwa [he])
  change ComplexHullBoundary.EdgeLift X.1
    (lineLift X U hu ho (chDist (point X) (point Y))).1 W.1 at he'
  rwa [he] at he'

theorem fraction_edgeLift (X Y W : NegativeUnit E) {s : I}
    (hs : chordFraction (point X) (point Y) s = point W) :
    ComplexHullBoundary.EdgeLift X.1 ((-pair X.1 Y.1) • Y.1) W.1 := by
  obtain ⟨Z, hZ, hz⟩ := exists_aligned_unit X Y
  have hi : (pair Z.1 X.1).im = 0 := by rw [hz, neg_im, ofReal_im, neg_zero]
  have hr : (pair Z.1 X.1).re < 0 := by
    rw [hz, neg_re, ofReal_re]
    exact neg_neg_of_pos (Real.cosh_pos _)
  have he := fraction_edgeLift_aligned X Z W (by rwa [hZ]) hi hr
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (congrArg Subtype.val hZ)
  let w := pair Y.1 X.1
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (pair_modulus_ge_one X Y)))
  let d := -(pair Z.1 X.1).re
  let r := d / normSq w
  have hr' : 0 < r := div_pos (neg_pos.mpr hr) (normSq_pos.mpr hw)
  have hd : pair Z.1 X.1 = -(d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · simp [hi]
  have hk' : k = (r : ℂ) * -conj w := by
    apply mul_right_cancel₀ hw
    have h : k * w = -(d : ℂ) := (by rw [← pair_smul_left, hk, hd])
    rw [h, mul_assoc, neg_mul, mul_comm (conj w) w, mul_conj, mul_neg, ← ofReal_mul]
    rw [show r * normSq w = d from div_mul_cancel₀ _ (normSq_pos.mpr hw).ne']
  have hz' : Z.1 = (r : ℂ) • ((-pair X.1 Y.1) • Y.1) := by
    calc
      Z.1 = k • Y.1 := hk.symm
      _ = _ := by rw [hk', smul_smul, pair_conj Y.1 X.1]
  rw [hz'] at he
  exact ComplexHullBoundary.edgeLift_of_positive_right hr' he

private theorem edge_fraction_cases (A B C : NegativeUnit E) {p : Point E}
    (hp : p ∈ edges chordFraction {point A, point B, point C}) :
    (∃ s : I, chordFraction (point B) (point A) s = p) ∨
    (∃ s : I, chordFraction (point B) (point C) s = p) ∨
    (∃ s : I, chordFraction (point A) (point C) s = p) := by
  obtain ⟨a, ha, b, hb, s, hs⟩ := edge_fraction_of_mem hp
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  have he := (chordFraction_swap a b s).symm.trans hs
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inl ⟨1, (chordFraction_one _ _).trans ((chordFraction_self _ _).symm.trans hs)⟩
  · exact Or.inl ⟨_, he⟩
  · exact Or.inr (Or.inr ⟨_, hs⟩)
  · exact Or.inl ⟨_, hs⟩
  · exact Or.inl ⟨0, (chordFraction_zero _ _).trans ((chordFraction_self _ _).symm.trans hs)⟩
  · exact Or.inr (Or.inl ⟨_, hs⟩)
  · exact Or.inr (Or.inr ⟨_, he⟩)
  · exact Or.inr (Or.inl ⟨_, he⟩)
  · exact Or.inr (Or.inl ⟨1, (chordFraction_one _ _).trans ((chordFraction_self _ _).symm.trans hs)⟩)

private theorem unit_lifts_same_ray (X Y : NegativeUnit E) (h : point X = point Y) :
    ∃ k : ℂ, k ≠ 0 ∧ X.1 = k • Y.1 := by
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val h)
  have hn := norm_factor_of_neg_units (x := X) (y := Y) hk.symm
  exact ⟨k, norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero), hk.symm⟩

private theorem edgeLift_scale {X Z W : Lift E} {k : ℂ} (hk : k ≠ 0)
    (h : ComplexHullBoundary.EdgeLift X Z W) : ComplexHullBoundary.EdgeLift X Z (k • W) := by
  obtain ⟨a, b, ha, hb, hab, j, hj, e⟩ := h
  exact ⟨a, b, ha, hb, hab, k * j, mul_ne_zero hk hj, by rw [e, smul_smul]⟩

set_option maxHeartbeats 2400000 in
private theorem boundary_endpoint_lifts [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) {G : Set (Point E)}
    (hdata : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (pair (chartValue A b) (chartValue A c)).im ≠ 0 ∧
        Submodule.span ℂ ({A.1, chartValue A b, chartValue A c} : Set (Lift E)) = ⊤)
    (A B C Y : NegativeUnit E) (hG : G = {point A, point B, point C})
    (hi : (pair C.1 A.1).im = 0) (hr : (pair C.1 A.1).re < 0)
    (hY : point Y ∈ fans chordFraction G)
    (hYF : point Y ∈ frontier (closure (ordinaryGeodesicHull G))) :
    BoundaryFanEndpoint (closure (ordinaryGeodesicHull G)) A.1 B.1 C.1 Y := by
  let Q := closure (ordinaryGeodesicHull G)
  have hQ : ChordConvex Q := by
    change ChordConvex (closure (ordinaryGeodesicHull G))
    rw [closure_ordinaryGeodesicHull]
    exact closedHull_chordConvex G
  by_cases hEdge : point Y ∈ edges chordFraction G
  · rw [hG] at hEdge
    rcases edge_fraction_cases A B C hEdge with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl (Or.inl (fraction_edgeLift B A Y hs))
    · exact Or.inl (Or.inr (Or.inl (fraction_edgeLift B C Y hs)))
    · exact Or.inl (Or.inr (Or.inr (fraction_edgeLift_aligned A C Y hs hi hr)))
  obtain ⟨b, hb, foot, hfoot, g, hg⟩ := hY
  obtain ⟨a, ha, c, hc, f, hf⟩ := edge_fraction_of_mem hfoot
  obtain ⟨hbfoot, hg₀, hg₁⟩ := open_fraction_of_nongenerator (Or.inl hb) hfoot hEdge hg
  have hfootOff : foot ∉ G := fun h => hEdge (Or.inr ⟨b, hb, foot, h, g, hg⟩)
  obtain ⟨hac, hf₀, hf₁⟩ := open_fraction_of_nongenerator ha hc hfootOff hf
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨r, e⟩ := common_edge_join_mem_edge ⟨0, chordFraction_zero a c⟩ ⟨f, hf⟩ g
    exact hEdge (Or.inr ⟨a, ha, c, hc, r, e.trans hg⟩)
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨r, e⟩ := common_edge_join_mem_edge ⟨1, chordFraction_one a b⟩ ⟨f, hf⟩ g
    exact hEdge (Or.inr ⟨a, ha, b, hb, r, e.trans hg⟩)
  obtain ⟨hn, hspan⟩ := hdata a ha b hb c hc hab hac hbc
  obtain ⟨A', B', U, R, hu, ho, hR, hRB, t, L, s, K, hA', hB', hC', hZ', hX,
    ht, htL, hs, hsK, hFoot, hind, hBT⟩ :=
    open_fan_minimizing_lifts hDim hac hbfoot hn hspan hf₀ hf₁ hg₀ hg₁ hf hg
  let X := lineLift B' R hR hRB s
  let Z' := lineLift A' U hu ho t
  have hG' : G = {point A', point B', point (lineLift A' U hu ho L)} := by
    rw [hA', hB', hC', hG]
    exact triangle_of_distinct_members (hG ▸ ha) (hG ▸ hb) (hG ▸ hc) hab hac hbc
  have hK : 0 < K := hs.trans hsK
  have hFoot' : lineLift B' R hR hRB K = Z' := hFoot
  have hBZ : pair B'.1 Z'.1 = -(Real.cosh K : ℂ) := by
    rw [← hFoot']
    simpa only [line_zero, zero_sub, Real.cosh_neg] using line_pair B' hR hRB 0 K
  have mix : X.1 = ((Real.sinh (K-s) / Real.sinh K : ℝ) : ℂ) • B'.1 +
      ((Real.sinh s / Real.sinh K : ℝ) : ℂ) • Z'.1 := by
    rw [← hFoot']
    exact line_eq_positive_mix B'.1 R hK s
  let a₀ := Real.sinh (K-s) / Real.sinh K
  let b₀ := Real.sinh s / Real.sinh K
  have ha₀ : 0 < a₀ := div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hsK)) (Real.sinh_pos_iff.mpr hK)
  have hb₀ : 0 < b₀ := div_pos (Real.sinh_pos_iff.mpr hs) (Real.sinh_pos_iff.mpr hK)
  obtain ⟨N, hNX, hBN, hZN, _, hNi, hKX, _⟩ := ordinaryHull_aligned_fan_halfspace
    hDim A' B' X U hu ho ht htL hind (Real.cosh_pos K) ha₀ hb₀ zero_lt_one
    hBZ hBT (by simpa only [ofReal_one, one_smul] using mix.symm)
    (by rw [← hG', hX]; exact hYF)
  rw [← hG'] at hKX
  have hN : N ≠ 0 := by
    intro e
    exact hNi (by rw [e, pair_zero_right, zero_im])
  have hYQ : point Y ∈ Q := by
    have e : IsClosed Q := isClosed_closure
    rw [← e.closure_eq]
    exact hYF.1
  obtain ⟨k, hk, hYX⟩ := unit_lifts_same_ray Y X hX.symm
  have hker (M : Lift E) (hMY : pair M Y.1 = 0) (hM : M ≠ 0)
      (hP : CenteredPolar Q Y M) : pair B'.1 M = 0 ∧ pair Z'.1 M = 0 :=
    phase_shifted_halfspace_kernel hQ X Y (hX ▸ hYQ) hYQ hk hYX hNX hN hBN hZN hKX hMY hM hP
  have cert (F : NegativeUnit E) (hFb : point F = b) (hF : F.1 = A.1 ∨ F.1 = B.1 ∨ F.1 = C.1)
      (hOpp : F.1 = B.1 → ∃ r : I, chordFraction (point A) (point C) r = foot) :
      BoundaryFanEndpoint Q A.1 B.1 C.1 Y := by
    obtain ⟨j, hj, hBF⟩ := unit_lifts_same_ray B' F (hB'.trans hFb.symm)
    let Z := j⁻¹ • Z'.1
    have hZ : j • Z = Z'.1 := by dsimp only [Z]; rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
    have hfn : ‖j‖ = 1 := norm_factor_of_neg_units hBF
    have hjprod : j * conj j = 1 := by rw [mul_conj, normSq_eq_norm_sq, hfn]; norm_num
    have hZF : pair Z F.1 = -(Real.cosh K : ℂ) := by
      have he : pair Z'.1 B'.1 = -(Real.cosh K : ℂ) := by
        rw [pair_conj B'.1 Z'.1, hBZ, map_neg, conj_ofReal]
      rw [← hZ, hBF, pair_smul_left, pair_smul_right, ← mul_assoc, hjprod, one_mul] at he
      exact he
    refine Or.inr ⟨F.1, Z, hF, ?_, by rw [hZF, neg_im, ofReal_im, neg_zero],
      by rw [hZF, neg_re, ofReal_re]; exact neg_neg_of_pos (Real.cosh_pos K),
      ?_, ?_⟩
    · intro e
      obtain ⟨r, er⟩ := hOpp e
      exact edgeLift_scale (inv_ne_zero hj) (fraction_edgeLift_aligned A C Z' (er.trans hZ'.symm) hi hr)
    · refine ⟨a₀, b₀, ha₀.le, hb₀.le, add_pos ha₀ hb₀, k * j, mul_ne_zero hk hj, ?_⟩
      rw [hYX, mix, hBF, ← hZ]
      simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> dsimp only [a₀, b₀] <;> ring
    · intro M hMY hM hP
      obtain ⟨h₁, h₂⟩ := hker M hMY hM hP
      rw [hBF, pair_smul_left] at h₁
      exact ⟨(mul_eq_zero.mp h₁).resolve_left hj, by simp only [Z, pair_smul_left, h₂, mul_zero]⟩
  have opp (h : point B = b) : ∃ r : I, chordFraction (point A) (point C) r = foot := by
    rw [hG] at ha hc
    simp only [mem_insert_iff, mem_singleton_iff] at ha hc
    rcases ha with h₁ | h₁ | h₁ <;> rcases hc with h₂ | h₂ | h₂
    all_goals first
      | exact (hab (h₁.trans h)).elim
      | exact (hbc (h₂.trans h).symm).elim
      | exact (hac (h₁.trans h₂.symm)).elim
      | exact ⟨f, by rwa [← h₁, ← h₂]⟩
      | exact ⟨unitInterval.symm f, by rw [← h₁, ← h₂]; exact (chordFraction_swap _ _ _).symm.trans hf⟩
  rw [hG] at hb
  simp only [mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with h | h | h
  · exact cert A h.symm (Or.inl rfl) (fun e => opp ((congrArg point (Subtype.ext e : A = B)).symm.trans h.symm))
  · exact cert B h.symm (Or.inr (Or.inl rfl)) (fun _ => opp h.symm)
  · exact cert C h.symm (Or.inr (Or.inr rfl))
      (fun e => opp ((congrArg point (Subtype.ext e : C = B)).symm.trans h.symm))

/-- For a complex-spanning triple with nonreal affine Gram pairing,
every attained boundary point is in a generator fan and occurs by stage two. -/
theorem ordinaryHull_attained_boundary_eq_fans [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (x y z : Point E)
    (hdata : ∀ a ∈ ({x,y,z} : Set (Point E)), ∀ b ∈ ({x,y,z} : Set (Point E)),
      ∀ c ∈ ({x,y,z} : Set (Point E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (pair (chartValue A b) (chartValue A c)).im ≠ 0 ∧
        Submodule.span ℂ ({A.1, chartValue A b, chartValue A c} : Set (Lift E)) = ⊤) :
    let G := ({x,y,z} : Set (Point E))
    let H := ordinaryGeodesicHull G
    let Q := closure H
    let D := fans chordFraction G
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordFraction G 2 ∩ frontier Q = D ∩ frontier Q := by
  exact ordinaryHull_attained_boundary_of_endpoint_lifts hDim x y z hdata
    (fun A B C hG hi hr Y hY hYF => boundary_endpoint_lifts hDim hdata A B C Y hG hi hr hY hYF)

#print axioms ordinaryHull_attained_boundary_eq_fans
#print axioms ordinaryHull_attained_boundary_of_lift_coverage
#print axioms ordinaryHull_attained_boundary_of_endpoint_lifts

end KKM.ComplexHyperbolic
