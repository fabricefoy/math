import HyperbolicProductAxis
import HyperbolicProductTopology
import MatrixPowerMeanDescent

/-! The supporting edge and the positive convex axial lower profile of a chart hull. -/

open Set Matrix
open scoped Matrix unitInterval
open KKM.HullStageDescent KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanKlein KKM.MatrixPowerMean2
open KKM.MatrixPowerMeanLowerGraph KKM.MatrixPowerMeanWeights

namespace KKM.HyperbolicProduct

noncomputable section

/-- The supporting Klein half-plane and the trace barrier are preserved by finite joins.
At equality on the supporting edge the height is one. -/
def edgeTrap (c M : ℝ) : Set Point :=
  {P | P.1.PosDef ∧ P.1.det = 1 ∧ P.2 ∈ Icc 0 1 ∧ (klein P.1).1 ≤ c ∧
    ((klein P.1).1 = c → P.2 = 1) ∧ traceHalf P.1 ≤ 1+M*P.2}

theorem edgeTrap_closedUnder (c M : ℝ) : SegmentClosed (chord 0) (edgeTrap c M) := by
  intro P hp Q hq t
  have hP : P.1.PosDef ∧ P.1.det=1 := ⟨hp.1,hp.2.1⟩
  have hQ : Q.1.PosDef ∧ Q.1.det=1 := ⟨hq.1,hq.2.1⟩
  rcases t.2.1.eq_or_lt with hzero | hpos
  · have h : t = 0 := Subtype.ext hzero.symm
    subst t
    change chord 0 P Q ⟨0,le_rfl,zero_le_one⟩ ∈ edgeTrap c M
    rwa [MatrixPowerMeanDescent.chord_left]
  rcases t.2.2.eq_or_lt with hone | hlt
  · have h : t = 1 := Subtype.ext hone
    subst t
    change chord 0 P Q ⟨1,zero_le_one,le_rfl⟩ ∈ edgeTrap c M
    rwa [MatrixPowerMeanDescent.chord_right]
  let P' : Sheet := ⟨P.1,hP⟩
  let Q' : Sheet := ⟨Q.1,hQ⟩
  have hsheet := baseChord_sheet P' Q' t
  let d := chordLength P.1 Q.1
  let k := fraction P.1 Q.1 t
  have htP := zero_lt_one.trans_le (traceHalf_ge_one hP.1 hP.2)
  have htQ := zero_lt_one.trans_le (traceHalf_ge_one hQ.1 hQ.2)
  have hk : k ∈ Ioo 0 1 := fraction_strict ⟨hpos,hlt⟩ htP htQ
  have hbase : (klein (baseChord P.1 Q.1 t)).1 =
      (1-k)*(klein P.1).1+k*(klein Q.1).1 := by
    rw [klein_baseChord t.2 htP htQ]
    rfl
  change (baseChord P.1 Q.1 t).PosDef ∧ (baseChord P.1 Q.1 t).det=1 ∧
    heightChord 0 d P.2 Q.2 t ∈ Icc 0 1 ∧ (klein (baseChord P.1 Q.1 t)).1 ≤ c ∧
    ((klein (baseChord P.1 Q.1 t)).1 = c → heightChord 0 d P.2 Q.2 t = 1) ∧
    traceHalf (baseChord P.1 Q.1 t) ≤ 1+M*heightChord 0 d P.2 Q.2 t
  rw [heightChord_zero, hbase]
  refine ⟨hsheet.1,hsheet.2, (convex_Icc 0 1) hp.2.2.1 hq.2.2.1
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring), ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hp.2.2.2.1 (sub_nonneg.mpr hk.2.le),
      mul_le_mul_of_nonneg_left hq.2.2.2.1 hk.1.le]
  · intro he
    have hpE : (klein P.1).1 = c := by
      apply le_antisymm hp.2.2.2.1
      by_contra h
      have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) (sub_pos.mpr hk.2)
      nlinarith only [hh, he, mul_le_mul_of_nonneg_left hq.2.2.2.1 hk.1.le]
    have hqE : (klein Q.1).1 = c := by
      apply le_antisymm hq.2.2.2.1
      by_contra h
      have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hk.1
      nlinarith only [hh, he, mul_le_mul_of_nonneg_left hp.2.2.2.1 (sub_nonneg.mpr hk.2.le)]
    rw [hp.2.2.2.2.1 hpE,hq.2.2.2.2.1 hqE]
    ring
  · rw [traceHalf_chord]
    have hd := chordLength_nonneg P.1 Q.1
    have hpw := weight_le_fraction (d := d) hd ⟨sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩
    have hqw := weight_le_fraction (d := d) hd t.2
    calc
      _ ≤ (1-(t:ℝ))*traceHalf P.1+(t:ℝ)*traceHalf Q.1 :=
        add_le_add (mul_le_mul_of_nonneg_right hpw htP.le) (mul_le_mul_of_nonneg_right hqw htQ.le)
      _ ≤ (1-(t:ℝ))*(1+M*P.2)+(t:ℝ)*(1+M*Q.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2.2.2 (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left hq.2.2.2.2.2 t.2.1)
      _ = _ := by ring

/-- The lowest point on each axial fiber of a compact chart hull is a convex profile
in signed hyperbolic arclength. -/
theorem axial_floor_convex {Q : Set Point} (hQ : IsCompact Q)
    (hch : SegmentClosed (chord 0) Q) {L : ℝ}
    (hA : ∀ x ∈ Icc 0 L, axialBase x ∈ Prod.fst '' Q) :
    ConvexOn ℝ (Icc 0 L) (fun x => lowest Q (axialBase x)) := by
  refine ⟨convex_Icc 0 L,?_⟩
  intro x hx y hy a b ha hb hab
  let t : I := ⟨b,hb,by linarith⟩
  have hc := (lowest_chord_convex hQ hch (Or.inl rfl) (hA x hx) (hA y hy) t).2
  rw [baseChord_axial] at hc
  simpa only [t, show 1-b=a by linarith, smul_eq_mul] using hc

/-- At a positive axial parameter the trace barrier forces strictly positive
height, including when the lower profile has a corner. -/
theorem axial_height_positive {Q : Set Point} {c M x y : ℝ}
    (hQ : Q ⊆ edgeTrap c M) (hM : 0 ≤ M) (hx : 0 < x) (hP : (axialBase x,y) ∈ Q) : 0 < y := by
  by_contra! hy
  have he := (hQ hP).2.2.2.2.2
  change traceHalf (axialBase x) ≤ 1+M*y at he
  rw [traceHalf_axialBase] at he
  have hb := mul_nonpos_of_nonneg_of_nonpos hM hy
  linarith [Real.one_lt_cosh.mpr hx.ne']

/-- A sheet point with zero transverse Klein coordinate lies on the fixed axis. -/
theorem exists_axialBase_of_zero_transverse {P : Mat₂} (hp : P.PosDef) (hd : P.det = 1)
    (hk : (klein P).2 = 0) : ∃ s : ℝ, P = axialBase s := by
  have ht := zero_lt_one.trans_le (traceHalf_ge_one hp hd)
  have hb : 0 < P 1 1 := baseEntry_pos hp
  have hn : P 0 1 = 0 := by
    simpa [klein, MatrixPowerMeanArea.spatial, smul_eq_mul, mul_eq_zero, ht.ne'] using hk
  refine ⟨Real.log ((P 1 1)⁻¹),?_⟩
  rw [axialBase_eq_halfPlane, Real.exp_log (inv_pos.mpr hb)]
  conv_lhs => rw [← MatrixPowerMeanCurvature.halfPlaneMatrix_coordinates hp hd]
  simp [MatrixPowerMeanCurvature.halfPlaneCoordinates, hn]

def normalizedChartHull (B C : Mat₂) : Set Point :=
  hull (chord 0) ({(1,0),(B,1),(C,1)} : Set Point)

/-- If the reflected normalized hull were closed, its axial floor would have an interior
contact with a positive left slope and no affine neighborhood. -/
theorem normalized_exists_axial_contact {B C : Mat₂} (hB : B.PosDef) (hC : C.PosDef)
    (hBd : B.det=1) (hCd : C.det=1) {L : ℝ} (hL : 0 < L)
    (hMid : baseChord B C (1/2) = axialBase L) (hIso : chordLength 1 C = chordLength 1 B)
    (hMirror : klein C = ((klein B).1,-(klein B).2)) (hAxis : (klein B).1 = Real.tanh L)
    (hLD : L < chordLength 1 B) (hclosed : IsClosed (normalizedChartHull B C)) :
    let Q := normalizedChartHull B C
    let f := fun x => lowest Q (axialBase x)
    (∀ x ∈ Icc 0 L, (axialBase x,f x) ∈ Q) ∧
    (∀ x ∈ Icc 0 L, ∀ y, (axialBase x,y) ∈ Q → f x ≤ y) ∧
    ∃ x ∈ Ioo 0 L, (¬ ∃ l u m c : ℝ, x ∈ Ioo l u ∧ EqOn f (fun z => m*z+c) (Ioo l u)) ∧
      ∃ m : ℝ, 0 < m ∧ HasDerivWithinAt f m (Iio x) x ∧
        ∀ z ∈ Icc 0 L, f x + m*(z-x) ≤ f z := by
  let S : Set Point := {(1,0),(B,1),(C,1)}
  let Q := normalizedChartHull B C
  let f := fun x => lowest Q (axialBase x)
  have hgen : S ⊆ Q := fun _ hx => mem_iUnion.mpr ⟨0,hx⟩
  have hseg : SegmentClosed (chord 0) Q := hull_segmentClosed _ _
  have hQa : (1,0) ∈ Q := hgen (by simp [S])
  have hQb : (B,1) ∈ Q := hgen (by simp [S])
  have hQc : (C,1) ∈ Q := hgen (by simp [S])
  let S' : Set Product := {(⟨1, by rw [← axialBase_zero]; exact (unitLine_posDef_det (1 : Mat₂) (by simp) 0).1,
      by simp⟩,0),(⟨B,hB,hBd⟩,1),(⟨C,hC,hCd⟩,1)}
  have hS' : S'.Finite := by
    unfold S'
    exact ((finite_singleton _).insert _).insert _
  have hI : embed '' S' = S := by
    unfold S' S
    rw [image_insert_eq,image_insert_eq,image_singleton]
    rfl
  have hTr := product_hull_image S'
  rw [hI] at hTr
  have hK : IsCompact Q := by
    have hpre := compact_product_hull_closure_of_finite hS'
    have hcmp := hpre.image continuous_embed
    refine hcmp.of_isClosed_subset hclosed ?_
    change hull (chord 0) S ⊆ _
    rw [← hTr]
    exact image_mono subset_closure
  let M := traceHalf B - 1
  have hM : 0 ≤ M := sub_nonneg.mpr (traceHalf_ge_one hB hBd)
  have hCaxis : (klein C).1 = Real.tanh L := by rw [hMirror,hAxis]
  have hTrace : traceHalf C = traceHalf B := by
    rw [← cosh_chordLength_from_identity hC hCd, ← cosh_chordLength_from_identity hB hBd, hIso]
  have htanh : 0 < Real.tanh L := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hL) (Real.cosh_pos _)
  have haT : (1,0) ∈ edgeTrap (Real.tanh L) M := by
    have h1 : (1 : Mat₂).PosDef := by
      rw [← axialBase_zero]
      exact (unitLine_posDef_det (1 : Mat₂) (by simp) 0).1
    have hz : (klein (1 : Mat₂)).1 = 0 := by
      simpa [Real.tanh_zero] using congrArg Prod.fst (klein_axialBase 0)
    change (1 : Mat₂).PosDef ∧ (1 : Mat₂).det = 1 ∧ (0 : ℝ) ∈ Icc 0 1 ∧
      (klein (1 : Mat₂)).1 ≤ Real.tanh L ∧
      ((klein (1 : Mat₂)).1 = Real.tanh L → (0 : ℝ) = 1) ∧ traceHalf (1 : Mat₂) ≤ 1+M*0
    exact ⟨h1, by simp,by simp,hz ▸ htanh.le,
      fun h => (htanh.ne (hz.symm.trans h)).elim,by norm_num [traceHalf, Matrix.one_apply]⟩
  have hbT : (B,1) ∈ edgeTrap (Real.tanh L) M := by
    refine ⟨hB,hBd,by simp,hAxis.le,fun _ => rfl,?_⟩
    change traceHalf B ≤ 1+M*1
    dsimp [M]
    linarith
  have hcT : (C,1) ∈ edgeTrap (Real.tanh L) M := by
    refine ⟨hC,hCd,by simp,hCaxis.le,fun _ => rfl,?_⟩
    change traceHalf C ≤ 1+M*1
    rw [hTrace]
    dsimp [M]
    linarith
  have hTrap : Q ⊆ edgeTrap (Real.tanh L) M := by
    apply hull_minimal _ _ ?_ (edgeTrap_closedUnder _ _)
    intro p hp
    have hp' : p = (1,0) ∨ p = (B,1) ∨ p = (C,1) := by simpa [S] using hp
    rcases hp' with rfl | rfl | rfl
    · exact haT
    · exact hbT
    · exact hcT
  let half : I := ⟨1/2,by norm_num,by norm_num⟩
  have hqR : (axialBase L,1) ∈ Q := by
    have h := hseg _ hQb _ hQc half
    change (baseChord B C (1/2), heightChord 0 (chordLength B C) 1 1 (1/2)) ∈ Q at h
    rw [hMid,heightChord_zero] at h
    norm_num at h
    exact h
  have hAx (x : ℝ) (hx : x ∈ Icc 0 L) : (axialBase x,x/L) ∈ Q := by
    let t : I := ⟨x/L, div_nonneg hx.1 hL.le, (div_le_one hL).mpr hx.2⟩
    have h := hseg _ hQa _ hqR t
    change (baseChord 1 (axialBase L) (x/L), heightChord 0 _ 0 1 (x/L)) ∈ Q at h
    rw [← axialBase_zero, baseChord_axial, heightChord_zero] at h
    have he : (1-x/L)*0+(x/L)*L = x := by field_simp
    rw [he] at h
    simpa only [sub_mul, mul_zero, zero_mul, zero_add, mul_one, add_zero, sub_zero] using h
  have hProj (x : ℝ) (hx : x ∈ Icc 0 L) : axialBase x ∈ Prod.fst '' Q :=
    ⟨(axialBase x,x/L),hAx x hx,rfl⟩
  have hgraph (x : ℝ) (hx : x ∈ Icc 0 L) : (axialBase x,f x) ∈ Q :=
    (lowest_isLeast hK (hProj x hx)).1
  have hmin (x : ℝ) (hx : x ∈ Icc 0 L) (y : ℝ) (hy : (axialBase x,y) ∈ Q) : f x ≤ y :=
    (lowest_isLeast hK (hProj x hx)).2 hy
  have hf0 : f 0 = 0 := by
    apply le_antisymm
    · apply hmin _ (left_mem_Icc.mpr hL.le)
      rwa [axialBase_zero]
    · exact (hTrap (hgraph _ (left_mem_Icc.mpr hL.le))).2.2.1.1
  have hf1 : f L = 1 :=
    (hTrap (hgraph _ (right_mem_Icc.mpr hL.le))).2.2.2.2.1 (congrArg Prod.fst (klein_axialBase L))
  have hstrict : ∃ x ∈ Ioo 0 L, f x < x/L := by
    obtain ⟨t,ht,hmY,hmX⟩ := exists_reflected_midpoint_shortcut hB hC hBd hCd hMirror hIso hL hLD hAxis
    let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
    let m := baseChord (baseChord 1 B t) (baseChord 1 C t) (1/2)
    have hm : (m,t) ∈ Q := by
      have hbt : (baseChord 1 B t,t) ∈ Q := by
        have hh := hseg _ hQa _ hQb t'
        change (baseChord 1 B t,heightChord 0 _ 0 1 t) ∈ Q at hh
        simpa [heightChord_zero] using hh
      have hct : (baseChord 1 C t,t) ∈ Q := by
        have hh := hseg _ hQa _ hQc t'
        change (baseChord 1 C t,heightChord 0 _ 0 1 t) ∈ Q at hh
        simpa [heightChord_zero] using hh
      have hh := hseg _ hbt _ hct half
      change (m,heightChord 0 _ t t (1/2)) ∈ Q at hh
      rw [heightChord_zero,show (1-(1/2:ℝ))*t+(1/2:ℝ)*t=t by ring] at hh
      exact hh
    have hp := hTrap hm
    obtain ⟨x,hx⟩ := exists_axialBase_of_zero_transverse hp.1 hp.2.1 hmY
    change m = axialBase x at hx
    have hm' : (axialBase x,t) ∈ Q := hx ▸ hm
    have hh : Real.tanh (t*L) < Real.tanh x := by
      change Real.tanh (t*L) < (klein m).1 at hmX
      rwa [hx,klein_axialBase] at hmX
    have hxt := strictMono_tanh.lt_iff_lt.mp hh
    have hxL : x ≤ L := by
      apply strictMono_tanh.le_iff_le.mp
      have he := (hTrap hm').2.2.2.1
      simpa [klein_axialBase] using he
    have hxLt : x < L := lt_of_le_of_ne hxL fun he => by
      have heq := (hTrap hm').2.2.2.2.1
      have h' : t = 1 := heq (by simp [klein_axialBase,he])
      exact ht.2.ne h'
    have hxi : x ∈ Ioo 0 L := ⟨(mul_pos ht.1 hL).trans hxt,hxLt⟩
    exact ⟨x,hxi,(hmin x (Ioo_subset_Icc_self hxi) t hm').trans_lt ((lt_div_iff₀ hL).mpr hxt)⟩
  obtain ⟨x,hx,hn⟩ := exists_axial_nonlinear_contact hclosed hL hf0 hf1 hgraph hmin hstrict
  refine ⟨hgraph,hmin,x,hx,hn,?_⟩
  apply positive_left_support_of_pos hx (axial_floor_convex hK hseg hProj) hf0
  exact axial_height_positive hTrap hM hx.1 (hgraph x (Ioo_subset_Icc_self hx))

end
end KKM.HyperbolicProduct
