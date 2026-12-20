import HyperbolicProductAxis
import HyperbolicProductChord

/-! Change the apex and base midpoint to diagonal axial coordinates. -/

open Matrix Set
open scoped Matrix unitInterval
open KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanKlein
open KKM.MatrixPowerMeanWeights KKM.HullStageDescent

namespace KKM.HyperbolicProduct

noncomputable section

/-- Congruence on the determinant-one sheet, normalized by the determinant of the frame. -/
def unitCongr (G P : Mat₂) : Mat₂ := |G.det|⁻¹ • MatrixPowerMean2.congr G P

theorem unitCongr_add (G P Q : Mat₂) : unitCongr G (P+Q) = unitCongr G P + unitCongr G Q := by
  simp [unitCongr, MatrixPowerMean2.congr, Matrix.mul_add, Matrix.add_mul, smul_add]

theorem unitCongr_smul (G P : Mat₂) (r : ℝ) : unitCongr G (r • P) = r • unitCongr G P := by
  simp only [unitCongr, MatrixPowerMean2.congr, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [mul_comm]

theorem unitCongr_det {G : Mat₂} (hG : G.det ≠ 0) (P : Mat₂) : (unitCongr G P).det = P.det := by
  simp only [unitCongr, MatrixPowerMean2.congr, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
  rw [show G.det*P.det*G.det = G.det^2*P.det by ring, ← sq_abs G.det]
  field_simp [abs_ne_zero.mpr hG]

theorem unitCongr_posDef {G P : Mat₂} (hG : G.det ≠ 0) (hp : P.PosDef) :
    (unitCongr G P).PosDef := by
  rw [unitCongr, MatrixPowerMean2.congr, ← Matrix.smul_mul, ← Matrix.mul_smul]
  refine Matrix.PosDef.mul_mul_conjTranspose_same ?_ ?_
  · constructor
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, star_trivial, hp.isHermitian.eq]
    · intro v hv
      rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (abs_pos.mpr hG)) (hp.2 v hv)
  · exact Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det G).mpr hG.isUnit)

theorem unitCongr_one (P : Mat₂) : unitCongr 1 P = P := by
  simp [unitCongr, MatrixPowerMean2.congr]

theorem unitCongr_comp (G S P : Mat₂) : unitCongr G (unitCongr S P) = unitCongr (G*S) P := by
  rw [show unitCongr S P = |S.det|⁻¹ • MatrixPowerMean2.congr S P from rfl, unitCongr_smul]
  simp only [unitCongr, MatrixPowerMean2.congr, det_mul, abs_mul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  congr 1
  by_cases hG : G.det = 0
  · simp [hG]
  by_cases hS : S.det = 0
  · simp [hS]
  field_simp [abs_ne_zero.mpr hG, abs_ne_zero.mpr hS]
  exact mul_comm _ _

private theorem det_inv_ne_zero {G : Mat₂} (hG : G.det ≠ 0) : G⁻¹.det ≠ 0 := by
  intro h
  simpa [h] using Matrix.det_nonsing_inv_mul_det G hG.isUnit

theorem unitCongr_inv {G : Mat₂} (hG : G.det ≠ 0) (P : Mat₂) :
    unitCongr G⁻¹ (unitCongr G P) = P := by
  rw [unitCongr_comp, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG), unitCongr_one]

theorem unitCongr_chordLength {G : Mat₂} (hG : G.det ≠ 0) (P Q : Mat₂) :
    chordLength (unitCongr G P) (unitCongr G Q) = chordLength P Q := by
  rw [chordLength, ← unitCongr_add, unitCongr_det hG, ← chordLength]

theorem unitCongr_baseChord {G : Mat₂} (hG : G.det ≠ 0) (P Q : Mat₂) (t : ℝ) :
    unitCongr G (baseChord P Q t) = baseChord (unitCongr G P) (unitCongr G Q) t := by
  simp only [baseChord, unitCongr_chordLength hG, unitCongr_add, unitCongr_smul]

theorem unitCongr_unitLine_inv {G : Mat₂} (hG : G.det ≠ 0) (s : ℝ) :
    unitCongr G⁻¹ (unitLine G s) = axialBase s := by
  change unitCongr G⁻¹ (unitCongr G (Matrix.diagonal ![Real.exp s, Real.exp (-s)])) =
    unitCongr 1 (Matrix.diagonal ![Real.exp s, Real.exp (-s)])
  rw [unitCongr_inv hG, unitCongr_one]

/-- Invertible normalized congruences transport the whole hull and its closure. -/
def unitCongrHomeomorph (G : Mat₂) (hG : G.det ≠ 0) : Mat₂ ≃ₜ Mat₂ where
  toFun := unitCongr G
  invFun := unitCongr G⁻¹
  left_inv := unitCongr_inv hG
  right_inv P := by
    rw [unitCongr_comp, Matrix.mul_nonsing_inv G hG.isUnit, unitCongr_one]
  continuous_toFun := by unfold unitCongr MatrixPowerMean2.congr; fun_prop
  continuous_invFun := by unfold unitCongr MatrixPowerMean2.congr; fun_prop

private theorem axialBase_eq (s : ℝ) : axialBase s = Matrix.diagonal ![Real.exp s, Real.exp (-s)] := by
  simp [axialBase, unitLine, MatrixPowerMean2.congr]

private def swapMatrix : Mat₂ := !![0,1;1,0]

private theorem swapMatrix_det : swapMatrix.det = -1 := by
  norm_num [swapMatrix, Matrix.det_fin_two]

private theorem swap_axialBase (s : ℝ) : unitCongr swapMatrix (axialBase s) = axialBase (-s) := by
  rw [unitCongr, swapMatrix_det, MatrixPowerMean2.congr, axialBase_eq, axialBase_eq]
  simp only [abs_neg, abs_one, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, star_trivial] <;>
    norm_num [swapMatrix, Matrix.diagonal_apply]

/-- Move any distinct apex and base midpoint to the identity and a positive point on the axis. -/
theorem exists_axial_normalization {A R : Mat₂} (ha : A.PosDef) (hr : R.PosDef)
    (hda : A.det = 1) (hdr : R.det = 1) (hne : A ≠ R) :
    ∃ G : Mat₂, G.det ≠ 0 ∧ ∃ L : ℝ, 0 < L ∧
      unitCongr G A = 1 ∧ unitCongr G R = axialBase L := by
  obtain ⟨S,hS,l,hA,hR⟩ := unit_sheet_line ha hr hda hdr
  have hl : l ≠ 0 := by
    intro h
    exact hne (hA.trans (by simpa [h] using hR.symm))
  have ha' : unitCongr S⁻¹ A = 1 := by rw [hA, unitCongr_unitLine_inv hS, axialBase_zero]
  have hr' : unitCongr S⁻¹ R = axialBase l := by rw [hR, unitCongr_unitLine_inv hS]
  rcases lt_or_gt_of_ne hl with hn | hp
  · refine ⟨swapMatrix*S⁻¹, ?_, -l, neg_pos.mpr hn, ?_, ?_⟩
    · rw [det_mul, swapMatrix_det]
      exact mul_ne_zero (by norm_num) (det_inv_ne_zero hS)
    · rw [← unitCongr_comp,ha',← axialBase_zero,swap_axialBase,neg_zero,axialBase_zero]
    · rw [← unitCongr_comp,hr',swap_axialBase]
  · exact ⟨S⁻¹,det_inv_ne_zero hS,l,hp,ha',hr'⟩

private theorem weight_half_positive_length {d : ℝ} (hd : 0 < d) :
    weight d (1/2) = (2*Real.cosh (d/2))⁻¹ := by
  rw [weight, if_neg hd.ne', show d*(1/2:ℝ)=d/2 by ring]
  nth_rw 2 [show d = 2*(d/2) by ring]
  rw [Real.sinh_two_mul]
  field_simp [(Real.sinh_pos_iff.mpr (by positivity : 0 < d/2)).ne', (Real.cosh_pos _).ne']
  ring

/-- Equal apex lengths and a positive diagonal midpoint force the base endpoints to be
reflections, and place the midpoint strictly closer to the apex than either endpoint. -/
theorem axial_base_reflected {B C : Mat₂} (hb : B.PosDef) (hc : C.PosDef)
    (hdb : B.det = 1) (hdc : C.det = 1) (hBC : B ≠ C)
    (hIso : chordLength 1 C = chordLength 1 B) {L : ℝ} (hL : 0 < L)
    (hMid : baseChord B C (1/2) = axialBase L) :
    klein C = ((klein B).1, -(klein B).2) ∧ (klein B).1 = Real.tanh L ∧
      L < chordLength 1 B ∧ (klein B).2 ≠ 0 := by
  have htrace : traceHalf C = traceHalf B := by
    rw [← cosh_chordLength_from_identity hc hdc, ← cosh_chordLength_from_identity hb hdb, hIso]
  let d := chordLength B C
  let w := weight d (1/2)
  have hd : 0 < d := chordLength_pos_of_ne hb hc hdb hdc hBC
  have hw : 0 < w := weight_pos hd.le (by norm_num)
  have hsum : w • B + w • C = axialBase L := by
    rw [baseChord, show (1:ℝ)-(1/2)=1/2 by norm_num] at hMid
    exact hMid
  have hsymmB : B 1 0 = B 0 1 := by
    simpa using congrFun (congrFun hb.isHermitian.eq (0 : Fin 2)) (1 : Fin 2)
  have hsymmC : C 1 0 = C 0 1 := by
    simpa using congrFun (congrFun hc.isHermitian.eq (0 : Fin 2)) (1 : Fin 2)
  have hoff : C 0 1 = -(B 0 1) := by
    have h := congrArg (fun M : Mat₂ => M 0 1) hsum
    simp [Matrix.smul_apply, Matrix.add_apply, axialBase_eq, Matrix.diagonal_apply] at h
    nlinarith only [h, hw, mul_eq_zero.mp (show w * (B 0 1 + C 0 1) = 0 by linarith)]
  have htr : C 1 1 = B 0 0 + B 1 1 - C 0 0 := by
    simp only [traceHalf] at htrace
    linarith
  have hprod : C 0 0 * C 1 1 = B 0 0 * B 1 1 := by
    rw [Matrix.det_fin_two, hsymmB] at hdb
    rw [Matrix.det_fin_two, hsymmC, hoff] at hdc
    nlinarith
  have hdiag : C 0 0 = B 0 0 := by
    have hh : (C 0 0 - B 0 0)*(C 0 0 - B 1 1)=0 := by
      rw [htr] at hprod
      nlinarith only [hprod]
    rcases mul_eq_zero.mp hh with h | h
    · exact sub_eq_zero.mp h
    · have hswap := sub_eq_zero.mp h
      have hdiag' : C 1 1 = B 0 0 := by rw [htr,hswap]; ring
      have hm0 := congrArg (fun M : Mat₂ => M 0 0) hsum
      have hm1 := congrArg (fun M : Mat₂ => M 1 1) hsum
      simp [Matrix.smul_apply, Matrix.add_apply, axialBase_eq, Matrix.diagonal_apply, hswap] at hm0
      simp [Matrix.smul_apply, Matrix.add_apply, axialBase_eq, Matrix.diagonal_apply, hdiag'] at hm1
      exact ((Real.exp_lt_exp.mpr (neg_lt_self hL)).ne (by linarith)).elim
  have hdiag' : C 1 1 = B 1 1 := by rw [htr,hdiag]; ring
  have hmirror : klein C = ((klein B).1, -(klein B).2) := by
    apply Prod.ext <;> simp [klein, MatrixPowerMeanArea.spatial, htrace, hdiag, hdiag', hoff,
      smul_eq_mul, mul_neg]
  have htb := traceHalf_ge_one hb hdb
  have ha : (klein B).1 = Real.tanh L := by
    have hm := congrArg Prod.fst (klein_midpoint_of_eq_traceHalf (zero_lt_one.trans_le htb) htrace.symm)
    rw [hMid, klein_axialBase, hmirror] at hm
    simp only [mix, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hm
    linarith
  have hLT : L < chordLength 1 B := by
    have ht : traceHalf (axialBase L) = Real.cosh L := by
      rw [axialBase_eq, traceHalf, Real.cosh_eq]
      simp [Matrix.diagonal_apply]
    have hoo : Real.cosh L < Real.cosh (chordLength 1 B) := by
      rw [cosh_chordLength_from_identity hb hdb, ← ht, ← hMid, traceHalf_chord, htrace,
        show (1:ℝ)-(1/2)=1/2 by norm_num, ← show d=chordLength B C from rfl,
        weight_half_positive_length hd]
      have hcosh : 1 < Real.cosh (d/2) := Real.one_lt_cosh.mpr (by positivity)
      have hp := (div_lt_iff₀ (Real.cosh_pos (d/2))).mpr
        (lt_mul_of_one_lt_right (zero_lt_one.trans_le htb) hcosh)
      convert hp using 1
      ring
    simpa [abs_of_pos hL, abs_of_nonneg (chordLength_nonneg 1 B)] using Real.cosh_lt_cosh.mp hoo
  refine ⟨hmirror,ha,hLT,?_⟩
  intro h0
  have h : B 0 1 = 0 := by
    simpa [klein, MatrixPowerMeanArea.spatial, smul_eq_mul, mul_eq_zero,
      (zero_lt_one.trans_le htb).ne'] using h0
  apply hBC
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdiag,hdiag',h,hoff,hsymmB,hsymmC]

/-- Normalize the horizontal frame and two unequal heights in the chart. -/
def normalizeProduct (G : Mat₂) (hG : G.det ≠ 0) (u v : ℝ) (huv : u ≠ v) :
    Point ≃ₜ Point :=
  (unitCongrHomeomorph G hG).prodCongr
    { toFun := fun x => (x-u)/(v-u)
      invFun := fun y => u+(v-u)*y
      left_inv := by
        intro x
        dsimp
        field_simp [sub_ne_zero.mpr huv.symm]
      right_inv := by
        intro y
        dsimp
        field_simp [sub_ne_zero.mpr huv.symm]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem normalizeProduct_chord (G : Mat₂) (hG : G.det ≠ 0) (u v : ℝ) (huv : u ≠ v)
    (P Q : Point) (t : I) :
    normalizeProduct G hG u v huv (chord 0 P Q t) =
      chord 0 (normalizeProduct G hG u v huv P) (normalizeProduct G hG u v huv Q) t := by
  refine Prod.ext (unitCongr_baseChord hG _ _ _) ?_
  change (heightChord 0 _ P.2 Q.2 t - u)/(v-u) =
    heightChord 0 _ ((P.2-u)/(v-u)) ((Q.2-u)/(v-u)) t
  simp only [heightChord, abs_zero, zero_mul, weight_zero_length]
  field_simp [sub_ne_zero.mpr huv.symm]
  ring

theorem normalizeProduct_hull (G : Mat₂) (hG : G.det ≠ 0) (u v : ℝ) (huv : u ≠ v)
    (S : Set Point) :
    normalizeProduct G hG u v huv '' hull (chord 0) S =
      hull (chord 0) (normalizeProduct G hG u v huv '' S) :=
  image_hull_of_interpolation _ _ _ _ (normalizeProduct_chord G hG u v huv)

/-- The product obstruction reduces to the reflected, height-normalized case by an actual
homeomorphism that preserves every finite stage. -/
theorem isosceles_chart_nonclosed_of_normalized
    (hnormalized : ∀ (B C : Mat₂) (L : ℝ), B.PosDef → C.PosDef → B.det = 1 → C.det = 1 →
      0 < L → baseChord B C (1/2) = axialBase L →
      chordLength 1 C = chordLength 1 B →
      klein C = ((klein B).1, -(klein B).2) → (klein B).1 = Real.tanh L →
      L < chordLength 1 B → (klein B).2 ≠ 0 →
      ¬ IsClosed (hull (chord 0) ({(1,0),(B,1),(C,1)} : Set Point)))
    {A B C : Mat₂} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (hAd : A.det = 1) (hBd : B.det = 1) (hCd : C.det = 1)
    (hBC : B ≠ C) (hIso : chordLength A C = chordLength A B)
    (hNondegenerate : A ≠ baseChord B C (1/2)) {u v : ℝ} (huv : u ≠ v) :
    ¬ IsClosed (hull (chord 0) ({(A,u),(B,v),(C,v)} : Set Point)) := by
  let R := baseChord B C (1/2)
  have hR : R.PosDef ∧ R.det = 1 := by
    obtain ⟨S,hS,d,heB,heC⟩ := unit_sheet_line hB hC hBd hCd
    rw [show R = baseChord B C (1/2) from rfl, heB, heC, baseChord_unitLine S hS]
    exact unitLine_posDef_det S hS _
  obtain ⟨G,hG,L,hL,hGA,hGR⟩ := exists_axial_normalization hA hR.1 hAd hR.2 hNondegenerate
  let B' := unitCongr G B
  let C' := unitCongr G C
  have hB' : B'.PosDef := unitCongr_posDef hG hB
  have hC' : C'.PosDef := unitCongr_posDef hG hC
  have hdB' : B'.det = 1 := (unitCongr_det hG B).trans hBd
  have hdC' : C'.det = 1 := (unitCongr_det hG C).trans hCd
  have hBC' : B' ≠ C' := fun h => hBC ((unitCongrHomeomorph G hG).injective h)
  have hI' : chordLength 1 C' = chordLength 1 B' := by
    rw [← hGA, show C' = unitCongr G C from rfl, show B' = unitCongr G B from rfl,
      unitCongr_chordLength hG, unitCongr_chordLength hG, hIso]
  have hM' : baseChord B' C' (1/2) = axialBase L := by
    rw [show B' = unitCongr G B from rfl, show C' = unitCongr G C from rfl,
      ← unitCongr_baseChord hG, hGR]
  obtain ⟨hm,hAxis,hLD,hn⟩ := axial_base_reflected hB' hC' hdB' hdC' hBC' hI' hL hM'
  intro hclosed
  have him := (normalizeProduct G hG u v huv).isClosedMap _ hclosed
  rw [normalizeProduct_hull] at him
  have hS : normalizeProduct G hG u v huv '' ({(A,u),(B,v),(C,v)} : Set Point) =
      ({(1,0),(B',1),(C',1)} : Set Point) := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have ha : normalizeProduct G hG u v huv (A,u) = (1,0) := by
      change (unitCongr G A,(u-u)/(v-u)) = _
      simp [hGA]
    have hb : normalizeProduct G hG u v huv (B,v) = (B',1) := by
      change (B',(v-u)/(v-u)) = _
      simp [sub_ne_zero.mpr huv.symm]
    have hc : normalizeProduct G hG u v huv (C,v) = (C',1) := by
      change (C',(v-u)/(v-u)) = _
      simp [sub_ne_zero.mpr huv.symm]
    rw [ha,hb,hc]
  rw [hS] at him
  exact hnormalized B' C' L hB' hC' hdB' hdC' hL hM' hI' hm hAxis hLD hn him

end
end KKM.HyperbolicProduct
