import HyperbolicProductNormalize
import HyperbolicProductTopology

/-! Uniqueness of the synchronized metric chord, also after positive rescaling of the
hyperbolic factor. Thus ordinary hulls use exactly the checked chart stages. -/

open Matrix Set
open scoped Matrix unitInterval
open KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanKlein
open KKM.HullStageDescent

namespace KKM.HyperbolicProduct

noncomputable section

private theorem cosh_chordLength_sheet {P Q : Mat₂} (hp : P.PosDef) (hq : Q.PosDef)
    (hpd : P.det=1) (hqd : Q.det=1) :
    Real.cosh (chordLength P Q) = ((P+Q).det-2)/2 := by
  obtain ⟨G,hG,d,rfl,rfl⟩ := unit_sheet_line hp hq hpd hqd
  rw [chordLength_unitLine_pair G hG, zero_sub, abs_neg, Real.cosh_abs]
  have h := unitLine_hyperbolic_pairing G hG 0 d
  rw [(unitLine_posDef_det G hG 0).2,(unitLine_posDef_det G hG d).2,sub_zero] at h
  rw [Real.cosh_eq]
  simp only [zero_sub] at h
  linarith

private theorem axial_cons (s : ℝ) : axialBase s = !![Real.exp s,0;0,Real.exp (-s)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialBase, unitLine, MatrixPowerMean2.congr, Matrix.diagonal_apply]

private theorem eq_axial_of_distances {Z : Mat₂} (hZ : Z.PosDef) (hZd : Z.det=1)
    {d s : ℝ} (hd : 0 < d)
    (h0 : chordLength 1 Z = chordLength 1 (axialBase s))
    (h1 : chordLength Z (axialBase d) = chordLength (axialBase s) (axialBase d)) :
    Z = axialBase s := by
  have h1' : (1 : Mat₂).PosDef := by
    rw [← axialBase_zero]
    exact (unitLine_posDef_det (1 : Mat₂) (by simp) 0).1
  have hsum := congrArg Real.cosh h0
  have hsTrace : Real.cosh (chordLength 1 (axialBase s)) = traceHalf (axialBase s) :=
    cosh_chordLength_from_identity (unitLine_posDef_det (1 : Mat₂) (by simp) s).1
      (unitLine_posDef_det (1 : Mat₂) (by simp) s).2
  rw [cosh_chordLength_from_identity hZ hZd, hsTrace] at hsum
  simp [traceHalf, axial_cons] at hsum
  have hWeighted := congrArg Real.cosh h1
  have hsd : (axialBase s).det=1 := (unitLine_posDef_det (1 : Mat₂) (by simp) s).2
  have hdd : (axialBase d).det=1 := (unitLine_posDef_det (1 : Mat₂) (by simp) d).2
  have hPosS : (axialBase s).PosDef := (unitLine_posDef_det (1 : Mat₂) (by simp) s).1
  have hPosD : (axialBase d).PosDef := (unitLine_posDef_det (1 : Mat₂) (by simp) d).1
  rw [cosh_chordLength_sheet hZ hPosD hZd hdd,
    cosh_chordLength_sheet hPosS hPosD hsd hdd] at hWeighted
  have hZsymm : Z 1 0 = Z 0 1 := by
    simpa using congrFun (congrFun hZ.isHermitian.eq (0 : Fin 2)) (1 : Fin 2)
  simp only [Matrix.det_fin_two, hZsymm] at hZd
  have hp (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  simp [Matrix.det_fin_two, Matrix.add_apply, axial_cons, hZsymm] at hWeighted
  have hall : (Real.exp (-d)-Real.exp d)*(Z 0 0-Real.exp s) = 0 := by
    nlinarith only [hWeighted,hZd,hsum,hp s,hp d,
      congrArg (Real.exp d * ·) hsum]
  have hne : Real.exp (-d)-Real.exp d ≠ 0 :=
    sub_ne_zero.mpr ((Real.exp_lt_exp.mpr (neg_lt_self hd)).ne)
  have hz00 := sub_eq_zero.mp ((mul_eq_zero.mp hall).resolve_left hne)
  have hz11 : Z 1 1 = Real.exp (-s) := by linarith
  have hz01 : Z 0 1 = 0 := by
    rw [hz00,hz11,hp] at hZd
    exact mul_self_eq_zero.mp (by linarith [hZd])
  rw [axial_cons]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz00,hz11,hz01,hZsymm]

/-- A point at the prescribed distances to both ends is the selected sheet chord point. -/
theorem sheet_eq_chord_of_distances (A B Z : Sheet) {t : ℝ}
    (hA : dist A Z = t*dist A B) (hB : dist Z B = (1-t)*dist A B) :
    Z = sheetChord A B t := by
  by_cases hAB : A = B
  · subst B
    rw [dist_self,mul_zero] at hA
    have hz := (eq_of_dist_eq_zero hA).symm
    subst Z
    have h0 : sheetChord A A 0 = A := by
      apply Subtype.ext
      simp [sheetChord,baseChord,MatrixPowerMeanWeights.weight_left,MatrixPowerMeanWeights.weight_right]
    have hZero := sheetChord_dist A A t 0
    rw [h0,dist_self,mul_zero] at hZero
    exact (eq_of_dist_eq_zero hZero).symm
  · have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    obtain ⟨G,hG,d,hd,hNormA,hNormB⟩ := exists_axial_normalization A.property.1 B.property.1
      A.property.2 B.property.2 hne
    have hdAB : dist A B = d := by
      rw [sheet_dist, ← unitCongr_chordLength hG A.val B.val, hNormA,hNormB,
        ← axialBase_zero]
      exact (chordLength_unitLine_pair (1 : Mat₂) (by simp) 0 d).trans
        (by rw [zero_sub,abs_neg,abs_of_pos hd])
    let Z' := unitCongr G Z.val
    have axial_length (x y : ℝ) : chordLength (axialBase x) (axialBase y) = |x-y| :=
      chordLength_unitLine_pair (1 : Mat₂) (by simp) x y
    have hzD0 : chordLength 1 Z' = chordLength 1 (axialBase (d*t)) := by
      have hp : 0 ≤ d*t := by
        rw [mul_comm,← hdAB,← hA]
        exact dist_nonneg
      calc
        chordLength 1 Z' = chordLength A.val Z.val := by
          rw [← hNormA, show Z' = unitCongr G Z.val from rfl, unitCongr_chordLength hG]
        _ = d*t := by rw [← sheet_dist A Z,hA,hdAB,mul_comm]
        _ = chordLength 1 (axialBase (d*t)) := by
          rw [show (1 : Mat₂) = axialBase 0 from axialBase_zero.symm]
          rw [axial_length,zero_sub,abs_neg,abs_of_nonneg hp]
    have hzD1 : chordLength Z' (axialBase d) = chordLength (axialBase (d*t)) (axialBase d) := by
      rw [← hNormB,show Z'=unitCongr G Z.val from rfl,unitCongr_chordLength hG,
        ← sheet_dist Z B,hB,hNormB, hdAB, axial_length]
      have hpos : 0 ≤ (1-t)*d := by rw [← hdAB,← hB]; exact dist_nonneg
      rw [show d*t-d = -((1-t)*d) by ring,abs_neg,abs_of_nonneg hpos]
    have hz := eq_axial_of_distances (unitCongr_posDef hG Z.property.1)
      ((unitCongr_det hG Z.val).trans Z.property.2) hd hzD0 hzD1
    apply Subtype.ext
    apply (unitCongrHomeomorph G hG).injective
    change Z' = unitCongr G (baseChord A.val B.val t)
    rw [unitCongr_baseChord hG,hNormA,hNormB,← axialBase_zero]
    change Z' = baseChord (unitLine 1 0) (unitLine 1 d) t
    rw [baseChord_unitLine (1 : Mat₂) (by simp)]
    exact hz

private def lengthSquared (a : ℝ × ℝ) : ℝ := a.1^2+a.2^2

/-- Equality of the synchronized ℓ² distance forces equality, with the same fraction,
in both component triangle inequalities. -/
private theorem component_distances {a b c : ℝ × ℝ} {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hc0 : 0 ≤ c.1) (hc1 : 0 ≤ c.2)
    (hle0 : c.1 ≤ a.1+b.1) (hle1 : c.2 ≤ a.2+b.2)
    (ha : lengthSquared a = t^2 * lengthSquared c)
    (hb : lengthSquared b = (1-t)^2 * lengthSquared c) :
    a.1 = t*c.1 ∧ a.2 = t*c.2 ∧ b.1 = (1-t)*c.1 ∧ b.2 = (1-t)*c.2 := by
  have hs0 := (sq_le_sq₀ hc0 (hc0.trans hle0)).mpr hle0
  have hs1 := (sq_le_sq₀ hc1 (hc1.trans hle1)).mpr hle1
  have hS : c.1^2+c.2^2 ≤ (a.1+b.1)^2+(a.2+b.2)^2 := add_le_add hs0 hs1
  have hp : 0 < t*(1-t) := mul_pos ht (sub_pos.mpr ht1)
  have he : ((1-t)*a.1-t*b.1)^2+((1-t)*a.2-t*b.2)^2 =
      t*(1-t)*(c.1^2+c.2^2-((a.1+b.1)^2+(a.2+b.2)^2)) := calc
    _ = (1-t)*lengthSquared a+t*lengthSquared b-
        t*(1-t)*((a.1+b.1)^2+(a.2+b.2)^2) := by unfold lengthSquared; ring
    _ = _ := by rw [ha,hb]; unfold lengthSquared; ring
  have hn := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hS)
  rw [← he] at hn
  have h0 : (1-t)*a.1-t*b.1 = 0 := sq_eq_zero_iff.mp <|
    le_antisymm (by nlinarith only [hn, sq_nonneg ((1-t)*a.2-t*b.2)]) (sq_nonneg _)
  have h1 : (1-t)*a.2-t*b.2 = 0 := sq_eq_zero_iff.mp <|
    le_antisymm (by nlinarith only [hn, sq_nonneg ((1-t)*a.1-t*b.1)]) (sq_nonneg _)
  rw [h0,h1] at he
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add] at he
  have hsum := (mul_eq_zero.mp he.symm).resolve_left hp.ne'
  have he0 : c.1 = a.1+b.1 := (sq_eq_sq₀ hc0 (hc0.trans hle0)).mp (by linarith only [hs0,hs1,hsum])
  have he1 : c.2 = a.2+b.2 := (sq_eq_sq₀ hc1 (hc1.trans hle1)).mp (by linarith only [hs0,hs1,hsum])
  rw [he0,he1]
  exact ⟨by linarith only [h0],by linarith only [h1],by linarith only [h0],by linarith only [h1]⟩

/-- The L² distance with the standard upper half-plane distance rescaled in the first
factor, and with unchanged Euclidean height. -/
def scaledDistance (scale : ℝ) (P Q : Product) : ℝ :=
  Real.sqrt ((scale*dist P.1 Q.1)^2 + (dist P.2 Q.2)^2)

theorem scaledDistance_sq (scale : ℝ) (P Q : Product) :
    scaledDistance scale P Q ^ 2 = (scale*dist P.1 Q.1)^2 + (dist P.2 Q.2)^2 :=
  Real.sq_sqrt (by positivity)

theorem scaledDistance_pos {scale : ℝ} (hs : 0 < scale) {P Q : Product} (hne : P ≠ Q) :
    0 < scaledDistance scale P Q := by
  apply Real.sqrt_pos.mpr
  by_cases hp : P.1 = Q.1
  · have hq : P.2 ≠ Q.2 := fun he => hne (Prod.ext hp he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (dist_pos.mpr hq).ne')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_pos hs (dist_pos.mpr hp)).ne')
      (sq_nonneg _)

private theorem real_eq_mix_of_distances {x y z t : ℝ}
    (hx : dist x z = t*dist x y) (hy : dist z y = (1-t)*dist x y) :
    z = (1-t)*x+t*y := by
  by_cases hxy : x=y
  · subst y
    rw [dist_self,mul_zero] at hx
    rw [(eq_of_dist_eq_zero hx).symm]
    ring
  · simp only [Real.dist_eq] at hx hy
    have hx' := congrArg (·^2) hx
    have hy' := congrArg (·^2) hy
    simp only [sq_abs,mul_pow] at hx' hy'
    have h : (y-x)*(z-((1-t)*x+t*y)) = 0 := by linarith only [hx',hy']
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hxy)))

/-- The distances to both endpoints in the rescaled L² product determine a unique point. -/
theorem eq_productChord_of_scaledDistances {scale : ℝ} (hs : 0 < scale) (P Q Z : Product)
    {t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : scaledDistance scale P Z = t*scaledDistance scale P Q)
    (hb : scaledDistance scale Z Q = (1-t)*scaledDistance scale P Q) : Z = productChord P Q t := by
  rcases ht.1.eq_or_lt with he | h0
  · subst t
    rw [zero_mul] at ha
    rw [productChord_zero]
    by_contra hn
    exact (scaledDistance_pos hs (Ne.symm hn)).ne' ha
  rcases ht.2.eq_or_lt with he | h1
  · subst t
    rw [sub_self,zero_mul] at hb
    rw [productChord_one]
    by_contra hn
    exact (scaledDistance_pos hs hn).ne' hb
  let a := (scale * dist P.1 Z.1, dist P.2 Z.2)
  let b := (scale * dist Z.1 Q.1, dist Z.2 Q.2)
  let c := (scale * dist P.1 Q.1, dist P.2 Q.2)
  have hac : lengthSquared a = t^2 * lengthSquared c := by
    have he : scaledDistance scale P Z ^ 2 = (t * scaledDistance scale P Q) ^ 2 :=
      congrArg (· ^ 2) ha
    rw [mul_pow, scaledDistance_sq, scaledDistance_sq] at he
    simpa only [lengthSquared,a,c] using he
  have hbc : lengthSquared b = (1-t)^2 * lengthSquared c := by
    have he : scaledDistance scale Z Q ^ 2 = ((1-t) * scaledDistance scale P Q) ^ 2 :=
      congrArg (· ^ 2) hb
    rw [mul_pow, scaledDistance_sq, scaledDistance_sq] at he
    simpa only [lengthSquared,b,c] using he
  have hc0 : 0 ≤ c.1 := mul_nonneg hs.le dist_nonneg
  have hc1 : 0 ≤ c.2 := dist_nonneg
  have hle0 : c.1 ≤ a.1+b.1 := by
    change scale*dist P.1 Q.1 ≤ scale*dist P.1 Z.1+scale*dist Z.1 Q.1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hs.le
  have hle1 : c.2 ≤ a.2+b.2 := dist_triangle _ _ _
  obtain ⟨ha0,ha1,hb0,hb1⟩ := component_distances h0 h1 hc0 hc1 hle0 hle1 hac hbc
  apply Prod.ext
  · apply sheet_eq_chord_of_distances
    · apply (mul_left_cancel₀ hs.ne')
      change scale*dist P.1 Z.1 = scale*(t*dist P.1 Q.1)
      rw [show scale*(t*dist P.1 Q.1) = t*(scale*dist P.1 Q.1) by ring]
      exact ha0
    · apply (mul_left_cancel₀ hs.ne')
      change scale*dist Z.1 Q.1 = scale*((1-t)*dist P.1 Q.1)
      rw [show scale*((1-t)*dist P.1 Q.1) = (1-t)*(scale*dist P.1 Q.1) by ring]
      exact hb0
  · exact real_eq_mix_of_distances ha1 hb1

theorem scaledDistance_productChord (scale : ℝ) (P Q : Product) (t u : ℝ) :
    scaledDistance scale (productChord P Q t) (productChord P Q u) =
      |t-u| * scaledDistance scale P Q := by
  unfold scaledDistance
  change Real.sqrt ((scale * dist (sheetChord P.1 Q.1 t) (sheetChord P.1 Q.1 u))^2 +
    dist ((1-t)*P.2+t*Q.2) ((1-u)*P.2+u*Q.2)^2) = _
  rw [sheetChord_dist, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have he : (scale*(|t-u| * dist P.1 Q.1))^2 +
      (((1-t)*P.2+t*Q.2)-((1-u)*P.2+u*Q.2))^2 =
      (t-u)^2*((scale*dist P.1 Q.1)^2+(P.2-Q.2)^2) := by
    rw [show scale*(|t-u| * dist P.1 Q.1) = |t-u| * (scale*dist P.1 Q.1) by ring,mul_pow,sq_abs]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- Metric betweenness gives precisely the image of the minimizing product segment. -/
theorem scaledDistance_between_iff {scale : ℝ} (hs : 0 < scale) {P Q Z : Product} :
    scaledDistance scale P Z + scaledDistance scale Z Q = scaledDistance scale P Q ↔
      ∃ t : I, productChord P Q t = Z := by
  constructor
  · intro he
    by_cases hPQ : P = Q
    · subst Q
      have hself : scaledDistance scale P P = 0 := by simp [scaledDistance]
      rw [hself] at he
      have hz : Z = P := by
        by_contra hn
        have h1 := scaledDistance_pos hs (Ne.symm hn)
        have h2 : 0 ≤ scaledDistance scale Z P := Real.sqrt_nonneg _
        linarith
      exact ⟨0,(productChord_zero P P).trans hz.symm⟩
    · have hp := scaledDistance_pos hs hPQ
      have h1 : 0 ≤ scaledDistance scale P Z := Real.sqrt_nonneg _
      have h2 : 0 ≤ scaledDistance scale Z Q := Real.sqrt_nonneg _
      let t : ℝ := scaledDistance scale P Z / scaledDistance scale P Q
      have ht : t ∈ Icc 0 1 := ⟨div_nonneg h1 hp.le,(div_le_one hp).mpr (by linarith)⟩
      have hA : scaledDistance scale P Z = t * scaledDistance scale P Q := by
        dsimp [t]
        field_simp [hp.ne']
      have hB : scaledDistance scale Z Q = (1-t) * scaledDistance scale P Q := by
        rw [sub_mul,one_mul,← hA]
        linarith only [he]
      exact ⟨⟨t,ht⟩,(eq_productChord_of_scaledDistances hs P Q Z ht hA hB).symm⟩
  · rintro ⟨t,rfl⟩
    have hA := scaledDistance_productChord scale P Q 0 t
    have hB := scaledDistance_productChord scale P Q t 1
    rw [productChord_zero,zero_sub,abs_neg,abs_of_nonneg t.2.1] at hA
    rw [productChord_one,abs_of_nonpos (sub_nonpos.mpr t.2.2)] at hB
    rw [hA,hB]
    ring

/-- The smallest hull closed under every minimizing segment for the prescribed rescaling. -/
def ordinaryProductHull (scale : ℝ) (S : Set Product) : Set Product :=
  ⋂₀ {Q | S ⊆ Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, ∀ z,
    scaledDistance scale a z + scaledDistance scale z b = scaledDistance scale a b → z ∈ Q}

theorem ordinaryProductHull_eq_stageHull {scale : ℝ} (hs : 0 < scale) (S : Set Product) :
    ordinaryProductHull scale S = hull (fun P Q (t : I) => productChord P Q t) S := by
  apply subset_antisymm
  · apply sInter_subset_of_mem
    constructor
    · intro x hx
      exact mem_iUnion.mpr ⟨0,hx⟩
    · intro a ha b hb z hz
      obtain ⟨t,rfl⟩ := (scaledDistance_between_iff hs).mp hz
      exact hull_segmentClosed _ _ a ha b hb t
  · intro x hx
    apply mem_sInter.mpr
    intro Q hQ
    apply hull_minimal _ _ hQ.1 ?_ hx
    intro a ha b hb t
    exact hQ.2 a ha b hb _ ((scaledDistance_between_iff hs).mpr ⟨t,rfl⟩)

end
end KKM.HyperbolicProduct
