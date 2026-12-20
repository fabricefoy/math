import HyperbolicProductFloor
import HyperbolicProductNormalize

/-! One-sided support in upper half-plane coordinates at a convex axial lower contact. -/

open Set Filter Matrix
open scoped Matrix Topology unitInterval
open KKM.TangentChord KKM.MatrixPowerMeanCurvature KKM.MatrixPowerMeanLocalChord
open KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanLowerGraph
open KKM.MatrixPowerMeanKlein KKM.MatrixPowerMeanWeights KKM.HullStageDescent

namespace KKM.HyperbolicProduct

noncomputable section

def axisLog (p : Coord) : ℝ := Real.log (p.1^2+p.2.1^2)/2

private theorem axisLog_axial (s h : ℝ) : axisLog (0,Real.exp s,h) = s := by
  simp [axisLog, pow_two, ← Real.exp_add]

private theorem axisLog_deriv {γ : ℝ → Coord} {w : Coord} {s h : ℝ}
    (hγ : HasDerivAt γ w 0) (hγ0 : γ 0 = (0,Real.exp s,h)) :
    HasDerivAt (axisLog ∘ γ) (w.2.1 / Real.exp s) 0 := by
  let Y : Coord →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hx := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hy := Y.hasFDerivAt.comp_hasDerivAt 0 hγ
  change HasDerivAt (fun t => (γ t).1) w.1 0 at hx
  change HasDerivAt (fun t => (γ t).2.1) w.2.1 0 at hy
  have hd := (hx.pow 2).add (hy.pow 2)
  have hne : (γ 0).1 ^ 2 + (γ 0).2.1 ^ 2 ≠ 0 := by simp [hγ0, Real.exp_ne_zero]
  have hh := (hd.log hne).div_const 2
  convert hh using 1
  simp [hγ0]
  field_simp [Real.exp_ne_zero s]
  ring

/-- Extend the profile linearly on the right and take the backward axial velocity. -/
theorem backward_axial_mem_tangent {Q : Set Coord} {L s m : ℝ} {f : ℝ → ℝ}
    (hs : s ∈ Ioo 0 L) (hdf : HasDerivWithinAt f m (Iio s) s)
    (hg : ∀ x ∈ Icc 0 L, ((0,Real.exp x,f x) : Coord) ∈ Q) :
    -((0,Real.exp s,m) : Coord) ∈ tangentCone Q (0,Real.exp s,f s) := by
  let F := fun x : ℝ => if x < s then f x else f s + m*(x-s)
  have hFs : F s = f s := by simp [F]
  have hleft : HasDerivWithinAt F m (Iio s) s := by
    exact hdf.congr (fun x (hx : x < s) => by simp [F,hx]) hFs
  have hAff : HasDerivAt (fun x : ℝ => f s + m*(x-s)) m s := by
    simpa using (((hasDerivAt_id s).sub_const s).const_mul m).const_add (f s)
  have hright : HasDerivWithinAt F m (Ici s) s := by
    exact hAff.hasDerivWithinAt.congr_of_mem (fun x (hx : s ≤ x) => by simp [F,not_lt.mpr hx])
      (left_mem_Ici)
  have hFull := hleft.union hright
  rw [Iio_union_Ici, hasDerivWithinAt_univ] at hFull
  let γ := fun t : ℝ => ((0,Real.exp (s-t),F (s-t)) : Coord)
  have ht : HasDerivAt (fun t : ℝ => s-t) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_sub s
  have he := (Real.hasDerivAt_exp (s-0)).comp 0 ht
  have hF' : HasDerivAt F m (s-0) := by simpa using hFull
  have hf : HasDerivAt (F ∘ fun t : ℝ => s-t) (m*(-1)) 0 := hF'.comp 0 ht
  have hγ : HasDerivAt γ (-((0,Real.exp s,m) : Coord)) 0 := by
    simpa [γ, Function.comp_def] using (hasDerivAt_const 0 (0:ℝ)).prodMk (he.prodMk hf)
  apply subset_closure
  refine ⟨γ,by simp [γ,hFs],hγ,?_⟩
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (eventually_lt_nhds hs.1)] with t ht ht'
  have hu : s-t < s := sub_lt_self _ ht
  have htpos : 0 < t := ht
  simpa [γ,F,hu,htpos] using hg (s-t) ⟨sub_nonneg.mpr ht'.le,(sub_le_self _ ht.le).trans hs.2.le⟩

/-- A support inequality obtained by reflecting to the median gives the characteristic
covector inequality on the closed cone of one-sided arc velocities. -/
theorem characteristic_support_of_retract {Q : Set Coord} {s h m : ℝ}
    (hN : ∀ᶠ z in 𝓝 ((0,Real.exp s,h) : Coord),
      z ∈ Q → h + m*(axisLog z-s) ≤ z.2.2) :
    ∀ w ∈ tangentCone Q (0,Real.exp s,h),
      0 ≤ characteristic ((0,Real.exp s,m) : Coord) w := by
  let U : Coord := (0,Real.exp s,m)
  have hchar (w : Coord) : characteristic U w = w.2.2 - m*(w.2.1/Real.exp s) := by
    simp [characteristic,U]
    field_simp [Real.exp_ne_zero s]
    exact Or.inl (by ring)
  have he : (fun w => characteristicCLM U w) = characteristic U :=
    funext (fun w => characteristicCLM_apply U w)
  have hclosed : IsClosed {w : Coord | 0 ≤ characteristic U w} := by
    rw [← he]
    exact isClosed_le continuous_const (characteristicCLM U).continuous
  apply closure_minimal _ hclosed
  intro w hw
  obtain ⟨γ,hγ0,hγ,hQ⟩ := hw
  have hH := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hγ
  change HasDerivAt (fun t => (γ t).2.2) w.2.2 0 at hH
  let φ := fun t => (γ t).2.2 - (h + m*(axisLog (γ t)-s))
  have hder : HasDerivAt φ (w.2.2 - m*(w.2.1/Real.exp s)) 0 := by
    have hl := (axisLog_deriv hγ hγ0).sub_const s
    exact hH.sub ((hl.const_mul m).const_add h)
  have hφ0 : φ 0 = 0 := by simp [φ,hγ0,axisLog_axial]
  have hlim := hder.hasDerivWithinAt (s := Ioi (0 : ℝ))
  rw [hasDerivWithinAt_iff_tendsto_slope, diff_singleton_eq_self not_mem_Ioi_self] at hlim
  change 0 ≤ characteristic U w
  rw [hchar]
  apply ge_of_tendsto hlim
  have hcont : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 ((0,Real.exp s,h) : Coord)) :=
    hγ0 ▸ hγ.continuousAt.continuousWithinAt
  filter_upwards [hcont.eventually hN,hQ,eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t ht htQ ht0
  simpa [slope_def_field,hφ0] using div_nonneg (sub_nonneg.mpr (ht htQ)) (le_of_lt ht0)

private def liftChart (P : Sheet) (h : ℝ) : PositiveMatrix :=
  ⟨Real.exp h • P.val, by
    have hp := P.property.1
    constructor
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul,star_trivial,hp.isHermitian.eq]
    · intro v hv
      rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      exact mul_pos (Real.exp_pos h) (hp.2 v hv)⟩

private theorem chart_liftChart (P : Sheet) (h : ℝ) : chart 0 (liftChart P h) = (P.val,h) := by
  have hr : radius ((liftChart P h).val) = Real.exp h := by
    change Real.sqrt ((Real.exp h • P.val).det) = _
    rw [Matrix.det_smul,Fintype.card_fin,P.property.2,mul_one,Real.sqrt_sq (Real.exp_pos h).le]
  rw [chart, coordinates]
  apply Prod.ext
  · change (radius (liftChart P h).val)⁻¹ • (Real.exp h • P.val) = P.val
    rw [hr, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]
  · simp [heightValue,hr]

/-- Every reflected, normalized generating triple is the height chart of three positive matrices.
This makes the checked curvature and cone lemmas for matrix hulls applicable. -/
theorem normalized_chart_generators {B C : Mat₂} (hb : B.PosDef) (hc : C.PosDef)
    (hbd : B.det=1) (hcd : C.det=1) :
    ∃ G : Set PositiveMatrix, G.Finite ∧ G.Nonempty ∧
      chart 0 '' G = ({(1,0),(B,1),(C,1)} : Set Point) := by
  have hIdentity : (1 : Mat₂).PosDef := by
    rw [← axialBase_zero]
    exact (unitLine_posDef_det (1 : Mat₂) (by simp) 0).1
  let A := liftChart ⟨1,hIdentity,by simp⟩ 0
  let A' := liftChart ⟨B,hb,hbd⟩ 1
  let A'' := liftChart ⟨C,hc,hcd⟩ 1
  refine ⟨{A,A',A''}, ((finite_singleton A'').insert A').insert A,⟨A,by simp⟩,?_⟩
  rw [image_insert_eq,image_insert_eq,image_singleton,chart_liftChart,chart_liftChart,chart_liftChart]

private def mirrorFrame : Mat₂ := Matrix.diagonal ![1,-1]

private theorem mirrorFrame_det : mirrorFrame.det = -1 := by
  norm_num [mirrorFrame, Matrix.det_fin_two, Matrix.diagonal_apply]

private theorem mirrorFrame_star : mirrorFrameᴴ = mirrorFrame := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mirrorFrame, Matrix.diagonal_apply, Matrix.conjTranspose_apply]

private theorem unitCongr_mirror_apply (P : Mat₂) (i j : Fin 2) :
    unitCongr mirrorFrame P i j = (![(1:ℝ),-1] i) * P i j * (![(1:ℝ),-1] j) := by
  simp [unitCongr, mirrorFrame_det, MatrixPowerMean2.congr, mirrorFrame_star, mirrorFrame,
    Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem klein_unitCongr_mirror (P : Mat₂) :
    klein (unitCongr mirrorFrame P) = ((klein P).1, -(klein P).2) := by
  apply Prod.ext <;> simp [klein,traceHalf,MatrixPowerMeanArea.spatial,unitCongr_mirror_apply,
    Prod.smul_mk, smul_eq_mul, mul_neg]

private theorem unitCongr_mirror_halfPlane (x y : ℝ) :
    unitCongr mirrorFrame (halfPlaneMatrix x y) = halfPlaneMatrix (-x) y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unitCongr_mirror_apply, MatrixPowerMeanCurvature.halfPlaneMatrix, neg_div]

theorem reflected_mem_normalized_hull {B C : Mat₂} (hB : B.PosDef) (hC : C.PosDef)
    (hBd : B.det=1) (hCd : C.det=1) (hMirror : klein C = ((klein B).1,-(klein B).2))
    {P : Point} (hP : P ∈ normalizedChartHull B C) :
    (unitCongr mirrorFrame P.1, P.2) ∈ normalizedChartHull B C := by
  let g := fun p : Point => (unitCongr mirrorFrame p.1,p.2)
  have hd : mirrorFrame.det ≠ 0 := by rw [mirrorFrame_det]; norm_num
  have hG : ∀ p q : Point, ∀ t : I, g (chord 0 p q t) = chord 0 (g p) (g q) t := by
    intro p q t
    exact Prod.ext (unitCongr_baseChord hd _ _ _) (by simp [g,chord,heightChord_zero])
  have h1 : unitCongr mirrorFrame 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [unitCongr_mirror_apply, Matrix.one_apply]
  have hb : unitCongr mirrorFrame B = C := by
    apply klein_injective_sheet (unitCongr_posDef hd hB) hC ((unitCongr_det hd B).trans hBd) hCd
    rw [klein_unitCongr_mirror,hMirror]
  have hc : unitCongr mirrorFrame C = B := by
    apply klein_injective_sheet (unitCongr_posDef hd hC) hB ((unitCongr_det hd C).trans hCd) hBd
    rw [klein_unitCongr_mirror,hMirror]
    simp
  have he : g '' ({(1,0),(B,1),(C,1)} : Set Point) = {(1,0),(B,1),(C,1)} := by
    rw [image_insert_eq,image_insert_eq,image_singleton]
    simp only [g, h1,hb,hc]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, or_comm, or_left_comm]
  have hH := image_hull_of_interpolation (chord 0) ({(1,0),(B,1),(C,1)} : Set Point) g (chord 0) hG
  rw [he] at hH
  change g P ∈ hull (chord 0) ({(1,0),(B,1),(C,1)} : Set Point)
  rw [← hH]
  exact ⟨P,hP,rfl⟩

/-- The midpoint with the reflected point lies on the axis, at height `log √(x²+y²)`
in signed horizontal arclength. -/
theorem reflection_midpoint_base {x y : ℝ} (hy : 0 < y) :
    baseChord (halfPlaneMatrix x y) (halfPlaneMatrix (-x) y) (1/2) =
      axialBase (axisLog (x,y,0)) := by
  let P := halfPlaneMatrix x y
  let Q := halfPlaneMatrix (-x) y
  have hps : P.PosDef ∧ P.det=1 := ⟨halfPlaneMatrix_posDef x y hy,halfPlaneMatrix_det x hy.ne'⟩
  have hqs : Q.PosDef ∧ Q.det=1 := ⟨halfPlaneMatrix_posDef (-x) y hy,halfPlaneMatrix_det (-x) hy.ne'⟩
  let R := baseChord P Q (1/2)
  have hR := baseChord_sheet (⟨P,hps⟩ : Sheet) (⟨Q,hqs⟩ : Sheet) (1/2)
  change R.PosDef ∧ R.det=1 at hR
  let w := weight (chordLength P Q) (1/2)
  have hw : 0 < w := weight_pos (chordLength_nonneg _ _) (by norm_num)
  have hRdef : R = w • P + w • Q := by
    change baseChord P Q (1/2) = _
    rw [baseChord,show (1:ℝ)-(1/2)=1/2 by norm_num]
  have hR01 : R 0 1 = 0 := by
    rw [hRdef]
    simp [P,Q,halfPlaneMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,neg_div]
  have hR11 : R 1 1 = 2*w/y := by
    simp [hRdef,P,Q,halfPlaneMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have hR00 : R 0 0 = (x^2+y^2)*(R 1 1) := by
    rw [hR11]
    simp [hRdef,P,Q,halfPlaneMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have hdet := hR.2
  rw [Matrix.det_fin_two,hR01,zero_mul,sub_zero,hR00] at hdet
  have hpositive : 0 < R 1 1 := baseEntry_pos hR.1
  have hsqrt : (R 1 1)⁻¹ = Real.sqrt (x^2+y^2) := by
    apply (sq_eq_sq₀ (inv_nonneg.mpr hpositive.le) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), inv_pow]
    field_simp [hpositive.ne']
    nlinarith only [hdet]
  change R = _
  rw [axialBase_eq_halfPlane, show axisLog (x,y,0) = Real.log (Real.sqrt (x^2+y^2)) by
    exact (Real.log_sqrt (by positivity)).symm, Real.exp_log (Real.sqrt_pos.mpr (by positivity)),
    ← hsqrt]
  conv_lhs => rw [← MatrixPowerMeanCurvature.halfPlaneMatrix_coordinates hR.1 hR.2]
  simp [MatrixPowerMeanCurvature.halfPlaneCoordinates,hR01]

/-- In a closed normalized hull, any point retracts to the axis by joining its reflection. -/
theorem upperHull_reflect_axis {G : Set PositiveMatrix} {B C : Mat₂}
    (hG : chart 0 '' G = ({(1,0),(B,1),(C,1)} : Set Point))
    (hB : B.PosDef) (hC : C.PosDef) (hBd : B.det=1) (hCd : C.det=1)
    (hMirror : klein C = ((klein B).1,-(klein B).2))
    (hclosed : IsClosed (normalizedChartHull B C)) {p : Coord} (hp : p ∈ upperHull 0 G) :
    (axialBase (axisLog p),p.2.2) ∈ normalizedChartHull B C := by
  have hHull : closedChartHull 0 G = normalizedChartHull B C := by
    rw [closedChartHull,hG]
    exact hclosed.closure_eq
  have hP : toPoint p ∈ normalizedChartHull B C := hHull ▸ hp.2
  have hRef := reflected_mem_normalized_hull hB hC hBd hCd hMirror hP
  change (unitCongr mirrorFrame (halfPlaneMatrix p.1 p.2.1),p.2.2) ∈ _ at hRef
  rw [unitCongr_mirror_halfPlane] at hRef
  let half : I := ⟨1/2,by norm_num,by norm_num⟩
  have hh := hull_segmentClosed (chord 0) _ _ hP _ hRef half
  change (baseChord (halfPlaneMatrix p.1 p.2.1) (halfPlaneMatrix (-p.1) p.2.1) (1/2),
    heightChord 0 _ p.2.2 p.2.2 (1/2)) ∈ _ at hh
  rw [reflection_midpoint_base hp.1,heightChord_zero,
    show (1-(1/2:ℝ))*p.2.2+(1/2:ℝ)*p.2.2=p.2.2 by ring] at hh
  exact hh

/-- Cone hypotheses used by the signed short-chord exclusion at an axial lower contact. -/
theorem normalized_contact_cone {G : Set PositiveMatrix} {B C : Mat₂}
    (hG : chart 0 '' G = ({(1,0),(B,1),(C,1)} : Set Point))
    (hB : B.PosDef) (hC : C.PosDef) (hBd : B.det=1) (hCd : C.det=1)
    (hMirror : klein C = ((klein B).1,-(klein B).2))
    (hclosed : IsClosed (normalizedChartHull B C)) {L s m : ℝ} {f : ℝ → ℝ}
    (hs : s ∈ Ioo 0 L) (hdf : HasDerivWithinAt f m (Iio s) s)
    (hg : ∀ x ∈ Icc 0 L, (axialBase x, f x) ∈ normalizedChartHull B C)
    (hmin : ∀ x ∈ Icc 0 L, ∀ h, (axialBase x,h) ∈ normalizedChartHull B C → f x ≤ h)
    (hSup : ∀ x ∈ Icc 0 L, f s + m*(x-s) ≤ f x) :
    (∀ w ∈ tangentCone (upperHull 0 G) (0,Real.exp s,f s),
      0 ≤ characteristic ((0,Real.exp s,m) : Coord) w) ∧
    -((0,Real.exp s,m) : Coord) ∈ tangentCone (upperHull 0 G) (0,Real.exp s,f s) := by
  have hHull : closedChartHull 0 G = normalizedChartHull B C := by
    rw [closedChartHull,hG]
    exact hclosed.closure_eq
  constructor
  · apply characteristic_support_of_retract
    let p : Coord := (0,Real.exp s,f s)
    have hh : ContinuousAt axisLog p := by
      have hh : Continuous fun z : Coord => z.1^2+z.2.1^2 := by fun_prop
      exact (hh.continuousAt.log (by simp [p, Real.exp_ne_zero])).div_const _
    have hmem : ∀ᶠ z in 𝓝 p, axisLog z ∈ Ioo 0 L := by
      exact hh (isOpen_Ioo.mem_nhds (show axisLog p ∈ Ioo 0 L by rw [axisLog_axial]; exact hs))
    filter_upwards [hmem] with z hz hZ
    exact (hSup (axisLog z) (Ioo_subset_Icc_self hz)).trans
      (hmin (axisLog z) (Ioo_subset_Icc_self hz) _
        (upperHull_reflect_axis hG hB hC hBd hCd hMirror hclosed hZ))
  · apply backward_axial_mem_tangent hs hdf
    intro x hx
    refine ⟨Real.exp_pos _,?_⟩
    rw [hHull]
    change (halfPlaneMatrix 0 (Real.exp x),f x) ∈ _
    rw [← axialBase_eq_halfPlane]
    exact hg x hx

end
end KKM.HyperbolicProduct
