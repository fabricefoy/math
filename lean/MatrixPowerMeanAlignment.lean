import MatrixPowerMeanDescent

/-! The radial alignment of attained regular points of the lowest graph. -/

open Set Filter Matrix MeasureTheory
open scoped Topology unitInterval Matrix

namespace KKM.MatrixPowerMeanAlignment

noncomputable section

open MatrixPowerMean2 MatrixPowerMeanChord MatrixPowerMeanCurvature MatrixPowerMeanLocalChord
open MatrixPowerMeanArea MatrixPowerMeanKlein MatrixPowerMeanDescent
open MatrixPowerMeanLowerGraph TangentChord HullStageDescent

private abbrev J := Icc (0 : ℝ) 1

private def sheet (z : Plane) : Mat₂ := halfPlaneMatrix z.1 z.2

private theorem sheet_pos {z : Plane} (hy : 0 < z.2) : (sheet z).PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sheet,halfPlaneMatrix]
  · intro v hv
    have hf : dotProduct (star v) (sheet z *ᵥ v) =
        z.2*(v 0)^2+(z.1*v 0+v 1)^2/z.2 := by
      simp [sheet,halfPlaneMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      field_simp [hy.ne']
      ring
    rw [hf]
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        funext i
        fin_cases i <;> assumption
      simp [h, div_pos (sq_pos_of_ne_zero h1) hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos hy (sq_pos_of_ne_zero h))
        (div_nonneg (sq_nonneg _) hy.le)

private theorem diff_sheet_entry {z : Plane} (hy : z.2 ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun w : Plane => sheet w i j) z := by
  have hx : DifferentiableAt ℝ (Prod.fst : Plane → ℝ) z := differentiableAt_fst
  have hy' : DifferentiableAt ℝ (Prod.snd : Plane → ℝ) z := differentiableAt_snd
  fin_cases i <;> fin_cases j
  · simpa [sheet,halfPlaneMatrix,div_eq_mul_inv] using ((hx.pow 2).add (hy'.pow 2)).mul (hy'.inv hy)
  · simpa [sheet,halfPlaneMatrix,div_eq_mul_inv] using hx.mul (hy'.inv hy)
  · simpa [sheet,halfPlaneMatrix,div_eq_mul_inv] using hx.mul (hy'.inv hy)
  · simpa [sheet,halfPlaneMatrix,div_eq_mul_inv] using hy'.inv hy

private theorem diff_spatial_sheet {z : Plane} (hy : z.2 ≠ 0) :
    DifferentiableAt ℝ (spatial ∘ sheet) z := by
  simpa [spatial,Function.comp_def,div_eq_mul_inv] using (((diff_sheet_entry hy 0 0).sub (diff_sheet_entry hy 1 1)).mul_const ((2:ℝ)⁻¹)).prodMk
    (diff_sheet_entry hy 0 1)

private theorem diff_radial_sheet {z : Plane} (hy : z.2 ≠ 0) (V : Mat₂) :
    DifferentiableAt ℝ (radial V ∘ sheet) z := by
  simpa [radial,Function.comp_def,div_eq_mul_inv] using (((((diff_sheet_entry hy 1 1).const_mul (V 0 0)).add
    ((diff_sheet_entry hy 0 0).const_mul (V 1 1))).sub ((diff_sheet_entry hy 1 0).const_mul (V 0 1))).sub
    ((diff_sheet_entry hy 0 1).const_mul (V 1 0))).mul_const ((2:ℝ)⁻¹)

private theorem diff_halfPlane_matrixAt (z : Plane) :
    DifferentiableAt ℝ (halfPlaneCoordinates ∘ matrixAt) z := by
  have hd i j : DifferentiableAt ℝ (fun x => matrixAt x i j) z := by
    have h : DifferentiableAt ℝ (fun x : Plane => 1+x.1^2+x.2^2) z := by fun_prop
    have ht := h.sqrt (by positivity)
    fin_cases i <;> fin_cases j
    · exact ht.add differentiableAt_fst
    · exact differentiableAt_snd
    · exact differentiableAt_snd
    · exact ht.sub differentiableAt_fst
  have hne : matrixAt z 1 1 ≠ 0 := (baseEntry_pos (matrixAt_posDef z)).ne'
  simpa [halfPlaneCoordinates,Function.comp_def,div_eq_mul_inv] using ((hd 0 1).mul ((hd 1 1).inv hne)).prodMk ((hd 1 1).inv hne)

private theorem mapCone {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F)
    {P : Set E} {Q : Set F} (hD : MapsTo D P Q) (z : E) :
    MapsTo D (tangentCone P z) (tangentCone Q (D z)) := by
  have h : MapsTo D (arcVelocities P z) (arcVelocities Q (D z)) := by
    rintro v ⟨γ,hγ,hd,hmem⟩
    exact ⟨D ∘ γ,congrArg D hγ,D.hasFDerivAt.comp_hasDerivAt 0 hd,hmem.mono fun _ ht => hD ht⟩
  exact h.closure D.continuous

private def assoc : Coord ≃L[ℝ] (Plane × ℝ) :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.toContinuousLinearEquiv

private def graphFunctional (F : Plane →L[ℝ] ℝ) : Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Plane ℝ-F.comp (ContinuousLinearMap.fst ℝ Plane ℝ)).comp
    assoc.toContinuousLinearMap

@[simp] private theorem graphFunctional_apply (F : Plane →L[ℝ] ℝ) (w : Coord) :
    graphFunctional F w = w.2.2-F (w.1,w.2.1) := rfl

private theorem graph_cone {s : ℝ} {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    (hs : |s| ≤ 1) {U : Set Plane} (hU : IsOpen U) {z : Plane} (hz : z ∈ U)
    (hD : ∀ x ∈ U, sheet x ∈ Prod.fst '' closedChartHull s G)
    {F : Plane →L[ℝ] ℝ} (hF : HasFDerivAt (lowest (closedChartHull s G) ∘ sheet) F z) :
    let h := lowest (closedChartHull s G) (sheet z)
    let p : Coord := (z.1,z.2,h)
    (∀ w ∈ tangentCone (upperHull s G) p, 0 ≤ graphFunctional F w) ∧
    ∀ w, graphFunctional F w = 0 → w ∈ tangentCone (upperHull s G) p := by
  dsimp only
  let Q := closedChartHull s G
  let p : Coord := (z.1,z.2,lowest Q (sheet z))
  let R : Set (Plane × ℝ) := {w | (sheet w.1,w.2) ∈ Q}
  obtain ⟨m,M,hm,hK,hseg,hbounds,_⟩ := closedChartHull_lower_graph hG hne hs
  obtain ⟨hIn,hWall⟩ := lowest_graph_support hK sheet hU hz hD hF.differentiableAt
  rw [hF.fderiv] at hIn hWall
  have hmap : MapsTo assoc.toContinuousLinearMap (upperHull s G) R :=
    fun w hw => hw.2
  have hmap' : MapsTo assoc.symm.toContinuousLinearMap R (upperHull s G) := by
    intro w hw
    have h := baseEntry_pos (positive_baseTrap (hbounds _ hw).1)
    refine ⟨?_,hw⟩
    change 0 < (sheet w.1) 1 1 at h
    simpa [sheet,halfPlaneMatrix,div_eq_mul_inv] using h
  constructor
  · intro w hw
    exact hIn _ (mapCone assoc.toContinuousLinearMap hmap p hw)
  · intro w hW
    have he : w.2.2 = F (w.1,w.2.1) := sub_eq_zero.mp hW
    have hm := mapCone assoc.symm.toContinuousLinearMap hmap' (assoc p) (hWall (w.1,w.2.1))
    have hp : assoc.symm.toContinuousLinearMap (assoc p) = p := assoc.symm_apply_apply p
    rw [hp] at hm
    change (w.1,w.2.1,F (w.1,w.2.1)) ∈ tangentCone (upperHull s G) p at hm
    exact (show (w.1,w.2.1,F (w.1,w.2.1)) = w from Prod.ext rfl (Prod.ext rfl he.symm)) ▸ hm

private theorem radial_gradient_from_chord {s : ℝ} {r : ℝ → Coord × Coord} (hr : Solves s r)
    {V : Point} {z : Plane} {T : Coord} (hk : 0 < (T.2.2))
    (hT : T.1^2+T.2.1^2 ≠ 0) {k : ℝ} (hk' : 0 < k) (hy : 0 < z.2)
    (hp : ((r 0).1.1,(r 0).1.2.1) = z) (hv : (r 0).2 = k • T)
    (hch : ∀ t : I, toPoint (r t).1 = chord s (toPoint (r 0).1) V t)
    {F : Plane →L[ℝ] ℝ} (hF : graphFunctional F = characteristicCLM T) :
    ∃ a : ℝ, 0 < a ∧ F = (-a) • fderiv ℝ (radial V.1 ∘ sheet) z := by
  have hx : (r 0).1.1 = z.1 := congrArg (fun w : Plane => w.1) hp
  have hy' : (r 0).1.2.1 = z.2 := congrArg (fun w : Plane => w.2) hp
  obtain ⟨B,hB,hDer⟩ := radial_line_derivative hr hch (hy' ▸ hy)
  let S := T.1^2+T.2.1^2
  have hS : 0 < S := lt_of_le_of_ne (by dsimp [S]; positivity) hT.symm
  let a := T.2.2*B*z.2^2/(S*k)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,ha,?_⟩
  apply ContinuousLinearMap.ext
  rintro ⟨v,w⟩
  have hd := (diff_radial_sheet hy.ne' V.1).hasFDerivAt
  let f := fun t : ℝ => (z.1+t*v,z.2+t*w)
  have hf : HasDerivAt f (v,w) 0 := by
    simpa [f] using (((hasDerivAt_id (0:ℝ)).mul_const v).const_add z.1).prodMk
      (((hasDerivAt_id (0:ℝ)).mul_const w).const_add z.2)
  have hf0 : f 0 = z := by simp [f]
  have h := (hf0.symm ▸ hd : HasFDerivAt (radial V.1 ∘ sheet)
    (fderiv ℝ (radial V.1 ∘ sheet) z) (f 0)).comp_hasDerivAt 0 hf
  have hh := hDer v w
  rw [hx,hy',hv] at hh
  have hval : fderiv ℝ (radial V.1 ∘ sheet) z (v,w) =
      -((k*T.1)*v+(k*T.2.1)*w)/(B*z.2^2) := by
    have hh' : HasDerivAt ((radial V.1 ∘ sheet) ∘ f)
        (-((k*T.1)*v+(k*T.2.1)*w)/(B*z.2^2)) 0 := hh
    exact h.deriv.symm.trans hh'.deriv
  have hF' := congrArg (fun L : Coord →L[ℝ] ℝ => L (v,w,0)) hF
  have hfVal : F (v,w) = T.2.2*((T.1*v+T.2.1*w)/S) := by
    have he : 0-F (v,w) = 0 - T.2.2*((T.1*v+T.2.1*w)/S) := by simpa [graphFunctional_apply,characteristic,S] using hF'
    linarith
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,hval,hfVal]
  dsimp [a]
  field_simp [hS.ne',hk'.ne',hB.ne',hy.ne']
  ring

private theorem reverse_path_mem {Q : Set Coord} {q : ℝ → Coord × Coord}
    (hpath : ∀ t ∈ J, (q t).1 ∈ Q) : ∀ t ∈ J, (shifted q 1 (-1) t).1 ∈ Q := by
  intro t ht
  simpa [shifted] using hpath (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩

/-- Choose the rising sign at a regular contact, then follow the original
geodesic to a generator. The selected terminal lift fixes the radial
differential with its strictly negative sign. -/
theorem regular_contact_radial_halfPlane {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {q : ℝ → Coord × Coord} (hq : Solves s q) (hy : ∀ t, 0 < (q t).1.2.1)
    (hpath : ∀ t ∈ J, (q t).1 ∈ upperHull s G)
    (h0 : toPoint (q 0).1 ∈ hull (chord s) (chart s '' G))
    (h1 : toPoint (q 1).1 ∈ hull (chord s) (chart s '' G))
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hT : (q x).2 ≠ 0)
    {F : Plane →L[ℝ] ℝ} (hF : F ≠ 0)
    (hIn : ∀ w ∈ tangentCone (upperHull s G) (q x).1, 0 ≤ graphFunctional F w)
    (hWall : ∀ w, graphFunctional F w = 0 → w ∈ tangentCone (upperHull s G) (q x).1) :
    ∃ V ∈ chart s '' G, ∃ a : ℝ, 0 < a ∧
      F = (-a) • fderiv ℝ (radial V.1 ∘ sheet) ((q x).1.1,(q x).1.2.1) := by
  obtain ⟨hc,hS⟩ := characteristic_of_graph_support hs hG hne hq hpath hx hT
    (graphFunctional F) (by simp) hIn hWall
  have hNon := horizontal_ne_zero_everywhere hq hy hS
  have hA : (q x).2.2.2 ≠ 0 := by
    intro he
    apply hF
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    have h := congrArg (fun L : Coord →L[ℝ] ℝ => L (v,w,0)) hc
    simpa [characteristic,he] using h
  have hgo {g : ℝ → Coord × Coord} (hg : Solves s g) (hgy : ∀ t, 0 < (g t).1.2.1)
      (hgpath : ∀ t ∈ J, (g t).1 ∈ upperHull s G)
      (hg1 : toPoint (g 1).1 ∈ hull (chord s) (chart s '' G))
      (hgs : ∀ t, (g t).2.1^2+(g t).2.2.1^2 ≠ 0)
      {y : ℝ} (hy' : y ∈ Ioo 0 1) (hyx : (g y).1 = (q x).1)
      (ha : 0 < (g y).2.2.2) (hChar : graphFunctional F = characteristicCLM (g y).2) :
      ∃ V ∈ chart s '' G, ∃ a : ℝ, 0 < a ∧
        F = (-a) • fderiv ℝ (radial V.1 ∘ sheet) ((q x).1.1,(q x).1.2.1) := by
    have hSup : Supported (upperHull s G) (g y) := by
      intro w hw
      rw [← characteristicCLM_apply,← hChar]
      exact hIn _ (hyx ▸ hw)
    obtain ⟨V,hV,k,hk,r,hr,hp,hv,hch⟩ :=
      generator_chord_from_rising_contact hs hG hne hg hgy hgs hgpath hg1 hy' ha hSup
    have hxy : ((r 0).1.1,(r 0).1.2.1) = ((q x).1.1,(q x).1.2.1) := by rw [hp,hyx]
    have hch' (t : I) : toPoint (r t).1 = chord s (toPoint (r 0).1) V t := by
      simpa only [hp] using hch t
    exact ⟨V,hV, radial_gradient_from_chord hr ha (hgs y) hk (hy x) hxy hv hch' hChar⟩
  rcases lt_or_gt_of_ne hA with ha | ha
  · let g := shifted q 1 (-1)
    have hc' : (g (1-x)).1 = (q x).1 := by
      have eq : 1+(-1)*(1-x) = x := by ring
      simp only [g,shifted,eq]
    have hv' : (g (1-x)).2 = -(q x).2 := by
      have eq : 1+(-1)*(1-x) = x := by ring
      simp only [g,shifted,eq,neg_one_smul]
    have h0' : toPoint (g 1).1 ∈ hull (chord s) (chart s '' G) := by simpa [g,shifted] using h0
    have hn (t : ℝ) : (g t).2.1^2+(g t).2.2.1^2 ≠ 0 := by
      simpa [g,shifted] using hNon (1-t)
    have hp : 0 < (g (1-x)).2.2.2 := by simpa [hv'] using neg_pos.mpr ha
    have hL : graphFunctional F = characteristicCLM (g (1-x)).2 := by
      rw [hc]
      apply ContinuousLinearMap.ext
      intro w
      simp only [characteristicCLM_apply,hv',← neg_one_smul ℝ (q x).2]
      rw [characteristic_smul (by norm_num)]
    exact hgo (solves_shifted hq 1 (-1)) (fun t => hy _) (reverse_path_mem hpath)
      h0' hn ⟨by linarith [hx.2],by linarith [hx.1]⟩ hc' hp hL
  · exact hgo hq hy hpath h1 hNon hx rfl ha hc


private theorem nontrivial_chord {s : ℝ} (hs : |s| ≤ 1) {Y : Point}
    (hY : Y ∈ hull (chord s) (chart s '' generators))
    (hgen : Y ∉ chart s '' generators) :
    ∃ A ∈ hull (chord s) (chart s '' generators), ∃ B ∈ hull (chord s) (chart s '' generators),
      A ≠ B ∧ ∃ x : I, (x:ℝ) ∈ Ioo 0 1 ∧ chord s A B x = Y := by
  obtain ⟨m,M,hm,hQ,hseg,hbounds,_⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
  obtain ⟨n,hn⟩ := mem_iUnion.mp hY
  induction n with
  | zero => exact (hgen hn).elim
  | succ n ih =>
    by_cases hold : Y ∈ stage (chord s) (chart s '' generators) n
    · exact ih hold
    · obtain ⟨A,hA,B,hB,x,hx,hy,he⟩ := openChord_of_mem_succ (chord s) (chart s '' generators)
        (chord_left s) (chord_right s) hn hold
      have hA' : A ∈ hull (chord s) (chart s '' generators) := mem_iUnion.mpr ⟨n,hA⟩
      refine ⟨A,hA',B,mem_iUnion.mpr ⟨n,hB⟩,?_,x,⟨hx,hy⟩,he⟩
      intro h
      subst B
      rw [chord_self s A (det_baseTrap (hbounds A (subset_closure hA')).1)] at he
      exact hold (he ▸ hA)

private theorem nonGen_of_triangle {s : ℝ} {z : Plane} (hz : klein (matrixAt z) ∈ triangle)
    (h : ℝ) : (matrixAt z,h) ∉ chart s '' generators := by
  rintro ⟨A,hA,hEq⟩
  have he : klein (chart s A).1 = klein (matrixAt z) := congrArg (klein ∘ Prod.fst) hEq
  have hk := he.symm ▸ hz
  have hg := klein_generators s
  change A ∈ ({generatorA,generatorB,generatorC} : Set PositiveMatrix) at hA
  simp only [mem_insert_iff,mem_singleton_iff] at hA
  rcases hA with rfl | rfl | rfl
  · rw [hg.1] at hk
    exact (lt_irrefl (0:ℝ)) hk.1
  · rw [hg.2.1] at hk
    exact (lt_irrefl (0:ℝ)) hk.2.1
  · rw [hg.2.2] at hk
    exact (lt_irrefl (0:ℝ)) hk.1

private theorem negativeMultiple_of_scalar {F R : Covector} (hF : F ≠ 0)
    {a : ℝ} (ha : 0 < a) (he : F = (-a) • R) :
    negativeMultiple F R := by
  have hR : R ≠ 0 := fun h => hF (by simp [he,h])
  have step (w : Plane) (hw : R w ≠ 0) : F w / R w = -a := by
    rw [he,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hw]
  by_cases h : R (1,0) = 0
  · right
    have h' : R (0,1) ≠ 0 := by
      intro h'
      apply hR
      apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      have he : ((x,y) : Plane) = x • ((1,0) : Plane)+y • ((0,1) : Plane) := by
        simp [smul_eq_mul]
      rw [he,map_add,map_smul,map_smul,h,h']
      simp
    refine ⟨h',?_,?_⟩ <;> rw [step _ h']
    · exact neg_neg_of_pos ha
    · exact he
  · left
    refine ⟨h,?_,?_⟩ <;> rw [step _ h]
    · exact neg_neg_of_pos ha
    · exact he

/-- Every attained regular contact in the open triangle has gradient
strictly toward an original normalized generator. -/
theorem attained_regular_contact_radial {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {z : Plane}
    (hz : klein (matrixAt z) ∈ triangle) :
    let Q := closedChartHull s generators
    let g := lowest Q ∘ matrixAt
    DifferentiableAt ℝ g z → fderiv ℝ g z ≠ 0 →
      (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators) →
      ∃ A : {A : PositiveMatrix // A ∈ generators},
        negativeMultiple (fderiv ℝ g z)
          (fderiv ℝ (fun w => radial (chart s A.1).1 (matrixAt w)) z) := by
  dsimp only
  intro hg hg0 hY
  let Q := closedChartHull s generators
  let g := lowest Q ∘ matrixAt
  let Y : Point := (matrixAt z,g z)
  let H := halfPlaneCoordinates ∘ matrixAt
  let Fsp := spatial ∘ sheet
  let v := H z
  have hy : 0 < v.2 := inv_pos.mpr (baseEntry_pos (matrixAt_posDef z))
  have hSheet (w : Plane) : sheet (H w) = matrixAt w :=
    halfPlaneMatrix_coordinates (matrixAt_posDef w) (matrixAt_det w)
  have hFsp : Fsp v = z := by
    change spatial (sheet (H z)) = z
    rw [hSheet,spatial_matrixAt]
  have hDf : HasFDerivAt g (fderiv ℝ g z) (Fsp v) := by rw [hFsp]; exact hg.hasFDerivAt
  let F := (fderiv ℝ g z).comp (fderiv ℝ Fsp v)
  have hD := hDf.comp v (diff_spatial_sheet hy.ne').hasFDerivAt
  have hLocal : (lowest Q ∘ sheet) =ᶠ[𝓝 v] g ∘ Fsp := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with w hw
    have hpos : 0 < w.2 := hw
    change lowest Q (sheet w) = lowest Q (matrixAt (spatial (sheet w)))
    rw [matrixAt_spatial (sheet_pos hpos) (halfPlaneMatrix_det _ hpos.ne')]
  have hDF : HasFDerivAt (lowest Q ∘ sheet) F v := hD.congr_of_eventuallyEq hLocal
  have hH := (diff_halfPlane_matrixAt z).hasFDerivAt
  have hgEq : (lowest Q ∘ sheet) ∘ H = g :=
    funext fun w => congrArg (lowest Q) (hSheet w)
  have hG : HasFDerivAt g (F.comp (fderiv ℝ H z)) z := by
    rw [← hgEq]
    exact hDF.comp z hH
  have hFne : F ≠ 0 := by
    intro h
    exact hg0 (by rw [hG.fderiv,h,ContinuousLinearMap.zero_comp])
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  let U := {w : Plane | 0 < w.2} ∩ (klein ∘ sheet) ⁻¹' triangle
  have hU : IsOpen U := by
    apply ContinuousOn.isOpen_inter_preimage _ (isOpen_lt continuous_const continuous_snd) isOpen_triangle
    intro w hw
    have hp : 0 < w.2 := hw
    have hs0 : ContinuousAt Fsp w := (diff_spatial_sheet hp.ne').continuousAt
    have htrace : ContinuousAt (traceHalf ∘ sheet) w :=
      (((diff_sheet_entry hp.ne' 0 0).add (diff_sheet_entry hp.ne' 1 1)).mul_const ((2:ℝ)⁻¹)).continuousAt
    have htr : traceHalf (sheet w) ≠ 0 :=
      (zero_lt_one.trans_le (traceHalf_ge_one (sheet_pos hp) (halfPlaneMatrix_det _ hp.ne'))).ne'
    exact ((htrace.inv₀ htr).smul hs0).continuousWithinAt
  have hv : v ∈ U := by
    refine ⟨hy,?_⟩
    change klein (sheet (H z)) ∈ triangle
    rwa [hSheet]
  have hbase (w : Plane) (hw : w ∈ U) : sheet w ∈ Prod.fst '' Q := by
    obtain ⟨P,hP,he⟩ := triangle_subset hs' hw.2
    have hPD := projected_sheet hs' hP
    have hpos : 0 < w.2 := hw.1
    have heq := klein_injective_sheet hPD.1 (sheet_pos hpos) hPD.2 (halfPlaneMatrix_det _ hpos.ne') he
    exact heq ▸ hP
  have hSupport := graph_cone generators_finite generators_nonempty hs' hU hv hbase hDF
  obtain ⟨A,hA,B,hB,hAB,x,hx,hch⟩ := nontrivial_chord hs' hY (nonGen_of_triangle hz (g z))
  rw [← chart_hull s generators] at hA hB
  obtain ⟨A',hA',rfl⟩ := hA
  obtain ⟨B',hB',rfl⟩ := hB
  obtain ⟨q,hq,hqy,hqch⟩ := exists_matrixChord_phase s A' B'
  have hq0 := (hqch ⟨0,le_rfl,zero_le_one⟩).trans (chord_left s _ _)
  have hq1 := (hqch ⟨1,zero_le_one,le_rfl⟩).trans (chord_right s _ _)
  have hA : chart s A' ∈ hull (chord s) (chart s '' generators) := chart_hull s generators ▸ ⟨A',hA',rfl⟩
  have hB : chart s B' ∈ hull (chord s) (chart s '' generators) := chart_hull s generators ▸ ⟨B',hB',rfl⟩
  have hpath (t : ℝ) (ht : t ∈ J) : (q t).1 ∈ upperHull s generators := by
    refine ⟨hqy t,?_⟩
    rw [hqch ⟨t,ht⟩]
    exact subset_closure (hull_segmentClosed _ _ _ hA _ hB ⟨t,ht⟩)
  have he : toPoint (q x).1 = Y := (hqch x).trans hch
  have hpos : (q x).1 = (v.1,v.2,lowest Q (sheet v)) := by
    have hp := congrArg fromPoint he
    rw [fromPoint_toPoint (hqy x).ne'] at hp
    change (q x).1 = (v.1,v.2,lowest Q (matrixAt z)) at hp
    change (q x).1 = (v.1,v.2,lowest Q (sheet (H z)))
    rwa [hSheet]
  have hVel := velocity_ne_zero_of_pos_ne hq hqy (a := 0) (b := 1)
    (fun h => hAB (hq0.symm.trans ((congrArg toPoint h).trans hq1))) x
  obtain ⟨V,hV,a,ha,hAlign⟩ := regular_contact_radial_halfPlane hs generators_finite generators_nonempty
    hq hqy hpath (hq0.symm ▸ hA) (hq1.symm ▸ hB) hx hVel hFne
    (by rw [hpos]; exact hSupport.1) (by rw [hpos]; exact hSupport.2)
  have hr := (diff_radial_sheet hy.ne' V.1).hasFDerivAt.comp z hH
  have hr' : HasFDerivAt (fun w => radial V.1 (matrixAt w))
      ((fderiv ℝ (radial V.1 ∘ sheet) v).comp (fderiv ℝ H z)) z := by
    have he : (radial V.1 ∘ sheet) ∘ H = fun w => radial V.1 (matrixAt w) :=
      funext fun w => congrArg (radial V.1) (hSheet w)
    rw [← he]
    exact hr
  have hEq : fderiv ℝ g z = (-a) • fderiv ℝ (fun w => radial V.1 (matrixAt w)) z := by
    rw [hG.fderiv,hr'.fderiv]
    have hAlign' : F = (-a) • fderiv ℝ (radial V.1 ∘ sheet) v := by
      simpa only [hpos,Prod.fst,Prod.snd,Prod.eta] using hAlign
    rw [hAlign',ContinuousLinearMap.smul_comp]
  obtain ⟨A,hA,rfl⟩ := hV
  exact ⟨⟨A,hA⟩,negativeMultiple_of_scalar hg0 ha hEq⟩

/-- On an open patch of the fixed lower graph, the regular contacts have
positive planar area and the attained regular contacts have zero area. -/
theorem fixed_regular_contact_area {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    let g := lowest (closedChartHull s generators) ∘ matrixAt
    ∃ U : Set Plane, IsOpen U ∧
      0 < volume {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0} ∧
      volume {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0 ∧
        (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators)} = 0 := by
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  obtain ⟨U,_,hU,hne,hTri,hD,hLip,A,hA,hgap⟩ := fixed_lipschitz_patch hs'
  exact ⟨U,hU,fixed_regular_contact_area_of_radial_alignment hs' hU hne
    hD hLip ⟨A,hA,hgap⟩ (fun z hz => attained_regular_contact_radial hs (hTri z hz))⟩

/-- The fixed three integer matrices have a nonclosed ordinary power-mean
hull at every interior power, including the logarithmic branch. -/
theorem fixed_matrix_power_mean_hull_nonclosed {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ¬ IsClosed (matrixHull s generators) := by
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  obtain ⟨P,hP,hOmit⟩ := fixed_unattained_lowest_of_alignment hs'
    (fun _ hz => attained_regular_contact_radial hs hz)
  exact matrix_hull_nonclosed_of_omitted_lowest generators_finite generators_nonempty hs' hP hOmit


/-- Appendix L, including compact closure contained in the positive cone. -/
theorem fixed_matrix_power_mean_hull {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ¬ IsClosed (matrixHull s generators) ∧ IsCompact (closure (matrixHull s generators)) ∧
      ∀ P ∈ closure (matrixHull s generators), P.PosDef :=
  ⟨fixed_matrix_power_mean_hull_nonclosed hs,
    (compact_matrixHull_closure generators_finite generators_nonempty
      (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)).1,
    (compact_matrixHull_closure generators_finite generators_nonempty
      (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)).2.1⟩


end
end KKM.MatrixPowerMeanAlignment

#print axioms KKM.MatrixPowerMeanAlignment.attained_regular_contact_radial
#print axioms KKM.MatrixPowerMeanAlignment.fixed_matrix_power_mean_hull_nonclosed

#print axioms KKM.MatrixPowerMeanAlignment.fixed_matrix_power_mean_hull

#print axioms KKM.MatrixPowerMeanAlignment.fixed_regular_contact_area
