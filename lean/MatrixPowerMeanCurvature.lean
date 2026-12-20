import MatrixPowerMeanJoin

/-! The coordinate connection of the matrix power-mean height model and
its Jacobi operator in the orthonormal horizontal splitting. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.MatrixPowerMeanCurvature

noncomputable section

open ShortGeodesicChart CovariantJacobi TangentChord MatrixPowerMeanJoin

abbrev Coord := ℝ × ℝ × ℝ
abbrev Base := EuclideanSpace ℝ (Fin 2)

private def X : Coord →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def Y : Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def H : Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def atom (f g : Coord →L[ℝ] ℝ) (e : Coord) : Coord →L[ℝ] Coord →L[ℝ] Coord :=
  (ContinuousLinearMap.smulRightL ℝ Coord Coord g).comp (f.smulRight e)

private theorem atom_apply (f g : Coord →L[ℝ] ℝ) (e u v : Coord) :
    atom f g e u v = (f u * g v) • e := by
  change g v • (f u • e) = _
  rw [smul_smul, mul_comm]

private def horizontal : Coord →L[ℝ] Coord →L[ℝ] Coord :=
  -atom X Y (1,0,0) - atom Y X (1,0,0) + atom X X (0,1,0) - atom Y Y (0,1,0)

private def vertical : Coord →L[ℝ] Coord →L[ℝ] Coord :=
  atom X X (0,0,1) + atom Y Y (0,0,1)

/-- The upper half-plane base symbols and the height term
`-c h g_H` of the affine connection. -/
def symbols (c : ℝ) : Symbols Coord := fun p =>
  (Y p)⁻¹ • horizontal - (c * H p * (Y p)⁻¹ * (Y p)⁻¹) • vertical

private theorem horizontal_apply (u v : Coord) :
    horizontal u v = (-(u.1*v.2.1+u.2.1*v.1),u.1*v.1-u.2.1*v.2.1,0) := by
  simp only [horizontal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, atom_apply]
  simp [X, Y, Prod.smul_mk, smul_eq_mul]
  ring

private theorem vertical_apply (u v : Coord) :
    vertical u v = (0,0,u.1*v.1+u.2.1*v.2.1) := by
  simp [vertical, atom_apply, X, Y, Prod.smul_mk, smul_eq_mul]

theorem symbols_apply (c : ℝ) (p u v : Coord) :
    symbols c p u v =
      (-(u.1*v.2.1+u.2.1*v.1)/p.2.1,
        (u.1*v.1-u.2.1*v.2.1)/p.2.1,
        -c*p.2.2*(u.1*v.1+u.2.1*v.2.1)/p.2.1^2) := by
  simp [symbols, horizontal_apply, vertical_apply, Y, H, Prod.smul_mk, smul_eq_mul]
  ring_nf
  simp

theorem symbols_symm (c : ℝ) (p u v : Coord) : symbols c p u v = symbols c p v u := by
  simp only [symbols_apply, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem symbols_contDiffAt (c : ℝ) {p : Coord} (hy : p.2.1 ≠ 0) :
    ContDiffAt ℝ 2 (symbols c) p := by
  have hY : ContDiffAt ℝ 2 (fun q : Coord => (Y q)⁻¹) p := Y.contDiff.contDiffAt.inv hy
  have hH : ContDiffAt ℝ 2 H p := H.contDiff.contDiffAt
  exact (hY.smul contDiffAt_const).sub
    ((((contDiffAt_const.mul hH).mul hY).mul hY).smul contDiffAt_const)

private theorem fderiv_symbols_apply (c : ℝ) (p d u v : Coord) (hy : p.2.1 ≠ 0) :
    fderiv ℝ (symbols c) p d u v =
      ((u.1*v.2.1+u.2.1*v.1)*d.2.1/p.2.1^2,
        -(u.1*v.1-u.2.1*v.2.1)*d.2.1/p.2.1^2,
        (-c*d.2.2/p.2.1^2+2*c*p.2.2*d.2.1/p.2.1^3)*(u.1*v.1+u.2.1*v.2.1)) := by
  have hi := (hasFDerivAt_inv (x := Y p) hy).comp p Y.hasFDerivAt
  have hh := ((H.hasFDerivAt.const_mul c).mul hi).mul hi
  have hΓ := (hi.smul_const horizontal).sub (hh.smul_const vertical)
  have he : fderiv ℝ (symbols c) p = _ := hΓ.fderiv
  rw [he]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, horizontal_apply,
    vertical_apply, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Y, H,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.one_apply,
    Function.comp_apply, one_div, Prod.mk.injEq]
  exact ⟨by ring, by ring, by field_simp [hy]; ring⟩

theorem curvature_components (c : ℝ) (p u w : Coord) (hy : p.2.1 ≠ 0) :
    let A := (u.1^2+u.2.1^2)/p.2.1^2
    let D := (u.1*w.1+u.2.1*w.2.1)/p.2.1^2
    ParallelJacobi.curvatureOperator (symbols c) p u w =
      (-A*w.1+D*u.1,-A*w.2.1+D*u.2.1,-c*(A*w.2.2-u.2.2*D)) := by
  simp only [ParallelJacobi.curvatureOperator_apply, curvature,
    fderiv_symbols_apply c p _ _ _ hy, symbols_apply, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by field_simp [hy]; ring, by field_simp [hy]; ring, by field_simp [hy]; ring⟩

/-- Change from coordinate velocities to the horizontal orthonormal
frame and the unchanged height velocity. -/
def frame (p : Coord) (hy : p.2.1 ≠ 0) : Coord ≃L[ℝ] (Base × ℝ) :=
  (show Coord ≃ₗ[ℝ] (Base × ℝ) from
    { toFun := fun u => (!₂[u.1/p.2.1,u.2.1/p.2.1],u.2.2)
      invFun := fun U => (U.1 0*p.2.1,U.1 1*p.2.1,U.2)
      left_inv := fun u => by simp [div_mul_cancel₀, hy]
      right_inv := fun U => by
        apply Prod.ext
        · ext i
          fin_cases i <;> simp [hy]
        · rfl
      map_add' := fun u v => by
        apply Prod.ext
        · ext i
          fin_cases i <;> simp [div_add_div_same]
        · rfl
      map_smul' := fun k u => by
        apply Prod.ext
        · ext i
          fin_cases i <;> simp [mul_div_assoc, smul_eq_mul]
        · rfl }).toContinuousLinearEquiv

private theorem frame_apply (p : Coord) (hy : p.2.1 ≠ 0) (u : Coord) :
    frame p hy u = (!₂[u.1/p.2.1,u.2.1/p.2.1],u.2.2) := rfl

theorem frame_inner (p : Coord) (hy : p.2.1 ≠ 0) (u w : Coord) :
    ⟪(frame p hy u).1,(frame p hy w).1⟫_ℝ =
      (u.1*w.1+u.2.1*w.2.1)/p.2.1^2 := by
  rw [frame_apply, frame_apply, EuclideanSpace.inner_piLp_equiv_symm]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply, star_trivial]
  field_simp [hy]
  ring

/-- The Jacobi operator is computed from the differentiated connection,
with the same convention as the signed tangent-cone theorem. -/
theorem jacobi_in_frame (c : ℝ) (p u w : Coord) (hy : p.2.1 ≠ 0) :
    frame p hy (ParallelJacobi.curvatureOperator (symbols c) p u w) =
      jacobi c (frame p hy u) (frame p hy w) := by
  have hn : ‖(frame p hy u).1‖^2 = (u.1^2+u.2.1^2)/p.2.1^2 := by
    rw [← real_inner_self_eq_norm_sq, frame_inner]
    simp [pow_two]
  unfold jacobi
  rw [hn, frame_inner, curvature_components c p u w hy]
  simp only [frame_apply]
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [add_div, mul_div_assoc, smul_eq_mul]
  · rfl


section MatrixCoordinates

open Matrix MatrixPowerMean2

/-- The determinant-one matrix with upper half-plane coordinates `(x,y)`. -/
def halfPlaneMatrix (x y : ℝ) : Mat₂ :=
  !![(x^2+y^2)/y, x/y; x/y, y⁻¹]

/-- The inverse coordinates on the positive determinant-one sheet. -/
def halfPlaneCoordinates (P : Mat₂) : ℝ × ℝ := (P 0 1 / P 1 1, (P 1 1)⁻¹)

theorem halfPlaneMatrix_det (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (halfPlaneMatrix x y).det = 1 := by
  simp only [Matrix.det_fin_two, halfPlaneMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply]
  field_simp [hy]
  ring

theorem halfPlaneCoordinates_matrix (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    halfPlaneCoordinates (halfPlaneMatrix x y) = (x,y) := by
  simp [halfPlaneCoordinates, halfPlaneMatrix, div_mul_cancel₀, hy, div_eq_mul_inv]

theorem halfPlaneMatrix_coordinates {P : Mat₂} (hP : P.PosDef) (hd : P.det = 1) :
    halfPlaneMatrix (halfPlaneCoordinates P).1 (halfPlaneCoordinates P).2 = P := by
  have hs : P 1 0 = P 0 1 := by
    simpa using (congrArg (fun M : Mat₂ => M 0 1) hP.isHermitian.eq)
  rw [Matrix.det_fin_two, hs] at hd
  have hb : P 1 1 ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at hd
    nlinarith [sq_nonneg (P 0 1)]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [halfPlaneCoordinates, halfPlaneMatrix, Matrix.of_apply, Matrix.cons_val_zero]
    field_simp [hb]
    linear_combination -(P 1 1) * hd
  · simp [halfPlaneCoordinates, halfPlaneMatrix, hb, div_eq_mul_inv]
  · simp [halfPlaneCoordinates, halfPlaneMatrix, hb, hs, div_eq_mul_inv]
  · simp [halfPlaneCoordinates, halfPlaneMatrix]

/-- Determinant polarization yields the upper half-plane distance pairing
with the same scale as the checked matrix longitude. -/
theorem halfPlaneMatrix_pairing (x u : ℝ) {y v : ℝ} (hy : y ≠ 0) (hv : v ≠ 0) :
    ((halfPlaneMatrix x y + halfPlaneMatrix u v).det - 2)/2 =
      1 + ((x-u)^2+(y-v)^2)/(2*y*v) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, halfPlaneMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy,hv]
  ring

/-- The determinant quadratic form on differential matrices gives the
upper half-plane metric in these coordinates. -/
theorem halfPlaneMatrix_tangent_norm (x y a b : ℝ) (hy : y ≠ 0) :
    -(!![(2*x*a+2*y*b)/y-(x^2+y^2)*b/y^2, a/y-x*b/y^2;
         a/y-x*b/y^2, -b/y^2] : Mat₂).det = (a^2+b^2)/y^2 := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy]
  ring


private def expPair (a b t : ℝ) : ℝ := a*Real.exp t+b*Real.exp (-t)

private theorem expPair_deriv (a b t : ℝ) :
    HasDerivAt (expPair a b) (expPair a (-b) t) t := by
  convert ((((hasDerivAt_id t).exp).const_mul a).add
    ((((hasDerivAt_id t).neg).exp).const_mul b)) using 1; simp [expPair, id_eq]

private theorem expPair_wronskian (a₀ a₁ b₀ b₁ t : ℝ) :
    expPair a₀ (-a₁) t * expPair b₀ b₁ t - expPair a₀ a₁ t * expPair b₀ (-b₁) t =
      2*(a₀*b₁-a₁*b₀) := by
  have he : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold expPair
  linear_combination 2*(a₀*b₁-a₁*b₀)*he

private theorem expPair_speed (b₀ b₁ t : ℝ) :
    expPair b₀ b₁ t ^ 2 - expPair b₀ (-b₁) t ^ 2 = 4*b₀*b₁ := by
  have he : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold expPair
  linear_combination 4*b₀*b₁*he

private theorem unitLine_entry (G : Mat₂) (i j : Fin 2) (t : ℝ) :
    unitLine G t i j =
      expPair (G i 0*G j 0/|G.det|) (G i 1*G j 1/|G.det|) t := by
  simp [unitLine, MatrixPowerMean2.congr, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal,
    expPair, div_eq_mul_inv]
  ring

private theorem posDef_last {P : Mat₂} (hP : P.PosDef) : 0 < P 1 1 := by
  have hn : (![0,1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h1 := congrFun h (1 : Fin 2)
    norm_num at h1
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hP.2 _ hn

theorem acceleration_components (c : ℝ) (p v : Coord) :
    christoffelAcceleration (symbols c) (p,v) =
      (2*v.1*v.2.1/p.2.1,(v.2.1^2-v.1^2)/p.2.1,
        c*p.2.2*((v.1^2+v.2.1^2)/p.2.1^2)) := by
  simp [christoffelAcceleration, symbols_apply, Prod.mk.injEq]
  ring_nf
  simp

/-- The actual normalized matrix longitude with its determinant-height
profile solves the affine geodesic equation in the half-plane chart. -/
theorem unitLine_height_solution (G : Mat₂) (hG : G.det ≠ 0) (s d p q : ℝ) :
    let γ : ℝ → Coord := fun t =>
      let P := halfPlaneCoordinates (unitLine G t)
      (P.1,P.2,heightProfile s d p q t)
    ∀ t, HasDerivAt (fun t => (γ t,deriv γ t))
      (spray (christoffelAcceleration (symbols (s^2))) (γ t,deriv γ t)) t := by
  dsimp only
  intro t
  let a₀ := G 0 0*G 1 0/|G.det|
  let a₁ := G 0 1*G 1 1/|G.det|
  let b₀ := G 1 0*G 1 0/|G.det|
  let b₁ := G 1 1*G 1 1/|G.det|
  let a := expPair a₀ a₁
  let b := expPair b₀ b₁
  let b' := expPair b₀ (-b₁)
  let K := 2*(a₀*b₁-a₁*b₀)
  let h := heightProfile s d p q
  have hK : K^2 = 4*b₀*b₁ := by
    have hd : |G.det|^2 = (G 0 0*G 1 1-G 0 1*G 1 0)^2 := by
      rw [sq_abs,Matrix.det_fin_two]
    dsimp [K,a₀,a₁,b₀,b₁]
    have k : G 0 0 * G 1 0 / |G.det| * (G 1 1 * G 1 1 / |G.det|) -
        G 0 1 * G 1 1 / |G.det| * (G 1 0 * G 1 0 / |G.det|) =
        G 1 0 * G 1 1 * (G 0 0*G 1 1-G 0 1*G 1 0) / |G.det|^2 := by ring
    rw [k, mul_pow, div_pow, mul_pow, ← hd]
    have hD := abs_ne_zero.mpr hG
    generalize |G.det| = D at *
    field_simp [hD]
    ring
  have hb (t : ℝ) : b t ≠ 0 := by
    rw [show b t = unitLine G t 1 1 from (unitLine_entry G 1 1 t).symm]
    exact (posDef_last (unitLine_posDef_det G hG t).1).ne'
  have hspeed (t : ℝ) : K^2 + b' t^2 = b t^2 := by
    rw [hK]
    linarith only [expPair_speed b₀ b₁ t]
  have hγ : (fun t =>
      ((halfPlaneCoordinates (unitLine G t)).1,(halfPlaneCoordinates (unitLine G t)).2,h t)) =
      fun t => (a t / b t,(b t)⁻¹,h t) := by
    funext t
    simp only [halfPlaneCoordinates, unitLine_entry]
    rfl
  rw [hγ]
  have db (t : ℝ) : HasDerivAt b (b' t) t := expPair_deriv .. 
  have db' (t : ℝ) : HasDerivAt b' (b t) t := by
    simpa [a,b,b',neg_neg] using expPair_deriv b₀ (-b₁) t
  have hx (t : ℝ) : HasDerivAt (fun t => a t / b t) (K / b t^2) t := by
    change HasDerivAt _ ((2*(a₀*b₁-a₁*b₀))/b t^2) t
    rw [← expPair_wronskian a₀ a₁ b₀ b₁ t]
    exact (expPair_deriv a₀ a₁ t).div (db t) (hb t)
  have hy (t : ℝ) : HasDerivAt (fun t => (b t)⁻¹) (-b' t / b t^2) t := by
    exact (db t).inv (hb t)
  have hxx : HasDerivAt (fun t => K / b t^2) (-2*K*b' t/b t^3) t := by
    convert (hasDerivAt_const t K).div ((db t).pow 2) (pow_ne_zero _ (hb t)) using 1
    field_simp [hb t]
    ring
  have hyy : HasDerivAt (fun t => -b' t / b t^2) ((b' t^2-K^2)/b t^3) t := by
    convert (db' t).neg.div ((db t).pow 2) (pow_ne_zero _ (hb t)) using 1
    have he : b' t^2-K^2 = -b t^2 + 2*b' t^2 := by linarith only [hspeed t]
    rw [he]
    field_simp [hb t]
    ring
  have hh (l : ℝ) : ContDiffAt ℝ 2 h l := by
    suffices H : ContDiff ℝ 2 h from H.contDiffAt
    by_cases hs : s = 0
    · change ContDiff ℝ 2 (fun t => if s = 0 then _ else _)
      simp only [hs, if_pos]
      exact contDiff_const.add (contDiff_id.mul contDiff_const)
    · change ContDiff ℝ 2 (fun t => if s = 0 then _ else _)
      simp only [hs, if_false]
      have hneg : ContDiff ℝ 2 (fun t : ℝ => Real.exp (-s*t)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      have hpos : ContDiff ℝ 2 (fun t : ℝ => Real.exp (s*t)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      exact contDiff_const.mul ((((contDiff_const.mul hneg).sub
        (contDiff_const.mul hpos))).div_const _)
  have hhd : ContDiffAt ℝ 1 (deriv h) t :=
    ((hh t).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hh' : HasDerivAt (deriv h) (s^2*h t) t := by
    simpa only [h, heightProfile_ode] using (hhd.differentiableAt le_rfl).hasDerivAt
  have hv : deriv (fun t => (a t / b t,(b t)⁻¹,h t)) =
      fun t => (K/b t^2,-b' t/b t^2,deriv h t) :=
    funext fun l => ((hx l).prodMk ((hy l).prodMk ((hh l).differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hp' := (hx t).prodMk ((hy t).prodMk ((hh t).differentiableAt (by norm_num)).hasDerivAt)
  have hv' := hxx.prodMk (hyy.prodMk hh')
  rw [hv, spray]
  convert hp'.prodMk hv' using 1
  · funext x
    exact congrArg (fun g : Coord => ((g,(K / b x ^ 2, -b' x / b x ^ 2, deriv h x)) : Coord × Coord))
      (congrFun hγ x)
  have hycoord : (halfPlaneCoordinates (unitLine G t)).2 = (b t)⁻¹ := by
    simp [halfPlaneCoordinates, unitLine_entry, b, b₀, b₁]
  rw [acceleration_components]
  simp only [Prod.fst,Prod.snd,Prod.mk.injEq,true_and,hycoord,inv_inv]
  refine ⟨?_,?_,?_⟩
  · field_simp [hb t]; ring
  · field_simp [hb t]; ring
  · have he : (K/b t^2)^2+(-b' t/b t^2)^2 = (b t)⁻¹^2 := by
      rw [div_pow, div_pow, neg_sq, ← add_div, hspeed t]
      field_simp [hb t]
      ring
    rw [he, div_self (pow_ne_zero _ (inv_ne_zero (hb t))), mul_one]

/-- Second derivative of the unit-line phase at any longitude. -/
theorem unitLine_height_geodesic (G : Mat₂) (hG : G.det ≠ 0) (s d p q : ℝ) :
    let γ : ℝ → Coord := fun t =>
      let P := halfPlaneCoordinates (unitLine G t)
      (P.1,P.2,heightProfile s d p q t)
    ∀ t, deriv (deriv γ) t =
      christoffelAcceleration (symbols (s^2)) (γ t,deriv γ t) := by
  dsimp only
  intro t
  exact ((ContinuousLinearMap.snd ℝ Coord Coord).hasFDerivAt.comp_hasDerivAt t
    (unitLine_height_solution G hG s d p q t)).deriv

/-- With the two eigenvalues distinct, the actual matrix means are
points of the displayed affine geodesic at the checked longitude. -/
theorem powerMean_affine_path {P Q : Mat₂} (hP : P.PosDef) (hQ : Q.PosDef) (s : ℝ) :
    ∃ F : Frame P Q, ∃ γ : ℝ → Coord,
      (∀ l, deriv (deriv γ) l = christoffelAcceleration (symbols (s^2)) (γ l,deriv γ l)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F.eigenvalues 0 ≠ F.eigenvalues 1 →
        let M := powerMean hP hQ s t
        let (x,y) := halfPlaneCoordinates (normalize M)
        let l := longitude s t (Real.log (F.eigenvalues 0)) (Real.log (F.eigenvalues 1))
        γ l = (x,y,heightValue s (radius M)) := by
  obtain ⟨F,hF⟩ := frame_coordinates hP hQ
  let p := Real.log (F.eigenvalues 0)
  let q := Real.log (F.eigenvalues 1)
  let γ : ℝ → Coord := fun l =>
    let z := halfPlaneCoordinates (unitLine F.G l)
    (z.1,z.2,heightProfile s |F.G.det| p q l)
  refine ⟨F,γ,unitLine_height_geodesic F.G F.det_ne s _ p q,?_⟩
  intro t ht hneq
  have hlog : p ≠ q := by
    intro he
    apply hneq
    simpa [p,q,Real.exp_log (F.positive _)] using congrArg Real.exp he
  have hh := heightProfile_eq_actual s |F.G.det| p q (abs_pos.mpr F.det_ne) hlog ht
  have hc := hF s t
  dsimp [γ,p,q] at *
  rw [hc.1,hc.2,hh]

/-- With constant base, the affine height interval is a geodesic for
either determinant-height coordinate. -/
theorem vertical_affine_path (x y a b c : ℝ) :
    let γ : ℝ → Coord := fun t => (x,y,a+t*b)
    ∀ t, deriv (deriv γ) t = christoffelAcceleration (symbols c) (γ t,deriv γ t) := by
  dsimp only
  have he : deriv (fun t : ℝ => (x,y,a+t*b)) = fun _ => ((0,0,b) : Coord) := by
    funext t
    simpa using ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk
      (((hasDerivAt_id t).mul_const b).const_add a))).deriv
  rw [he]
  simp [acceleration_components]

end MatrixCoordinates

/-- The actual height connection satisfies the curvature condition of
the signed singular-join theorem at every short chord with positive
upper half-plane coordinate. -/
theorem short_chord_singular_join_collinear {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {p : Coord} (hp : 0 < p.2.1)
    (g : ShortExponential (christoffelAcceleration (symbols (s^2))) p) :
    ∀ᶠ z in 𝓝 (p, (0 : Coord)), z ∈ g.source ∧
      ∀ Q : Set Coord,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ t ∈ Ioo 0 (1 : ℝ),
          let q := (g.path z t).1
          let T := (g.path z t).2
          ∃ hq : 0 < q.2.1, let e := frame q hq.ne'
          ∀ (ξ : Base →L[ℝ] ℝ) (a : ℝ) (u : Base),
            0 < a → ‖u‖ = 1 →
            (∀ v, ξ v = a*⟪u,v⟫_ℝ) →
            (∀ v ∈ tangentCone Q q, 0 ≤ inward ξ (e v)) →
            e.symm (-u,-a) ∈ tangentCone Q q →
            inward ξ (e T) = 0 →
            e T = ⟪u,(e T).1⟫_ℝ • (u,a) := by
  have hpos : {x : Coord | 0 < x.2.1} ∈ 𝓝 p :=
    Y.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
  filter_upwards [MatrixPowerMeanJoin.short_chord_singular_join_collinear (B := Base) g
    (symbols_contDiffAt (s^2) hp.ne') (Eventually.of_forall (symbols_symm (s^2))),
    g.stays_near _ hpos] with z hz hzpos
  refine ⟨hz.1, ?_⟩
  intro Q hseg hpath t ht
  dsimp only
  have hq : 0 < (g.path z t).1.2.1 := hzpos t ⟨ht.1.le,ht.2.le⟩
  refine ⟨hq,?_⟩
  intro ξ a u ha hu hξ hL hw hT
  apply hz.2 Q hseg hpath t ht (frame (g.path z t).1 hq.ne') ξ (s^2) a u
    (height_coefficient_lt_one hs) ha hu hξ hL hw hT
  rw [jacobi_in_frame]
  simp

end
end KKM.MatrixPowerMeanCurvature

#print axioms KKM.MatrixPowerMeanCurvature.jacobi_in_frame
#print axioms KKM.MatrixPowerMeanCurvature.powerMean_affine_path
#print axioms KKM.MatrixPowerMeanCurvature.short_chord_singular_join_collinear

#print axioms KKM.MatrixPowerMeanCurvature.unitLine_height_solution
