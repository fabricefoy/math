import MatrixPowerMeanKlein
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.Deriv

/-! One-dimensional statements used at the reflection axis in the product hull. -/

open Set Filter
open scoped Matrix Topology
open Matrix
open KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanKlein
open KKM.MatrixPowerMeanWeights

namespace KKM.HyperbolicProduct

/-- If a profile is not affine on an open interval, some point there has no
open neighborhood on which the profile agrees with an affine map. -/
theorem exists_no_local_affine {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hn : ¬ ∃ m c : ℝ, EqOn f (fun x => m*x+c) (Ioo a b)) :
    ∃ x ∈ Ioo a b, ¬ ∃ l u m c : ℝ, x ∈ Ioo l u ∧
      EqOn f (fun y => m*y+c) (Ioo l u) := by
  classical
  by_contra h
  push_neg at h
  have hderiv (l u m c : ℝ) (he : EqOn f (fun y => m*y+c) (Ioo l u))
      (y : ℝ) (hy : y ∈ Ioo l u) : HasDerivAt f m y := by
    have ha : HasDerivAt (fun x : ℝ => m*x+c) m y := by
      simpa using ((hasDerivAt_id y).const_mul m).add_const c
    exact ha.congr_of_eventuallyEq ((show ∀ᶠ z in 𝓝 y, z ∈ Ioo l u from
      isOpen_Ioo.mem_nhds hy).mono fun z hz => he hz)
  have hd : DifferentiableOn ℝ f (Ioo a b) := by
    intro x hx
    obtain ⟨l,u,m,c,hx',he⟩ := h x hx
    exact (hderiv l u m c he x hx').differentiableAt.differentiableWithinAt
  let d : Ioo a b → ℝ := fun x => deriv f x
  letI : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hlocal : IsLocallyConstant d := by
    apply (IsLocallyConstant.iff_eventually_eq d).mpr
    intro x
    obtain ⟨l,u,m,c,hx',he⟩ := h x x.2
    have hp : Continuous (fun z : Ioo a b => (z : ℝ)) := continuous_subtype_val
    filter_upwards [hp.continuousAt (x := x) (isOpen_Ioo.mem_nhds hx')] with y hy
    exact (hderiv l u m c he y hy).deriv.trans (hderiv l u m c he x hx').deriv.symm
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
  let m : ℝ := d ⟨x,hx⟩
  have hh : EqOn (deriv f) (deriv (fun y : ℝ => m*y)) (Ioo a b) := by
    intro y hy
    rw [show deriv (fun y : ℝ => m*y) y = m by simpa using ((hasDerivAt_id y).const_mul m).deriv]
    exact IsLocallyConstant.iff_is_const.mp hlocal ⟨y,hy⟩ ⟨x,hx⟩
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo hd
    (by fun_prop : DifferentiableOn ℝ (fun y : ℝ => m*y) (Ioo a b)) hh
  exact hn ⟨m,c,hc⟩

/-- A convex axial lower profile above `x / D` has a positive supporting slope from
its left derivative. This slope also works at a corner of the graph. -/
theorem positive_left_support_of_pos {f : ℝ → ℝ} {L s : ℝ}
    (hs : s ∈ Ioo 0 L) (hf : ConvexOn ℝ (Icc 0 L) f)
    (hzero : f 0 = 0) (hpos : 0 < f s) :
    ∃ m : ℝ, 0 < m ∧ HasDerivWithinAt f m (Iio s) s ∧
      ∀ x ∈ Icc 0 L, f s + m*(x-s) ≤ f x := by
  have hs' : s ∈ interior (Icc (0 : ℝ) L) := by simpa [interior_Icc] using hs
  let m := derivWithin f (Iio s) s
  have hm := hf.differentiableWithinAt_Iio_of_mem_interior hs'
  have h0 := hf.slope_le_leftDeriv_of_mem_interior (x := 0)
    (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, (hs.1.trans hs.2).le⟩) hs' hs.1
  rw [slope_def_field, sub_zero, hzero, sub_zero] at h0
  refine ⟨m,(div_pos hpos hs.1).trans_le h0,hm.hasDerivWithinAt,?_⟩
  intro x hx
  rcases lt_trichotomy x s with h | rfl | h
  · have hsec := hf.slope_le_leftDeriv_of_mem_interior hx hs' h
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hsec
    nlinarith
  · simp
  · have hsec := (hf.leftDeriv_le_rightDeriv_of_mem_interior hs').trans
      (hf.rightDeriv_le_slope_of_mem_interior hs' hx h)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hsec
    linarith

theorem positive_left_support {f : ℝ → ℝ} {L D s : ℝ}
    (hD : 0 < D) (hs : s ∈ Ioo 0 L) (hf : ConvexOn ℝ (Icc 0 L) f)
    (hzero : f 0 = 0) (hlower : s / D ≤ f s) :
    ∃ m : ℝ, 0 < m ∧ HasDerivWithinAt f m (Iio s) s ∧
      ∀ x ∈ Icc 0 L, f s + m*(x-s) ≤ f x :=
  positive_left_support_of_pos hs hf hzero ((div_pos hs.1 hD).trans_le hlower)

/-- A chord above the lower profile that touches at an interior point forces the
profile to agree with the chord throughout the projected interval. -/
theorem eqOn_affine_of_convex_contact {f : ℝ → ℝ} {a b s m c : ℝ}
    (hs : s ∈ Ioo a b) (hf : ConvexOn ℝ (Icc a b) f)
    (hle : ∀ x ∈ Icc a b, f x ≤ m*x+c) (he : f s = m*s+c) :
    EqOn f (fun x => m*x+c) (Icc a b) := by
  intro x hx
  change f x = m*x+c
  refine le_antisymm (hle x hx) ?_
  rcases lt_trichotomy x s with h | rfl | h
  · let u := (b-s)/(b-x)
    let v := (s-x)/(b-x)
    have hbx := sub_pos.mpr (h.trans hs.2)
    have hu : 0 < u := div_pos (sub_pos.mpr hs.2) hbx
    have hv : 0 < v := div_pos (sub_pos.mpr h) hbx
    have huv : u+v=1 := by dsimp [u,v]; field_simp
    have hcomb : u • x + v • b = s := by simp only [smul_eq_mul, u, v]; field_simp; ring
    have hconv := hf.2 hx (right_mem_Icc.mpr (hs.1.trans hs.2).le) hu.le hv.le huv
    rw [hcomb, he, smul_eq_mul, smul_eq_mul] at hconv
    have hlin : m*s+c = u*(m*x+c)+v*(m*b+c) := by
      rw [← hcomb]; simp only [smul_eq_mul]; nlinarith only [huv, congrArg (c*·) huv]
    rw [hlin] at hconv
    have hh := mul_le_mul_of_nonneg_left (hle b (right_mem_Icc.mpr (hs.1.trans hs.2).le)) hv.le
    exact (mul_le_mul_left hu).mp (by linarith)
  · exact he.ge
  · let u := (x-s)/(x-a)
    let v := (s-a)/(x-a)
    have hxa := sub_pos.mpr (hs.1.trans h)
    have hu : 0 < u := div_pos (sub_pos.mpr h) hxa
    have hv : 0 < v := div_pos (sub_pos.mpr hs.1) hxa
    have huv : u+v=1 := by dsimp [u,v]; field_simp
    have hcomb : u • a + v • x = s := by simp only [smul_eq_mul, u, v]; field_simp; ring
    have hconv := hf.2 (left_mem_Icc.mpr (hs.1.trans hs.2).le) hx hu.le hv.le huv
    rw [hcomb, he, smul_eq_mul, smul_eq_mul] at hconv
    have hlin : m*s+c = u*(m*a+c)+v*(m*x+c) := by
      rw [← hcomb]; simp only [smul_eq_mul]; nlinarith only [huv, congrArg (c*·) huv]
    rw [hlin] at hconv
    have hh := mul_le_mul_of_nonneg_left (hle a (left_mem_Icc.mpr (hs.1.trans hs.2).le)) hu.le
    exact (mul_le_mul_left hv).mp (by linarith)

private theorem sinh_cosh_gt {x : ℝ} (hx : 0 < x) : x < Real.sinh x * Real.cosh x := by
  let f := fun y : ℝ => Real.sinh y * Real.cosh y - y
  have hs : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) (by fun_prop)
    intro y hy
    rw [interior_Ici] at hy
    have hd := ((Real.hasDerivAt_sinh y).mul (Real.hasDerivAt_cosh y)).sub (hasDerivAt_id y)
    simp only [id_eq] at hd
    change 0 < deriv f y
    rw [hd.deriv]
    nlinarith [Real.cosh_sq' y, sq_pos_of_pos (Real.sinh_pos_iff.mpr hy)]
  simpa [f] using hs (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici) (show x ∈ Ici 0 from hx.le) hx

private theorem strictMonoOn_mul_cosh_div_sinh :
    StrictMonoOn (fun x : ℝ => x * Real.cosh x / Real.sinh x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · exact (continuous_id.mul Real.continuous_cosh).continuousOn.div
      Real.continuous_sinh.continuousOn (fun x hx => (Real.sinh_pos_iff.mpr hx).ne')
  · intro y hy
    rw [interior_Ioi] at hy
    have hsn := Real.sinh_pos_iff.mpr hy
    have hd := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).div
      (Real.hasDerivAt_sinh y) hsn.ne'
    simp only [id_eq] at hd
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_ne_zero hsn.ne')
    nlinarith [Real.cosh_sq' y, sinh_cosh_gt hy,
      congrArg (fun z : ℝ => y*z) (Real.cosh_sq' y)]

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  rw [show Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 by
    nlinarith only [Real.cosh_sq' x]]
theorem strictMono_tanh : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_tanh x).deriv]
  positivity

/-- For sufficiently small positive edge fraction `t`, the reflected midpoint lies
beyond the fraction-`t` point of the main axial segment, as measured in Klein radius. -/
theorem eventually_strict_axial_fraction {L D : ℝ} (hL : 0 < L) (hLD : L < D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.tanh (t*L) < (Real.tanh L / Real.tanh D) * Real.tanh (t*D) := by
  have hD := hL.trans hLD
  have hDpos : 0 < Real.tanh D := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hLpos : 0 < Real.tanh L := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hquot : L / Real.tanh L < D / Real.tanh D := by
    have h := strictMonoOn_mul_cosh_div_sinh hL hD hLD
    simpa only [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div] using h
  have hp : 0 < (Real.tanh L / Real.tanh D) * D - L := by
    have h := (div_lt_div_iff₀ hLpos hDpos).mp hquot
    rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hDpos]
    simpa [mul_comm] using h
  let f := fun t => (Real.tanh L / Real.tanh D) * Real.tanh (t*D) - Real.tanh (t*L)
  have hD' : HasDerivAt (fun t : ℝ => Real.tanh (t*D)) D 0 := by
    simpa using (hasDerivAt_tanh (0*D)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const D)
  have hL' : HasDerivAt (fun t : ℝ => Real.tanh (t*L)) L 0 := by
    simpa using (hasDerivAt_tanh (0*L)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const L)
  have hf : HasDerivAt f ((Real.tanh L / Real.tanh D) * D - L) 0 :=
    (hD'.const_mul _).sub hL'
  have ht := hf.hasDerivWithinAt (s := Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope, diff_singleton_eq_self not_mem_Ioi_self] at ht
  filter_upwards [ht.eventually (Ioi_mem_nhds hp), eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t hsl ht
  have ht' : 0 < t := ht
  have hfzero : f 0 = 0 := by simp [f, Real.tanh_zero]
  have hs : 0 < f t / t := by simpa [mem_Ioi, slope_def_field, hfzero] using hsl
  exact sub_pos.mp ((div_pos_iff_of_pos_right ht').mp hs)

/-- Geodesic through the identity along the diagonal part of the determinant sheet. -/
noncomputable def axialBase (s : ℝ) : Mat₂ := unitLine (1 : Mat₂) s

theorem axialBase_eq_halfPlane (s : ℝ) :
    axialBase s = MatrixPowerMeanCurvature.halfPlaneMatrix 0 (Real.exp s) := by
  rw [show axialBase s = Matrix.diagonal ![Real.exp s,Real.exp (-s)] by
    simp [axialBase, unitLine, MatrixPowerMean2.congr]]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [MatrixPowerMeanCurvature.halfPlaneMatrix, Matrix.diagonal_apply, Real.exp_neg,
      pow_two, mul_div_cancel_right₀, (Real.exp_pos s).ne']

theorem continuous_axialBase : Continuous axialBase := by
  unfold axialBase unitLine MatrixPowerMean2.congr
  apply Continuous.smul continuous_const
  apply Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply] <;> fun_prop

/-- The axial profile has a contact with no affine neighborhood if the two endpoints have
height zero and one and a point on the graph lies strictly below their chord. -/
theorem exists_axial_nonlinear_contact {Q : Set Point} (hQ : IsClosed Q)
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f L = 1)
    (hGraph : ∀ x ∈ Icc 0 L, (axialBase x,f x) ∈ Q)
    (hMin : ∀ x ∈ Icc 0 L, ∀ y, (axialBase x,y) ∈ Q → f x ≤ y)
    (hStrict : ∃ x ∈ Ioo 0 L, f x < x/L) :
    ∃ x ∈ Ioo 0 L, ¬ ∃ l u m c : ℝ, x ∈ Ioo l u ∧
      EqOn f (fun y => m*y+c) (Ioo l u) := by
  apply exists_no_local_affine hL
  rintro ⟨m,c,he⟩
  have hc : Continuous (fun x => (axialBase x, m*x+c)) :=
    continuous_axialBase.prodMk (by fun_prop)
  have hlin : ∀ x ∈ Icc 0 L, (axialBase x, m*x+c) ∈ Q := by
    rw [← closure_Ioo hL.ne]
    refine closure_minimal (fun x hx => ?_) (hQ.preimage hc)
    change (axialBase x, m*x+c) ∈ Q
    have hfx : f x = m*x+c := he hx
    rw [← hfx]
    exact hGraph x (Ioo_subset_Icc_self hx)
  have hcl := hMin 0 (left_mem_Icc.mpr hL.le) _ (hlin 0 (left_mem_Icc.mpr hL.le))
  have hch := hMin L (right_mem_Icc.mpr hL.le) _ (hlin L (right_mem_Icc.mpr hL.le))
  rw [h0,mul_zero,zero_add] at hcl
  rw [h1] at hch
  obtain ⟨x,hx,hh⟩ := hStrict
  have hx' := div_pos hx.1 hL
  have hx'' : 0 ≤ 1-x/L := sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by linarith [hx.2]))
  have hfx : f x = m*x+c := he hx
  rw [hfx] at hh
  have hleft := mul_nonneg hx'' hcl
  have hright := mul_le_mul_of_nonneg_left hch hx'.le
  have hre : (1-x/L)*c+(x/L)*(m*L+c) = m*x+c := by field_simp; ring
  linarith

@[simp] theorem axialBase_zero : axialBase 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axialBase, unitLine, MatrixPowerMean2.congr, Matrix.diagonal_apply, Matrix.one_apply]

theorem traceHalf_axialBase (s : ℝ) : traceHalf (axialBase s) = Real.cosh s := by
  rw [show axialBase s = Matrix.diagonal ![Real.exp s, Real.exp (-s)] by
    simp [axialBase, unitLine, MatrixPowerMean2.congr]]
  simp [traceHalf, Real.cosh_eq, Matrix.diagonal_apply]

private theorem unitLine_axial_shift (s x : ℝ) :
    unitLine (Matrix.diagonal ![Real.exp (s/2), Real.exp (-s/2)]) x = axialBase (s+x) := by
  let G : Mat₂ := Matrix.diagonal ![Real.exp (s/2), Real.exp (-s/2)]
  have hG : G.det = 1 := by
    change (Matrix.diagonal _).det = _
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    change Real.exp (s/2)*Real.exp (-s/2) = 1
    rw [← Real.exp_add, show s/2 + -s/2=0 by ring, Real.exp_zero]
  have h0 : unitLine G x = diagonal ![Real.exp (s+x),Real.exp (-(s+x))] := by
    rw [unitLine, hG, abs_one, inv_one, one_smul]
    unfold MatrixPowerMean2.congr
    have hGsymm : Gᴴ = G := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    rw [hGsymm, show G = Matrix.diagonal _ from rfl,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congrArg (Matrix.diagonal : (Fin 2 → ℝ) → Mat₂)
    funext i
    fin_cases i
    · change Real.exp (s/2) * Real.exp x * Real.exp (s/2) = Real.exp (s+x)
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    · change Real.exp (-s/2) * Real.exp (-x) * Real.exp (-s/2) = Real.exp (-(s+x))
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
  simpa [G, axialBase, unitLine, MatrixPowerMean2.congr] using h0

/-- On the fixed vertical plane the horizontal axial parameter is affine along the chord. -/
theorem baseChord_axial (x y t : ℝ) :
    baseChord (axialBase x) (axialBase y) t = axialBase ((1-t)*x+t*y) := by
  let G : Mat₂ := Matrix.diagonal ![Real.exp (x/2), Real.exp (-x/2)]
  have hG : G.det ≠ 0 := by
    change (Matrix.diagonal _).det ≠ _
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have hx : unitLine G 0 = axialBase x := by simpa [G] using unitLine_axial_shift x 0
  have hy : unitLine G (y-x) = axialBase y := by
    simpa [G] using unitLine_axial_shift x (y-x)
  rw [← hx, ← hy, baseChord_unitLine G hG]
  have ht := unitLine_axial_shift x ((y-x)*t)
  rw [show x + (y-x)*t = (1-t)*x+t*y by ring] at ht
  exact ht

theorem klein_axialBase (s : ℝ) : klein (axialBase s) = (Real.tanh s,0) := by
  rw [show axialBase s = Matrix.diagonal ![Real.exp s, Real.exp (-s)] by
    simp [axialBase, unitLine, MatrixPowerMean2.congr]]
  apply Prod.ext
  · simp [klein, MatrixPowerMeanArea.spatial, traceHalf, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq, Matrix.diagonal_apply, div_eq_mul_inv]
    ring
  · simp [klein, MatrixPowerMeanArea.spatial, Matrix.diagonal_apply]

theorem cosh_chordLength_from_identity {P : Mat₂} (hp : P.PosDef) (hd : P.det = 1) :
    Real.cosh (chordLength 1 P) = traceHalf P := by
  have htrace := traceHalf_ge_one hp hd
  have hdet : ((1 : Mat₂) + P).det = 2 + 2 * traceHalf P := by
    have H := hd
    simp only [Matrix.det_fin_two] at H ⊢
    simp [traceHalf, Matrix.add_apply, Matrix.one_apply]
    linarith [H]
  unfold chordLength
  rw [hdet, Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh, Real.sq_sqrt (by linarith)]
  ring

/-- The time coordinate of the base chord starting at the identity. -/
theorem traceHalf_baseChord_from_identity {P : Mat₂} (hp : P.PosDef) (hdet : P.det = 1)
    (hD : 0 < chordLength 1 P) (t : ℝ) :
    traceHalf (baseChord 1 P t) = Real.cosh (t*chordLength 1 P) := by
  set D := chordLength 1 P with hDdef
  have hD' : D ≠ 0 := hD.ne'
  have hsn : Real.sinh D ≠ 0 := (Real.sinh_pos_iff.mpr hD).ne'
  rw [traceHalf_chord, ← hDdef, show traceHalf (1 : Mat₂) = 1 by norm_num [traceHalf, Matrix.one_apply],
    ← cosh_chordLength_from_identity hp hdet, ← hDdef]
  simp only [weight, if_neg hD', mul_one]
  rw [show D*(1-t) = D-t*D by ring, show D*t = t*D by ring, Real.sinh_sub]
  field_simp
  ring

/-- The ratio of Klein radii along that chord at distance fraction `t`. -/
theorem klein_baseChord_from_identity {P : Mat₂} (hp : P.PosDef) (hdet : P.det = 1)
    (hD : 0 < chordLength 1 P) {t : ℝ} (ht : t ∈ Icc 0 1) :
    klein (baseChord 1 P t) = (Real.tanh (t*chordLength 1 P) / Real.tanh (chordLength 1 P)) •
      klein P := by
  have h1 : traceHalf (1 : Mat₂) = 1 := by norm_num [traceHalf, Matrix.one_apply]
  rw [klein_baseChord ht (by rw [h1]; norm_num) (zero_lt_one.trans_le (traceHalf_ge_one hp hdet))]
  have hk : klein (1 : Mat₂) = 0 := by simp [klein, MatrixPowerMeanArea.spatial, Matrix.one_apply]
  rw [mix, hk, smul_zero, zero_add]
  congr 1
  set D := chordLength 1 P with hDdef
  have hsn : Real.sinh D ≠ 0 := (Real.sinh_pos_iff.mpr hD).ne'
  have hcp : Real.cosh D ≠ 0 := (Real.cosh_pos D).ne'
  have hct : Real.cosh (t*D) ≠ 0 := (Real.cosh_pos (t*D)).ne'
  rw [fraction, traceHalf_baseChord_from_identity hp hdet hD,
    ← cosh_chordLength_from_identity hp hdet, ← hDdef]
  simp only [weight, if_neg hD.ne', Real.tanh_eq_sinh_div_cosh]
  rw [mul_comm D t]
  field_simp
  exact Or.inl (mul_comm _ _)

/-- For two sheet points with the same time coordinate the midpoint projects
onto the Euclidean Klein midpoint. -/
theorem klein_midpoint_of_eq_traceHalf {P Q : Mat₂} (hP : 0 < traceHalf P)
    (he : traceHalf P = traceHalf Q) :
    klein (baseChord P Q (1/2)) = mix (klein P) (klein Q) (1/2) := by
  have hQ := he ▸ hP
  rw [klein_baseChord (by norm_num) hP hQ]
  congr 1
  have hp : 0 < weight (chordLength P Q) (1/2) :=
    weight_pos (chordLength_nonneg P Q) (by norm_num)
  rw [fraction, traceHalf_chord, he, show 1-(1/2:ℝ)=1/2 by norm_num]
  field_simp [(mul_pos hp hQ).ne']
  ring

/-- The pair of reflected edge points gives an actual second-stage point on the axis,
with its Klein coordinate strictly ahead of the fraction-`t` point of the main median. -/
theorem exists_reflected_midpoint_shortcut {B C : Mat₂} (hB : B.PosDef) (hC : C.PosDef)
    (hBdet : B.det = 1) (hCdet : C.det = 1)
    (hMirror : klein C = ((klein B).1, -(klein B).2))
    (hLength : chordLength 1 C = chordLength 1 B)
    {L : ℝ} (hL : 0 < L) (hLD : L < chordLength 1 B)
    (hAxis : (klein B).1 = Real.tanh L) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      let m := baseChord (baseChord 1 B t) (baseChord 1 C t) (1/2)
      (klein m).2 = 0 ∧ Real.tanh (t*L) < (klein m).1 := by
  have hD := hL.trans hLD
  have hDc : 0 < chordLength 1 C := hLength ▸ hD
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t h0 h1
    exact ⟨h0,h1⟩
  obtain ⟨t,ht,hs⟩ := (ht.and (eventually_strict_axial_fraction hL hLD)).exists
  refine ⟨t,ht,?_⟩
  let P := baseChord 1 B t
  let Q := baseChord 1 C t
  let q := Real.tanh (t*chordLength 1 B) / Real.tanh (chordLength 1 B)
  have hPt : traceHalf P = Real.cosh (t*chordLength 1 B) :=
    traceHalf_baseChord_from_identity hB hBdet hD t
  have hQt : traceHalf Q = Real.cosh (t*chordLength 1 B) := by
    rw [show Q = baseChord 1 C t from rfl,
      traceHalf_baseChord_from_identity hC hCdet hDc, hLength]
  have hkt := klein_baseChord_from_identity hB hBdet hD (Ioo_subset_Icc_self ht)
  have hkq := klein_baseChord_from_identity hC hCdet hDc (Ioo_subset_Icc_self ht)
  rw [hLength] at hkq
  change (klein (baseChord P Q (1/2))).2 = 0 ∧
    Real.tanh (t*L) < (klein (baseChord P Q (1/2))).1
  rw [klein_midpoint_of_eq_traceHalf (hPt ▸ Real.cosh_pos _) (hPt.trans hQt.symm)]
  rw [show klein P = q • klein B from hkt, show klein Q = q • klein C from hkq, hMirror]
  constructor
  · simp [mix, smul_eq_mul]
    ring
  · have he : (mix (q • klein B) (q • ((klein B).1, -(klein B).2)) (1/2)).1 =
        (Real.tanh L / Real.tanh (chordLength 1 B)) * Real.tanh (t*chordLength 1 B) := by
      simp [mix, smul_eq_mul, hAxis, q, div_eq_mul_inv]
      ring
    rwa [he]

end KKM.HyperbolicProduct
