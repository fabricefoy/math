import CoupledQuarticEndpoint
import CoupledQuarticDescent

/-! The normal block of the curvature of the actual coupled quartic spray. -/

open Set Filter ContinuousLinearMap Matrix
open scoped Topology ContDiff Matrix

namespace KKM.CoupledQuarticSpray

open CoordinateMetricJet KKM.ParallelJacobi KKM.ShortGeodesicChart
noncomputable section

def horizontal (x y : ℝ) : Point := ![x,y,0,0]
def normal (x y : ℝ) : Point := ![0,0,x,y]

def normalPart (w : Point) : ℝ × ℝ := (w 2,w 3)

private def ev (i : Fin 4) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem ev_deriv (v w : Point) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => (v + t • w) i) (w i) 0 := by
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (v i)

private theorem line_deriv (v w : Point) :
    HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v

private theorem eval_fderiv {f : Point → Point} {v : Point} (hf : DifferentiableAt ℝ f v)
    (w : Point) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => f (v + t • w) i) (fderiv ℝ f v w i) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • w) := by simpa using hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 (line_deriv v w)
  have he : HasFDerivAt (ev i) (ev i) (f (v + (0 : ℝ) • w)) := (ev i).hasFDerivAt
  exact he.comp_hasDerivAt 0 h

private theorem scalar_fderiv {f : Point → ℝ} {v : Point} (hf : DifferentiableAt ℝ f v)
    (w : Point) :
    HasDerivAt (fun t : ℝ => f (v + t • w)) (fderiv ℝ f v w) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • w) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 (line_deriv v w)

private theorem speedSq_deriv (v w : Point) :
    HasDerivAt (fun t : ℝ => speedSq (v + t • w)) (∑ i, 2 * v i * w i) 0 := by
  unfold speedSq
  apply HasDerivAt.sum
  intro i _
  simpa [pow_one] using (ev_deriv v w i).pow 2

private def realNum (v : Point) : ℝ := v 0 ^ 4 - 6 * v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 4
private def imagNum (v : Point) : ℝ := 4 * v 0 * v 1 * (v 0 ^ 2 - v 1 ^ 2)

private def realNumD (v w : Point) : ℝ :=
  (4*v 0^3 - 12*v 0*v 1^2)*w 0 + (4*v 1^3 - 12*v 1*v 0^2)*w 1
private def imagNumD (v w : Point) : ℝ :=
  (12*v 0^2*v 1 - 4*v 1^3)*w 0 + (4*v 0^3 - 12*v 0*v 1^2)*w 1

private theorem re_line (v w : Point) :
    HasDerivAt (fun t : ℝ => realNum (v+t • w)) (realNumD v w) 0 := by
  have h := (((ev_deriv v w 0).pow 4).sub
    ((((ev_deriv v w 0).pow 2).const_mul 6).mul ((ev_deriv v w 1).pow 2))).add
      ((ev_deriv v w 1).pow 4)
  convert h using 1
  simp [realNumD]
  ring

private theorem im_line (v w : Point) :
    HasDerivAt (fun t : ℝ => imagNum (v+t • w)) (imagNumD v w) 0 := by
  have h := (((ev_deriv v w 0).const_mul 4).mul (ev_deriv v w 1)).mul
    (((ev_deriv v w 0).pow 2).sub ((ev_deriv v w 1).pow 2))
  convert h using 1
  simp [imagNumD]
  ring

private theorem profile_fderiv {v : Point} (hv : v ≠ 0) (w : Point) :
    fderiv ℝ reProfile v w =
      (realNumD v w * speedSq v - realNum v * (∑ i, 2*v i*w i)) / speedSq v^2 ∧
    fderiv ℝ imProfile v w =
      (imagNumD v w * speedSq v - imagNum v * (∑ i, 2*v i*w i)) / speedSq v^2 := by
  have hzero : v + (0 : ℝ) • w = v := by simp
  have hd : speedSq (v + (0 : ℝ) • w) ≠ 0 := by
    rw [hzero]
    exact (speedSq_pos hv).ne'
  have H := profiles_smooth (n := 1) hv
  exact ⟨(scalar_fderiv (H.1.differentiableAt le_rfl) w).unique (by
    simpa only [hzero] using (re_line v w).div (speedSq_deriv v w) hd),
    (scalar_fderiv (H.2.differentiableAt le_rfl) w).unique (by
    simpa only [hzero] using (im_line v w).div (speedSq_deriv v w) hd)⟩

private theorem profile_normal {v : Point} (hv : v ≠ 0) (x y : ℝ) :
    fderiv ℝ reProfile v (normal x y) = -2 * (v 2*x+v 3*y) * reProfile v / speedSq v ∧
    fderiv ℝ imProfile v (normal x y) = -2 * (v 2*x+v 3*y) * imProfile v / speedSq v := by
  have h := profile_fderiv hv (normal x y)
  rw [h.1,h.2]
  unfold reProfile imProfile realNum imagNum realNumD imagNumD
  simp [normal, Fin.sum_univ_four]
  constructor <;> ring

private theorem horizontal_speed (x y : ℝ) :
    speedSq (horizontal x y) = x^2+y^2 := by simp [speedSq,horizontal,Fin.sum_univ_four]

private theorem horizontal_ne_zero {x y : ℝ} (h : x^2+y^2=1) : horizontal x y ≠ 0 := by
  intro he
  have := horizontal_speed x y
  rw [he,h] at this
  norm_num [speedSq] at this

private theorem axis_normal₂ : (axis 2 : Point) = normal 1 0 := by
  ext i
  fin_cases i <;> simp [axis,normal,Pi.single_apply]
private theorem axis_normal₃ : (axis 3 : Point) = normal 0 1 := by
  ext i
  fin_cases i <;> simp [axis,normal,Pi.single_apply]

private theorem force_at_horizontal (x y : ℝ) :
    force (horizontal x y) =
      normal (reProfile (horizontal x y)) (imProfile (horizontal x y)) := by
  ext i
  fin_cases i <;> simp [force,normal,horizontal]

private theorem acceleration_at_zero (a : ℝ) (v : Point) :
    acceleration a (0,v) = (-2*a : ℝ) • force v := by
  simp [acceleration,fundamental_zero]

private theorem acceleration_eq_zero_of_normal_pos (a : ℝ) (x v : Point)
    (h₂ : x 2 = 0) (h₃ : x 3 = 0) :
    acceleration a (x,v) = (-2*a : ℝ) • force v := by
  have H : fundamental a x v = 1 := by
    ext i j
    simp [fundamental,h₂,h₃,Matrix.one_apply,eq_comm]
  simp [acceleration,H]

private theorem acceleration_line_deriv (a : ℝ) {v : Point} (hv : v ≠ 0) (z : Phase)
    (i : Fin 4) :
    HasDerivAt (fun t : ℝ => acceleration a ((0,v) + t • z) i)
      (fderiv ℝ (acceleration a) (0,v) z i) 0 := by
  have hline : HasDerivAt (fun t : ℝ => (0,v) + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add (0,v)
  have hf : HasFDerivAt (acceleration a) (fderiv ℝ (acceleration a) (0,v)) ((0,v) + (0 : ℝ) • z) := by
    simpa using ((acceleration_smooth_origin (n := 1) a hv).differentiableAt le_rfl).hasFDerivAt
  have h := hf.comp_hasDerivAt 0 hline
  have he : HasFDerivAt (ev i) (ev i) (acceleration a ((0,v) + (0 : ℝ) • z)) := (ev i).hasFDerivAt
  exact he.comp_hasDerivAt 0 h

private theorem pos_matrix_deriv (a : ℝ) (v n : Point) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => fundamental a (t • n) v i j)
      (-2*a*(n 2*D j (D i reProfile) v + n 3*D j (D i imProfile) v)) 0 := by
  have he (t : ℝ) : fundamental a (t • n) v i j =
      (if j = i then 1 else 0) + t * (-2*a*(n 2*D j (D i reProfile) v + n 3*D j (D i imProfile) v)) := by
    simp only [fundamental,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
    (-2*a*(n 2*D j (D i reProfile) v + n 3*D j (D i imProfile) v))).const_add
      (if j = i then 1 else 0))

private theorem pos_accel_partial (a : ℝ) {v : Point} (hv : v ≠ 0)
    (n : Point) (i : Fin 4) :
    positionCoeff (acceleration a) (0,v) n i =
      ∑ j, (-2*a*(n 2*D j (D i reProfile) v + n 3*D j (D i imProfile) v)) *
        ((-2*a)*force v j) := by
  let A (t : ℝ) := fundamental a (t • n) v
  let g (t : ℝ) := acceleration a (t • n,v)
  let L (j : Fin 4) := -2*a*(n 2*D j (D i reProfile) v + n 3*D j (D i imProfile) v)
  let d := fderiv ℝ (acceleration a) (0,v) (n,0)
  have hg (j : Fin 4) : HasDerivAt (fun t : ℝ => g t j) (d j) 0 := by
    simpa [g,d,Prod.smul_mk] using acceleration_line_deriv a hv (n,0) j
  have hAc : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun t : ℝ => fundamental a (t • n) v i j)
    simp only [fundamental,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hA : ContinuousAt (fun t => (A t).det) 0 := hAc.matrix_det.continuousAt
  have hdet₀ : (A 0).det ≠ 0 := by simp [A,fundamental_zero]
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).det ≠ 0 :=
    hA.tendsto.eventually (isOpen_ne.mem_nhds hdet₀)
  have he : (fun t => ∑ j, A t i j * g t j) =ᶠ[𝓝 0]
      (fun _ => (-2*a)*force v i) := hdet.mono fun t ht => by
    have heq : (A t).mulVec (g t) = (-2*a : ℝ) • force v := by
      change (A t).mulVec ((-2*a : ℝ) • (A t)⁻¹.mulVec (force v)) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr ht), Matrix.one_mulVec]
    exact congrFun heq i
  have H : HasDerivAt (fun t => ∑ j, A t i j * g t j)
      (∑ j, (L j * ((-2*a)*force v j) + (if j = i then 1 else 0)*d j)) 0 := by
    apply HasDerivAt.sum
    intro j _
    simpa [g,A,L,acceleration_at_zero,fundamental_zero,Matrix.one_apply,eq_comm] using
      (pos_matrix_deriv a v n i j).mul (hg j)
  have H₀ := H.unique ((hasDerivAt_const 0 ((-2*a)*force v i)).congr_of_eventuallyEq he)
  simp only [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at H₀
  change -(d i) = _
  dsimp [L] at H₀
  linarith only [H₀]

private theorem normalD {v : Point} (hv : v ≠ 0) :
    D 2 reProfile v = -2*v 2*reProfile v/speedSq v ∧
    D 3 reProfile v = -2*v 3*reProfile v/speedSq v ∧
    D 2 imProfile v = -2*v 2*imProfile v/speedSq v ∧
    D 3 imProfile v = -2*v 3*imProfile v/speedSq v := by
  have h₂ := profile_normal hv 1 0
  have h₃ := profile_normal hv 0 1
  simpa [D,axis_normal₂,axis_normal₃] using And.intro h₂.1 (And.intro h₃.1 (And.intro h₂.2 h₃.2))

private theorem normal_hessian {x y : ℝ} (h : x^2+y^2=1)
    (i j : Fin 4) (hi : i = 2 ∨ i = 3) :
    let v := horizontal x y
    D j (D i reProfile) v = -2*((axis j : Point) i)*reProfile v ∧
    D j (D i imProfile) v = -2*((axis j : Point) i)*imProfile v := by
  dsimp only
  let v := horizontal x y
  have hv := horizontal_ne_zero h
  have hS : speedSq v = 1 := (horizontal_speed _ _).trans h
  have hi0 : v i = 0 := by rcases hi with hi | hi <;> simp [v,hi,horizontal]
  have hnorm (w : Point) (hw : w ≠ 0) :
      D i reProfile w = -2*w i*reProfile w/speedSq w ∧
      D i imProfile w = -2*w i*imProfile w/speedSq w := by
    obtain ⟨hr₂,hr₃,hi₂,hi₃⟩ := normalD hw
    rcases hi with hi | hi
    · exact hi ▸ ⟨hr₂,hi₂⟩
    · exact hi ▸ ⟨hr₃,hi₃⟩
  have hl : ∀ᶠ t : ℝ in 𝓝 0, v + t • (axis j : Point) ≠ 0 := by
    have ht := (line_deriv v (axis j)).continuousAt.tendsto
    simpa only [zero_smul,add_zero] using ht.eventually
      (isOpen_ne.mem_nhds (show v+(0 : ℝ) • axis j ≠ 0 by simpa using hv))
  have hden : speedSq (v+(0 : ℝ) • axis j) ≠ 0 := by simp [hS]
  have this₁ := ((ev_deriv v (axis j) i).const_mul (-2)).mul
    (scalar_fderiv ((profiles_smooth (n := 1) hv).1.differentiableAt le_rfl) (axis j))
    |>.div (speedSq_deriv v (axis j)) hden
  have this₂ := ((ev_deriv v (axis j) i).const_mul (-2)).mul
    (scalar_fderiv ((profiles_smooth (n := 1) hv).2.differentiableAt le_rfl) (axis j))
    |>.div (speedSq_deriv v (axis j)) hden
  have hs₁ := this₁.congr_of_eventuallyEq (hl.mono fun t ht => (hnorm _ ht).1)
  have hs₂ := this₂.congr_of_eventuallyEq (hl.mono fun t ht => (hnorm _ ht).2)
  have Hd := profiles_smooth (n := 2) hv
  have h₁ := (scalar_fderiv (D_diff i Hd.1) (axis j)).unique hs₁
  have h₂ := (scalar_fderiv (D_diff i Hd.2) (axis j)).unique hs₂
  exact ⟨by simpa [D,hi0,hS] using h₁, by simpa [D,hi0,hS] using h₂⟩

private theorem force_diff {v : Point} (hv : v ≠ 0) : DifferentiableAt ℝ force v := by
  have hforce (w : Point) : acceleration (-1/2) (0,w) = force w := by
    rw [acceleration_at_zero, show (-2 * (-1/2) : ℝ) = 1 by norm_num, one_smul]
  rw [← show (fun w : Point => acceleration (-1/2) (0,w)) = force from funext hforce]
  exact ((acceleration_smooth_origin (n := 1) (-1/2) hv).differentiableAt le_rfl).comp v
    ((hasFDerivAt_const (0 : Point) v).prodMk (hasFDerivAt_id v)).differentiableAt

private theorem velocityCoeff_eq_force (a : ℝ) {x v : Point} (hx : x 2 = 0) (hx' : x 3 = 0)
    (hv : v ≠ 0) :
    velocityCoeff (acceleration a) (x,v) = a • fderiv ℝ force v := by
  have heq : (fun w => acceleration a (x,w)) = fun w => (-2*a : ℝ) • force w :=
    funext fun w => acceleration_eq_zero_of_normal_pos a x w hx hx'
  have hdet : (fundamental a x v).det ≠ 0 := by
    have H : fundamental a x v = 1 := by
      ext i j
      simp [fundamental,hx,hx',Matrix.one_apply,eq_comm]
    rw [H, Matrix.det_one]
    norm_num
  have hd : HasFDerivAt (acceleration a) (fderiv ℝ (acceleration a) (x,v)) (x,v) :=
    ((acceleration_smooth (n := 1) a (z := (x,v)) hv hdet).differentiableAt le_rfl).hasFDerivAt
  have ht : HasFDerivAt (fun w => (x,w)) (inr ℝ Point Point) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have H := (hd.comp v ht).fderiv
  change fderiv ℝ (fun w => acceleration a (x,w)) v =
    (fderiv ℝ (acceleration a) (x,v)).comp (inr ℝ Point Point) at H
  rw [heq, fderiv_const_smul (force_diff hv)] at H
  rw [velocityCoeff, ← H, smul_smul, show (-1/2 : ℝ)*(-2*a)=a by ring]

private theorem B_horizontal (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (w : Point) (i : Fin 4) :
    let v := horizontal x y
    velocityCoeff (acceleration a) (0,v) w i =
      a*((if i = 2 then fderiv ℝ reProfile v w else 0) +
         (if i = 3 then fderiv ℝ imProfile v w else 0) -
          (w 2 * D i reProfile v + w 3 * D i imProfile v)) := by
  dsimp only
  let v := horizontal x y
  have hv := horizontal_ne_zero h
  rw [velocityCoeff_eq_force a (by simp) (by simp) hv,ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  let vₜ (t : ℝ) := v+t • w
  have h₀ : vₜ 0 = v := by simp [vₜ]
  have h := profiles_smooth (n := 2) hv
  have hp (f : Point → ℝ) (hf : ContDiffAt ℝ 2 f v) (k : Fin 4) (hk : v k = 0) :
      HasDerivAt (fun t => vₜ t k * D i f (vₜ t)) (w k * D i f v) 0 := by
    simpa only [vₜ,zero_smul,add_zero,hk,zero_mul] using
      (ev_deriv v w k).mul (scalar_fderiv (D_diff i hf) w)
  have hr (p : Prop) [Decidable p] (f : Point → ℝ) (hf : ContDiffAt ℝ 2 f v) :
      HasDerivAt (fun t => if p then f (vₜ t) else 0) (if p then fderiv ℝ f v w else 0) 0 := by
    by_cases H : p
    · simpa only [if_pos H] using scalar_fderiv (hf.differentiableAt (by norm_num)) w
    · simpa only [if_neg H] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact (eval_fderiv (force_diff hv) w i).unique (((hr (i=2) reProfile h.1).add (hr (i=3) imProfile h.2)).sub
    ((hp reProfile h.1 2 (by simp [v,horizontal])).add (hp imProfile h.2 3 (by simp [v,horizontal]))))

private theorem normal_pos_block (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (p q : ℝ) :
    let v := horizontal x y
    let c := reProfile v
    let s := imProfile v
    normalPart (positionCoeff (acceleration a) (0,v) (normal p q)) =
      (-8*a^2*c*(c*p+s*q), -8*a^2*s*(c*p+s*q)) := by
  dsimp only
  let v := horizontal x y
  let c := reProfile v
  let s := imProfile v
  have h₂ := pos_accel_partial a (horizontal_ne_zero h) (normal p q) 2
  have h₃ := pos_accel_partial a (horizontal_ne_zero h) (normal p q) 3
  have hN (i j : Fin 4) (hi : i = 2 ∨ i = 3) :
      D j (D i reProfile) v = -2*((axis j : Point) i)*c ∧
      D j (D i imProfile) v = -2*((axis j : Point) i)*s := normal_hessian h i j hi
  change normalPart (positionCoeff (acceleration a) (0,v) (normal p q)) = _
  apply Prod.ext
  · change positionCoeff (acceleration a) (0,v) (normal p q) 2 = _
    rw [h₂,Fin.sum_univ_four, force_at_horizontal]
    rw [(hN 2 2 (Or.inl rfl)).1,(hN 2 2 (Or.inl rfl)).2,
      (hN 2 3 (Or.inl rfl)).1,(hN 2 3 (Or.inl rfl)).2]
    simp [normal,axis,Pi.single_apply]
    ring
  · change positionCoeff (acceleration a) (0,v) (normal p q) 3 = _
    rw [h₃,Fin.sum_univ_four, force_at_horizontal]
    rw [(hN 3 2 (Or.inr rfl)).1,(hN 3 2 (Or.inr rfl)).2,
      (hN 3 3 (Or.inr rfl)).1,(hN 3 3 (Or.inr rfl)).2]
    simp [normal,axis,Pi.single_apply]
    ring

private theorem profile_basis {x y : ℝ} (h : x^2+y^2=1) :
    let v := horizontal x y
    let jv := horizontal (-y) x
    let c := reProfile v
    let s := imProfile v
    reProfile v ^ 2 + imProfile v ^ 2 = 1 ∧
    fderiv ℝ reProfile v v = 2*c ∧ fderiv ℝ imProfile v v = 2*s ∧
    fderiv ℝ reProfile v jv = -4*s ∧ fderiv ℝ imProfile v jv = 4*c := by
  dsimp only
  let v := horizontal x y
  let jv := horizontal (-y) x
  have hv := horizontal_ne_zero h
  have hS : speedSq v = 1 := (horizontal_speed _ _).trans h
  have hr : reProfile v = realNum v := by change realNum v / speedSq v = _; rw [hS,div_one]
  have hi : imProfile v = imagNum v := by change imagNum v / speedSq v = _; rw [hS,div_one]
  have hsum : (∑ i, 2*v i*v i) = 2 := by
    simp [v,horizontal,Fin.sum_univ_four]
    linarith only [h]
  have hsumJ : (∑ i, 2*v i*jv i) = 0 := by
    simp [v,jv,horizontal,Fin.sum_univ_four]
    ring
  have H := profile_fderiv hv v
  have J := profile_fderiv hv jv
  rw [hS,hsum] at H
  rw [hS,hsumJ] at J
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hr,hi]
    have hn : realNum v^2 + imagNum v^2 = (x^2+y^2)^4 := by
      simp [realNum,imagNum,v,horizontal]
      ring
    rw [hn,h]
    norm_num
  · rw [H.1,hr]
    simp [realNumD,realNum,v,horizontal]
    ring
  · rw [H.2,hi]
    simp [imagNumD,imagNum,v,horizontal]
    ring
  · rw [J.1,hi]
    simp [realNumD,imagNum,v,jv,horizontal]
    ring
  · rw [J.2,hr]
    simp [imagNumD,realNum,v,jv,horizontal]
    ring

private theorem B_normal_vector (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (p q : ℝ) :
    let v := horizontal x y
    let jv := horizontal (-y) x
    let c := reProfile v
    let s := imProfile v
    velocityCoeff (acceleration a) (0,v) (normal p q) =
      (-2*a*(c*p+s*q) : ℝ) • v + (-4*a*((-s)*p+c*q) : ℝ) • jv := by
  dsimp only
  let v := horizontal x y
  let jv := horizontal (-y) x
  let c := reProfile v
  let s := imProfile v
  have hv := horizontal_ne_zero h
  obtain ⟨_,hRv,hIv,hRj,hIj⟩ := profile_basis h
  have h₀ : (axis 0 : Point) = x • v - y • jv := by
    ext i
    fin_cases i <;> simp [v,jv,horizontal,axis,Pi.single_apply,Pi.smul_apply,smul_eq_mul] <;> nlinarith only [h]
  have h₁ : (axis 1 : Point) = y • v + x • jv := by
    ext i
    fin_cases i <;> simp [v,jv,horizontal,axis,Pi.single_apply,Pi.smul_apply,smul_eq_mul] <;> nlinarith only [h]
  have hd₀ (f : Point → ℝ) :
      D 0 f v = x * fderiv ℝ f v v - y * fderiv ℝ f v jv := by
    simp [D,h₀,map_smul,smul_eq_mul]
  have hd₁ (f : Point → ℝ) :
      D 1 f v = y * fderiv ℝ f v v + x * fderiv ℝ f v jv := by
    simp [D,h₁,map_smul,smul_eq_mul]
  have hn (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      D i reProfile v = 0 ∧ D i imProfile v = 0 := by
    obtain ⟨hr₂,hr₃,hi₂,hi₃⟩ := normalD hv
    rcases hi with hi | hi
    · rw [hi,hr₂,hi₂]
      simp [v,horizontal]
    · rw [hi,hr₃,hi₃]
      simp [v,horizontal]
  have hN := profile_normal hv p q
  ext i
  fin_cases i
  · change velocityCoeff (acceleration a) (0,v) (normal p q) 0 = _
    rw [B_horizontal a h,hd₀,hd₀,hRv,hIv,hRj,hIj]
    simp [normal,Pi.smul_apply,smul_eq_mul,v,jv,horizontal]
    ring
  · change velocityCoeff (acceleration a) (0,v) (normal p q) 1 = _
    rw [B_horizontal a h,hd₁,hd₁,hRv,hIv,hRj,hIj]
    simp [normal,Pi.smul_apply,smul_eq_mul,v,jv,horizontal]
    ring
  · change velocityCoeff (acceleration a) (0,v) (normal p q) 2 = _
    rw [B_horizontal a h,hN.1,hN.2,(hn 2 (Or.inl rfl)).1,(hn 2 (Or.inl rfl)).2]
    simp [normal,v,jv,horizontal,Pi.smul_apply]
  · change velocityCoeff (acceleration a) (0,v) (normal p q) 3 = _
    rw [B_horizontal a h,hN.1,hN.2,(hn 3 (Or.inr rfl)).1,(hn 3 (Or.inr rfl)).2]
    simp [normal,v,jv,horizontal,Pi.smul_apply]

private theorem neg_B_sq_normal (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (p q : ℝ) :
    let v := horizontal x y
    let c := reProfile v
    let s := imProfile v
    normalPart (-(((velocityCoeff (acceleration a) (0,v))^2) (normal p q))) =
      (4*a^2*c*(c*p+s*q) + 16*a^2*(-s)*((-s)*p+c*q),
       4*a^2*s*(c*p+s*q) + 16*a^2*c*((-s)*p+c*q)) := by
  dsimp only
  let v := horizontal x y
  let jv := horizontal (-y) x
  let c := reProfile v
  let s := imProfile v
  let B := velocityCoeff (acceleration a) (0,v)
  have hb : B (normal p q) = (-2*a*(c*p+s*q) : ℝ) • v + (-4*a*((-s)*p+c*q) : ℝ) • jv :=
    B_normal_vector a h p q
  obtain ⟨_,hRv,hIv,hRj,hIj⟩ := profile_basis h
  have hBv₂ : B v 2 = a*(2*c) := by
    rw [B_horizontal a h]
    rw [hRv]
    simp [v,jv,c,s,horizontal]

  have hBv₃ : B v 3 = a*(2*s) := by
    rw [B_horizontal a h]
    rw [hIv]
    simp [v,jv,c,s,horizontal]

  have hBj₂ : B jv 2 = a*(-4*s) := by
    rw [B_horizontal a h]
    rw [hRj]
    simp [v,jv,c,s,horizontal]

  have hBj₃ : B jv 3 = a*(4*c) := by
    rw [B_horizontal a h]
    rw [hIj]
    simp [v,jv,c,s,horizontal]

  simp only [pow_two, ContinuousLinearMap.mul_apply]
  change normalPart (-(B (B (normal p q)))) = _
  rw [hb,map_add,map_smul,map_smul]
  simp only [normalPart,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hBv₂,hBv₃,hBj₂,hBj₃]
  apply Prod.ext <;> ring

private def normalDot (v w : Point) : ℝ := v 2*w 2 + v 3*w 3
private def profilesN (v : Point) : Point := normal (reProfile v) (imProfile v)

private theorem force_normal_formula {v : Point} (hv : v ≠ 0) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    force v i = profilesN v i + 2*v i*normalDot v (profilesN v)/speedSq v := by
  obtain ⟨hr₂,hr₃,hi₂,hi₃⟩ := normalD hv
  rcases hi with hi | hi
  · subst i
    simp [force,hr₂,hi₂,profilesN,normal,normalDot]
    ring
  · subst i
    simp [force,hr₃,hi₃,profilesN,normal,normalDot]
    ring

private theorem profilesN_deriv {v : Point} (hv : v ≠ 0) (p q : ℝ) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    let n := normal p q
    HasDerivAt (fun t : ℝ => profilesN (v+t • n) i)
      (-2*normalDot v n*profilesN v i/speedSq v) 0 := by
  dsimp only
  obtain ⟨hr,hs⟩ := profile_normal hv p q
  have h := profiles_smooth (n := 1) hv
  rcases hi with hi | hi
  · subst i
    change HasDerivAt (fun t : ℝ => reProfile (v+t • normal p q))
      (-2*(v 2*p+v 3*q)*reProfile v / speedSq v) 0
    rw [← hr]
    exact scalar_fderiv (h.1.differentiableAt le_rfl) (normal p q)
  · subst i
    change HasDerivAt (fun t : ℝ => imProfile (v+t • normal p q))
      (-2*(v 2*p+v 3*q)*imProfile v / speedSq v) 0
    rw [← hs]
    exact scalar_fderiv (h.2.differentiableAt le_rfl) (normal p q)

private theorem normal_force_deriv {v : Point} (hv : v ≠ 0) (p q : ℝ) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    let n := normal p q
    let N := profilesN v
    let A := normalDot v n
    let B := normalDot v N
    let C := normalDot n N
    let d := speedSq v
    fderiv ℝ force v n i =
      -2*A*N i/d + 2*n i*B/d + 2*v i*C/d - 8*v i*A*B/d^2 := by
  dsimp only
  let n := normal p q
  let N := profilesN v
  let A := normalDot v n
  let B := normalDot v N
  let C := normalDot n N
  let d := speedSq v
  let w (t : ℝ) := v + t • n
  have hzero : w 0 = v := by simp [w]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, w t ≠ 0 := by
    have hh : ContinuousAt w 0 := (line_deriv v n).continuousAt
    exact hh.tendsto.eventually (isOpen_ne.mem_nhds (by rwa [hzero]))
  have hden : HasDerivAt (fun t => speedSq (w t)) (2*A) 0 := by
    convert speedSq_deriv v n using 1
    simp [A,n,normal,normalDot,Fin.sum_univ_four]
    ring
  have hnd (j : Fin 4) (hj : j = 2 ∨ j = 3) :
      HasDerivAt (fun t => profilesN (w t) j) (-2*A*N j/d) 0 :=
    profilesN_deriv hv p q hj
  have hb : HasDerivAt (fun t => normalDot (w t) (profilesN (w t)))
      (C-2*A*B/d) 0 := by
    have h₂ := (ev_deriv v n 2).mul (hnd 2 (Or.inl rfl))
    have h₃ := (ev_deriv v n 3).mul (hnd 3 (Or.inr rfl))
    have H := h₂.add h₃
    change HasDerivAt _ _ _ at H
    rw [show v+(0 : ℝ) • n = v by simp, hzero] at H
    convert H using 1
    dsimp [B,C,N,normalDot]
    ring
  have hd : speedSq (w 0) ≠ 0 := by rw [hzero]; exact (speedSq_pos hv).ne'
  have hf := ((hnd i hi).add
    ((((ev_deriv v n i).const_mul 2).mul hb).div hden hd)).congr_of_eventuallyEq
      (hnear.mono fun t ht => force_normal_formula ht hi)
  rw [(eval_fderiv (force_diff hv) n i).unique hf]
  have hd' : d ≠ 0 := (speedSq_pos hv).ne'
  change _ = -2*A*N i/d + 2*n i*B/d + 2*v i*C/d - 8*v i*A*B/d^2
  simp only [hzero,zero_smul,add_zero]
  change -2*A*N i/d + ((2*n i*B + 2*v i*(C-2*A*B/d))*d - (2*v i*B)*(2*A))/d^2 = _
  field_simp
  ring

private theorem transverse_velocity_part (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (p q : ℝ)
    (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    let v := horizontal x y
    let n := normal p q
    let c := profilesN v
    let k := (-2*a : ℝ) • c
    let w (t : ℝ) := v+t • k
    HasDerivAt (fun t : ℝ => velocityCoeff (acceleration a) ((t • v),w t) n i)
      (-4*a^2*n i) 0 := by
  dsimp only
  let v := horizontal x y
  let n := normal p q
  let c := profilesN v
  let k := (-2*a : ℝ) • c
  let w (t : ℝ) := v+t • k
  let d (t : ℝ) := 1+t^2*(k 2^2+k 3^2)
  let A := normalDot k n
  let B := normalDot k c
  let C := normalDot n c
  have hv := horizontal_ne_zero h
  have hS : speedSq v = 1 := (horizontal_speed _ _).trans h
  have hunit : normalDot c c = 1 := by
    have hh := (profile_basis h).1
    change reProfile v^2+imProfile v^2 = 1 at hh
    simpa [c,profilesN,normalDot,normal,pow_two] using hh
  have hB : B = -2*a := by
    change normalDot ((-2*a : ℝ) • c) c = _
    simp only [normalDot,Pi.smul_apply,smul_eq_mul]
    change c 2*c 2+c 3*c 3 = 1 at hunit
    linear_combination (-2*a)*hunit
  have hA : A = (-2*a)*C := by
    simp only [A,C,k,normalDot,Pi.smul_apply,smul_eq_mul]
    ring
  have hw (t : ℝ) : w t = ![x,y,t*k 2,t*k 3] := by
    ext j
    fin_cases j <;> simp [w,k,c,v,profilesN,normal,horizontal,Pi.smul_apply,smul_eq_mul]
  have hd (t : ℝ) : speedSq (w t) = d t := by
    rw [hw]
    simp [speedSq,Fin.sum_univ_four,d]
    linear_combination h
  have hN (t : ℝ) : profilesN (w t) = (d t)⁻¹ • c := by
    have hr : reProfile (w t) = reProfile v / d t := by
      unfold reProfile
      rw [hd,hS,div_one,hw]
      rfl
    have hs : imProfile (w t) = imProfile v / d t := by
      unfold imProfile
      rw [hd,hS,div_one,hw]
      rfl
    ext j
    fin_cases j <;> simp [profilesN,normal,c,hr,hs,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hin (t : ℝ) : w t i = t*k i := by
    rcases hi with hi | hi <;> simp [hw,hi]
  have hd_pos (t : ℝ) : 0 < d t := by dsimp [d]; positivity
  let R := -2*A*c i + 2*n i*B + 2*k i*C
  let S := -8*k i*A*B
  have he (t : ℝ) : velocityCoeff (acceleration a) (t • v,w t) n i =
      a*(t*R/(d t)^2 + t^3*S/(d t)^3) := by
    have ht : w t ≠ 0 := by
      intro hz
      have H := hd t
      rw [hz,show speedSq (0 : Point) = 0 by simp [speedSq]] at H
      exact (hd_pos t).ne' H.symm
    rw [velocityCoeff_eq_force a (by simp [v,horizontal,Pi.smul_apply])
      (by simp [v,horizontal,Pi.smul_apply]) ht,ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      normal_force_deriv ht p q hi]
    rw [hN,hd,hin]
    dsimp [R,S,A,B,C]
    simp only [normalDot,hw,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
    field_simp [(hd_pos t).ne']
    ring
  change HasDerivAt (fun t : ℝ => velocityCoeff (acceleration a) (t • v,w t) n i) (-4*a^2*n i) 0
  simp_rw [he]
  have hd' : HasDerivAt d 0 0 := by
    simpa [d] using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (k 2^2+k 3^2)).const_add 1
  have h₂ := ((hasDerivAt_id (0 : ℝ)).mul_const R).div (hd'.pow 2) (pow_ne_zero _ (hd_pos 0).ne')
  have h₄ := (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const S).div (hd'.pow 3)
    (pow_ne_zero _ (hd_pos 0).ne')
  have hR : a*R = -4*a^2*n i := by
    dsimp [R]
    rw [hA,hB]
    dsimp [k]
    ring
  rw [← hR]
  simpa [d] using (h₂.add h₄).const_mul a

private theorem normal_Bdot (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (p q : ℝ) :
    let v := horizontal x y
    let F := acceleration a
    normalPart (-(fderiv ℝ (velocityCoeff F) (0,v) (spray F (0,v)) (normal p q))) =
      (4*a^2*p,4*a^2*q) := by
  dsimp only
  let v := horizontal x y
  let F := acceleration a
  let k := (-2*a : ℝ) • profilesN v
  let n := normal p q
  have hv := horizontal_ne_zero h
  have hF0 : F (0,v) = k := by
    rw [show F (0,v) = acceleration a (0,horizontal x y) from rfl,acceleration_at_zero,force_at_horizontal]
    rfl
  have hB : DifferentiableAt ℝ (velocityCoeff F) (0,v) := by
    unfold velocityCoeff
    exact (((compL ℝ Point Phase Point).flip (inr ℝ Point Point)).differentiableAt.comp _
      (((acceleration_smooth_origin (n := 2) a hv).fderiv_right (m := 1)
        (by norm_num)).differentiableAt le_rfl)).const_smul _
  have ht : HasDerivAt (fun t : ℝ => (t • v,v+t • k)) (v,k) 0 := by
    have hh : HasDerivAt (fun t : ℝ => ((0,v) : Phase)+t • (v,k)) (v,k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v,k)).const_add (0,v)
    simpa only [Prod.smul_mk,Prod.mk_add_mk,zero_add] using hh
  have hBd : HasFDerivAt (velocityCoeff F) (fderiv ℝ (velocityCoeff F) (0,v))
      ((0 : ℝ) • v,v+(0 : ℝ) • k) := by simpa using hB.hasFDerivAt
  have hd := hBd.comp_hasDerivAt 0 ht
  have hh (i : Fin 4) : HasDerivAt (fun t : ℝ => velocityCoeff F (t • v,v+t • k) n i)
      (fderiv ℝ (velocityCoeff F) (0,v) (v,k) n i) 0 := by
    let T : End Point →L[ℝ] ℝ := (ev i).comp (ContinuousLinearMap.apply ℝ Point n)
    have hT : HasFDerivAt T T (velocityCoeff F ((0 : ℝ) • v,v+(0 : ℝ) • k)) := T.hasFDerivAt
    exact hT.comp_hasDerivAt 0 hd
  have h₂ := (hh 2).unique (transverse_velocity_part a h p q 2 (Or.inl rfl))
  have h₃ := (hh 3).unique (transverse_velocity_part a h p q 3 (Or.inr rfl))
  change normalPart (-(fderiv ℝ (velocityCoeff F) (0,v) (v,F (0,v)) n)) = _
  rw [hF0]
  apply Prod.ext
  · change -(fderiv ℝ (velocityCoeff F) (0,v) (v,k) n 2) = _
    rw [h₂]
    simp [normal]
  · change -(fderiv ℝ (velocityCoeff F) (0,v) (v,k) n 3) = _
    rw [h₃]
    simp [normal]

/-- The normal compression of the coordinate curvature of the actual
coupled quartic spray at a horizontal unit velocity. -/
theorem actual_normal_curvature_block (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) (p q : ℝ) :
    let v := horizontal x y
    let c := reProfile v
    let s := imProfile v
    normalPart (curvature (acceleration a) (0,v) (normal p q)) =
      (20*a^2*(-s)*((-s)*p+c*q),20*a^2*c*((-s)*p+c*q)) := by
  dsimp only
  let v := horizontal x y
  let n := normal p q
  let F := acceleration a
  have hP := normal_pos_block a h p q
  have hT := normal_Bdot a h p q
  have hS := neg_B_sq_normal a h p q
  let c := reProfile v
  let s := imProfile v
  have hunit : c^2+s^2=1 := (profile_basis h).1
  have hAlg := KKM.CoupledQuarticDescent.normal_block hunit a p q
  have hP' (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      positionCoeff F (0,v) n i = -8*a^2*(profilesN v i)*(c*p+s*q) := by
    rcases hi with hi | hi
    · subst i
      exact congrArg Prod.fst hP
    · subst i
      exact congrArg Prod.snd hP
  apply Prod.ext
  · change curvature F (0,v) n 2 = _
    simp only [curvature, ContinuousLinearMap.sub_apply, Pi.sub_apply]
    have ht := congrArg Prod.fst hT
    have hs := congrArg Prod.fst hS
    change -(fderiv ℝ (velocityCoeff F) (0,v) (spray F (0,v)) n 2) = _ at ht
    change -(((velocityCoeff F (0,v))^2) n 2) = _ at hs
    have h₂ := congrArg Prod.fst hAlg
    change _ = _ at h₂
    rw [hP' 2 (Or.inl rfl)]
    change _ = 20*a^2*(-s)*((-s)*p+c*q)
    change _ = 4*a^2*p at ht
    change _ = 4*a^2*c*(c*p+s*q)+16*a^2*(-s)*((-s)*p+c*q) at hs
    change _ = 20*a^2*(-s)*((-s)*p+c*q) at h₂
    change -8*a^2*c*(c*p+s*q) -
      fderiv ℝ (velocityCoeff F) (0,v) (spray F (0,v)) n 2 -
      ((velocityCoeff F (0,v))^2) n 2 = _
    linear_combination h₂ + ht + hs
  · change curvature F (0,v) n 3 = _
    simp only [curvature, ContinuousLinearMap.sub_apply, Pi.sub_apply]
    have ht := congrArg Prod.snd hT
    have hs := congrArg Prod.snd hS
    change -(fderiv ℝ (velocityCoeff F) (0,v) (spray F (0,v)) n 3) = _ at ht
    change -(((velocityCoeff F (0,v))^2) n 3) = _ at hs
    have h₃ := congrArg Prod.snd hAlg
    rw [hP' 3 (Or.inr rfl)]
    change _ = 20*a^2*c*((-s)*p+c*q)
    change _ = 4*a^2*q at ht
    change _ = 4*a^2*s*(c*p+s*q)+16*a^2*c*((-s)*p+c*q) at hs
    change _ = 20*a^2*c*((-s)*p+c*q) at h₃
    change -8*a^2*s*(c*p+s*q) -
      fderiv ℝ (velocityCoeff F) (0,v) (spray F (0,v)) n 3 -
      ((velocityCoeff F (0,v))^2) n 3 = _
    linear_combination h₃ + ht + hs

/-- At a direction of nonpositive height gap, the infinitesimal evolution
of the first normal support has a nonzero second normal component. -/
theorem quartic_normal_cross_ne_zero {a x y : ℝ} (ha : a ≠ 0) (h : x^2+y^2=1)
    (hg : KKM.CoupledQuarticDescent.gap (2*x*y) ≤ 0) :
    curvature (acceleration a) (0,horizontal x y) (normal 0 1) 2 ≠ 0 := by
  intro he
  let v := horizontal x y
  let c := reProfile v
  let s := imProfile v
  have hc : c = 1-2*(2*x*y)^2 := by
    have hS := (horizontal_speed x y).trans h
    change realNum v/speedSq v = _
    rw [hS,div_one]
    simp [v,realNum,horizontal]
    linear_combination (x^2+y^2+1)*h
  have hs : s = 2*(2*x*y)*(x^2-y^2) := by
    have hS := (horizontal_speed x y).trans h
    change imagNum v/speedSq v = _
    rw [hS,div_one]
    change 4*x*y*(x^2-y^2) = _
    ring
  have hp := congrArg Prod.fst (actual_normal_curvature_block a h 0 1)
  change curvature (acceleration a) (0,v) (normal 0 1) 2 = 20*a^2*(-s)*((-s)*0+c*1) at hp
  rw [he] at hp
  have hcs : c*s = 0 := by
    have h' : (20*a^2)*(c*s) = 0 := by linear_combination hp
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
  have hxy : (2*x*y)^2+(x^2-y^2)^2=1 := by
    linear_combination (x^2+y^2+1)*h
  have hchar : (1-2*(2*x*y)^2)*(2*(2*x*y)*(x^2-y^2))=0 := by rwa [hc,hs] at hcs
  exact (not_lt_of_ge hg) (KKM.CoupledQuarticDescent.positive_at_characteristic hxy hchar)

theorem quartic_height_gap (a : ℝ) {x y : ℝ} (h : x^2+y^2=1) :
    a*(17/16-(3/2)*x*y) - a*reProfile (horizontal x y) =
      a*KKM.CoupledQuarticDescent.gap (2*x*y) := by
  have hS := (horizontal_speed x y).trans h
  unfold reProfile KKM.CoupledQuarticDescent.gap
  rw [hS,div_one]
  simp [horizontal]
  linear_combination (-a)*(x^2+y^2+1)*h

/-- The curvature exponential moves the first normal covector out of its
line for at least one nonnegative time whenever the height gap is nonpositive. -/
theorem quartic_exponential_moves_support {a x y : ℝ} (ha : a ≠ 0)
    (h : x^2+y^2=1) (hg : KKM.CoupledQuarticDescent.gap (2*x*y) ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧
      NormedSpace.exp ℝ (t • curvature (acceleration a) (0,horizontal x y)) (normal 0 1) 2 ≠ 0 := by
  let R := curvature (acceleration a) (0,horizontal x y)
  let N := normal 0 1
  by_contra! hn
  have hEq : Set.EqOn (fun t : ℝ => (NormedSpace.exp ℝ (t • R)) N 2) (fun _ => 0) (Ici 0) :=
    fun t ht => hn t ht
  let T : End Point →L[ℝ] ℝ := (ev 2).comp (ContinuousLinearMap.apply ℝ Point N)
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • R)) R 0 := by
    simpa using hasDerivAt_exp_smul_const R (0 : ℝ)
  have hT : HasFDerivAt T T (NormedSpace.exp ℝ ((0 : ℝ) • R)) := T.hasFDerivAt
  have hd' := (hT.comp_hasDerivAt 0 hd).hasDerivWithinAt (s := Ici 0)
  have hc := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr hEq (hEq left_mem_Ici)
  have hz : R N 2 = 0 := (uniqueDiffOn_Ici 0 0 left_mem_Ici).eq_deriv (Ici (0 : ℝ)) hd' hc
  exact quartic_normal_cross_ne_zero ha h hg hz

end
end KKM.CoupledQuarticSpray
