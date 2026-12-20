import SprayTwoComponentControl
import ShortGeodesicChange

/-! A tilted triple for the two-component cutoff spray. -/

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology

namespace KKM.SprayTiltedControl

open CoupledQuarticSpray ShortGeodesicChart SixthHarmonicContact
open SprayQuadraticLocalization
open SprayTwoComponentControl (normalProfile acceleration_smooth acceleration_homogeneous)
open private cutoff line_fderiv from SixthHarmonicContact
open private ev from CoupledQuarticCurvature
open private normalLift quarticEven from SprayTwoComponentControl
open private controlProfile from SprayQuadraticNonattainment
open private velocityCoeff_differentiable from CoupledQuarticSpray

noncomputable section

private def c : ℝ := (Real.sqrt 2)⁻¹
private theorem c_sq : c^2 = 1/2 := by
  rw [c,inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num
private theorem c_ne : c ≠ 0 := by
  intro h
  have hc := c_sq
  norm_num [h] at hc

def v (a b : ℝ) : Point := ![c,c,a,b]
def q : Point := ![-c,c,0,0]
private def n (a b : ℝ) : Point := ![0,0,a,b]

def argument (t a b : ℝ) : ℝ := 4*((1+t^2)/(1+t^2+a^2+b^2))-1
def chi (x : ℝ) : ℝ := Real.smoothTransition x
def f (w : ℝ) : ℝ := chi (argument 0 0 w)
private def k (a b t : ℝ) : ℝ := chi (argument t a b)
private def p (t : ℝ) : ℝ := (1-t)*(1+t)^3/(4*(1+t^2))
private def e (t : ℝ) : ℝ := (1-t^2)^2/(4*(1+t^2))

private theorem v_ne (a b : ℝ) : v a b ≠ 0 :=
  fun h => c_ne (congrFun h 0)

private theorem horizontal_line (a b t : ℝ) : horizontalSq (v a b+t • q) = 1+t^2 := by
  change (c+t*(-c))^2+(c+t*c)^2 = _
  calc
    _ = 2*c^2*(1+t^2) := by ring
    _ = _ := by rw [c_sq]; ring

private theorem cutoff_line (a b t : ℝ) : cutoff (v a b+t • q) = k a b t := by
  have h : speedSq (v a b+t • q) = horizontalSq (v a b+t • q)+a^2+b^2 := by
    simp [speedSq,horizontalSq,Fin.sum_univ_four,v,q,Matrix.cons_val_three]
  rw [cutoff,h,horizontal_line]
  rfl

private theorem profile_line (a b t : ℝ) : normalProfile (v a b+t • q) = n (p t) (e t) := by
  have hh := horizontal_line a b t
  ext i
  fin_cases i
  · rfl
  · rfl
  · change (c+t*(-c))*(c+t*c)^3 / horizontalSq (v a b+t • q) = p t
    rw [hh]
    unfold p
    rw [show (c+t*(-c))*(c+t*c)^3 = (c^2)^2*((1-t)*(1+t)^3) by ring,c_sq]
    rw [mul_div_assoc,div_mul_eq_div_div]
    ring
  · change (c+t*(-c))^2*(c+t*c)^2 / horizontalSq (v a b+t • q) = e t
    rw [hh]
    unfold e
    rw [show (c+t*(-c))^2*(c+t*c)^2 = (c^2)^2*(1-t^2)^2 by ring,c_sq]
    rw [mul_div_assoc,div_mul_eq_div_div]
    ring

private theorem n_smul (t a b : ℝ) : t • n a b = n (t*a) (t*b) := by
  ext i
  fin_cases i <;> simp [n,Matrix.cons_val_three]

private theorem acceleration_line (x : Point) (a b t : ℝ) :
    SprayTwoComponentControl.acceleration (x,v a b+t • q) = n ((-2)*k a b t*p t) ((-2)*k a b t*e t) := by
  simp only [SprayTwoComponentControl.acceleration,cutoff_line,profile_line,n_smul,mul_assoc]

private theorem k_smooth (a b : ℝ) : ContDiff ℝ ∞ (k a b) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (1+t^2)/(1+t^2+a^2+b^2)) :=
    (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 1+t^2)).div (by fun_prop) (fun t => by positivity)
  exact Real.smoothTransition.contDiff.comp (((contDiff_const (c := (4 : ℝ))).mul h).sub contDiff_const)

private theorem p_deriv : HasDerivAt p (1/2) 0 := by
  have h : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  convert (((h.const_sub 1).mul ((h.const_add 1).pow 3)).div
    (((h.pow 2).const_add 1).const_mul 4) (by norm_num)) using 1; norm_num [p]

private theorem e_deriv : HasDerivAt e 0 0 := by
  have h : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  convert (((h.pow 2).const_sub 1).pow 2).div
    (((h.pow 2).const_add 1).const_mul 4) (by norm_num) using 1; norm_num [e]

private theorem argument_deriv (a b t : ℝ) :
    HasDerivAt (fun s => argument s a b)
      (8*(a^2+b^2)*t/(1+t^2+a^2+b^2)^2) t := by
  have h : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have u := (h.pow 2).const_add 1
  have hd : (1+t^2+a^2+b^2) ≠ 0 := by positivity
  convert ((u.div ((u.add_const (a^2)).add_const (b^2)) hd).const_mul 4).sub_const 1 using 1
  field_simp
  ring

private theorem k_deriv (a b t : ℝ) :
    HasDerivAt (k a b)
      (deriv chi (argument t a b) * (8*(a^2+b^2)*t/(1+t^2+a^2+b^2)^2)) t := by
  have h : DifferentiableAt ℝ chi (argument t a b) :=
    Real.smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)
  exact h.hasDerivAt.comp t (argument_deriv a b t)

private theorem k_deriv_zero (a b : ℝ) : HasDerivAt (k a b) 0 0 := by
  simpa using k_deriv a b 0

private theorem n_deriv {g h : ℝ → ℝ} {u d : ℝ}
    (hg : HasDerivAt g u 0) (hh : HasDerivAt h d 0) :
    HasDerivAt (fun t => n (g t) (h t)) (n u d) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hg
  · exact hh

private theorem velocity_q (x : Point) (a b : ℝ) :
    velocityCoeff SprayTwoComponentControl.acceleration (x,v a b) q = n (k a b 0/2) 0 := by
  have h := line_fderiv ((acceleration_smooth (z := (x,v a b)) (v_ne a b)).differentiableAt (by simp))
    ((0 : Point),q)
  have hd := n_deriv (((k_deriv_zero a b).const_mul (-2)).mul p_deriv)
    (((k_deriv_zero a b).const_mul (-2)).mul e_deriv)
  simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,acceleration_line] at h
  have he := h.unique hd
  change (-1/2 : ℝ) • fderiv ℝ SprayTwoComponentControl.acceleration (x,v a b) (0,q) = _
  rw [he,n_smul]
  ring_nf

local notation "A" => SprayTwoComponentControl.acceleration

private theorem normal_k_deriv (w da db : ℝ) :
    HasDerivAt (fun s => k (s*da) (w+s*db) 0)
      (deriv chi (argument 0 0 w) * (-8*w/(1+w^2)^2) * db) 0 := by
  have h : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hu := ((((h.mul_const da).pow 2).add (((h.mul_const db).const_add w).pow 2)).const_add 1)
  have hb' : 1 + (((0 : ℝ)*da)^2 + (w+0*db)^2) ≠ 0 := by positivity
  have hx : HasDerivAt (fun s => argument 0 (s*da) (w+s*db)) (-8*w/(1+w^2)^2*db) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (4 : ℝ)).div hu hb').sub_const 1) using 1
    · funext s
      simp [argument]
      ring
    · simp only [zero_mul,one_mul,add_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,
        zero_add,mul_zero,zero_sub]
      ring
  have hc : DifferentiableAt ℝ chi (argument 0 0 w) :=
    Real.smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)
  have hc' : HasDerivAt chi (deriv chi (argument 0 0 w)) (argument 0 (0*da) (w+0*db)) := by
    simpa using hc.hasDerivAt
  simpa only [k,Function.comp_def,mul_assoc] using hc'.comp 0 hx

private theorem eq_v_normal (w da db t : ℝ) :
    v 0 w+t • n da db = v (t*da) (w+t*db) := by
  ext i
  fin_cases i <;> simp [n,v,Matrix.cons_val_three]

private theorem acceleration_axis (x : Point) (w : ℝ) :
    A (x,v 0 w) = n (-f w/2) (-f w/2) := by
  simpa only [zero_smul,add_zero] using
    (acceleration_line x 0 w 0).trans (by norm_num [p,e,k,f]; ring_nf)

private theorem position_zero (x : Point) (w : ℝ) :
    positionCoeff A (x,v 0 w) q = 0 := by
  have h := line_fderiv ((acceleration_smooth (z := (x,v 0 w)) (v_ne 0 w)).differentiableAt (by simp)) (q,0)
  simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,acceleration_axis] at h
  have he := h.unique (hasDerivAt_const (0 : ℝ) (n (-f w/2) (-f w/2)))
  change -(fderiv ℝ A (x,v 0 w) (q,0)) = 0
  simp [he]

private theorem velocity_sq_zero (x : Point) (w : ℝ) :
    (velocityCoeff A (x,v 0 w)^2) q = 0 := by
  have h := line_fderiv ((acceleration_smooth (z := (x,v 0 w)) (v_ne 0 w)).differentiableAt (by simp))
    ((0 : Point),n (f w/2) 0)
  have he (t : ℝ) : A ((x,v 0 w) + t • ((0 : Point),n (f w/2) 0)) =
      n ((-2)*k (t*(f w/2)) w 0 * (1/4)) ((-2)*k (t*(f w/2)) w 0 * (1/4)) := by
    simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,eq_v_normal,mul_zero,
      zero_smul,show p 0 = 1/4 by norm_num [p],show e 0 = 1/4 by norm_num [e]]
      using acceleration_line x (t*(f w/2)) w 0
  simp_rw [he] at h
  have hd : HasDerivAt (fun t : ℝ => k (t*(f w/2)) w 0) 0 0 := by
    simpa using normal_k_deriv w (f w/2) 0
  have h' := n_deriv ((hd.const_mul (-2)).mul_const (1/4)) ((hd.const_mul (-2)).mul_const (1/4))
  have hz := h.unique h'
  change velocityCoeff A (x,v 0 w) (velocityCoeff A (x,v 0 w) q) = 0
  rw [velocity_q]
  change (-1/2 : ℝ) • fderiv ℝ A (x,v 0 w) (0,n (f w/2) 0) = 0
  rw [hz]
  ext i
  fin_cases i <;> norm_num [n,Matrix.cons_val_three]

/-- The transverse component for the actual autonomous acceleration. -/
theorem jacobi_formula (w : ℝ) :
    curvature A (0,v 0 w) q 2 =
      f w * (deriv chi (argument 0 0 w) * (-8*w/(1+w^2)^2))/4 := by
  let z : Phase := (0,v 0 w)
  let d : ℝ := -f w/2
  let D : Phase := (v 0 w,n d d)
  have hD : spray A z = D := by simp [z,D,d,spray,acceleration_axis]
  have hd := line_fderiv
    (velocityCoeff_differentiable ((acceleration_smooth (z := z) (v_ne 0 w)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))) D
  have he := (ContinuousLinearMap.apply ℝ Point q).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => velocityCoeff A (z+t • D) q)
    (fderiv ℝ (velocityCoeff A) z D q) 0 at he
  have hp (t : ℝ) : velocityCoeff A (z+t • D) q =
      n (k (t*d) (w+t*d) 0 / 2) 0 := by
    simp only [z,D,Prod.mk_add_mk,Prod.smul_mk,eq_v_normal,velocity_q]
  simp_rw [hp] at he
  have h := he.unique (n_deriv ((normal_k_deriv w d d).div_const 2) (hasDerivAt_const _ 0))
  change (curvature A z q) 2 = _
  rw [curvature]
  simp only [sub_apply,hD,h,Pi.sub_apply]
  rw [show positionCoeff A z q = 0 from position_zero 0 w,
    show (velocityCoeff A z ^ 2) q = 0 from velocity_sq_zero 0 w]
  change 0 - (deriv chi (argument 0 0 w) * (-8*w/(1+w^2)^2) * d / 2) - 0 = _
  dsimp [d]
  ring


private theorem deriv_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_succ_iff_deriv.mp (by simpa using hg : ContDiff ℝ (∞+1) g)).2.2

private theorem diff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) : DifferentiableAt ℝ g t :=
  (hg.differentiable (by simp)) t

private theorem third_t_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv 3 (fun t => t*g t) 0 = 3*deriv (deriv g) 0 := by
  have h₁ : deriv (fun t => t*g t) = fun t => g t+t*deriv g t := by
    funext t
    simpa using ((hasDerivAt_id t).mul (diff hg t).hasDerivAt).deriv
  have hg' := deriv_smooth hg
  have h₂ : deriv (fun t => g t+t*deriv g t) = fun t => 2*deriv g t+t*deriv (deriv g) t := by
    funext t
    have he := ((diff hg t).hasDerivAt.add ((hasDerivAt_id t).mul (diff hg' t).hasDerivAt)).deriv
    simp only [id_eq] at he
    rw [he]
    ring
  have h₃ := (((diff hg' 0).hasDerivAt.const_mul 2).add
    ((hasDerivAt_id (0 : ℝ)).mul (diff (deriv_smooth hg') 0).hasDerivAt)).deriv
  simp only [id_eq] at h₃
  rw [show (3 : ℕ) = 2+1 by decide,iteratedDeriv_succ,show (2 : ℕ) = 1+1 by decide,
    iteratedDeriv_succ,iteratedDeriv_one,h₁,h₂,h₃]
  simp only [id_eq,one_mul,zero_mul,add_zero]
  ring

private theorem third_even {g : ℝ → ℝ} (h : ∀ t, g (-t) = g t) : iteratedDeriv 3 g 0 = 0 := by
  have he := iteratedDeriv_comp_neg 3 g (0 : ℝ)
  rw [show (fun t => g (-t)) = g from funext h] at he
  norm_num at he
  linarith

private def b (t : ℝ) : ℝ := (1-t^2)/(2*(1+t^2))
private def j (w t : ℝ) : ℝ :=
  deriv chi (argument t 0 w) * (8*w^2/(1+t^2+w^2)^2)

private theorem b_smooth : ContDiff ℝ ∞ b := by
  unfold b
  exact (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 1-t^2)).div (by fun_prop) (fun t => by positivity)

private theorem b_deriv (t : ℝ) : HasDerivAt b (-2*t/(1+t^2)^2) t := by
  have h : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  convert (((h.pow 2).const_sub 1).div (((h.pow 2).const_add 1).const_mul 2)
    (by positivity)) using 1
  field_simp; ring

private theorem b_second : deriv (deriv b) 0 = -2 := by
  rw [show deriv b = fun t => t*(-2/(1+t^2)^2) by
    funext t
    rw [(b_deriv t).deriv]
    ring]
  have h : ContDiff ℝ ∞ (fun t : ℝ => -2/(1+t^2)^2) :=
    (contDiff_const).div (by fun_prop) (fun t => by positivity)
  simpa using ((hasDerivAt_id (0 : ℝ)).mul (diff h 0).hasDerivAt).deriv

private theorem j_smooth (w : ℝ) : ContDiff ℝ ∞ (j w) := by
  have h : ContDiff ℝ ∞ (fun t => argument t 0 w) := by
    unfold argument
    exact ((contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 1+t^2)).div
      (by fun_prop) (fun t => by positivity))).sub contDiff_const)
  exact ((deriv_smooth Real.smoothTransition.contDiff : ContDiff ℝ ∞ (deriv chi)).comp h).mul
    (contDiff_const.div (by fun_prop) (fun t => by positivity))

private theorem k_second (w : ℝ) : deriv (deriv (k 0 w)) 0 = j w 0 := by
  rw [show deriv (k 0 w) = fun t => t*j w t by
    funext t
    rw [(k_deriv 0 w t).deriv]
    simp only [j,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,add_zero,zero_add]
    ring]
  simpa only [id_eq,one_mul,zero_mul,add_zero] using
    ((hasDerivAt_id (0 : ℝ)).mul (diff (j_smooth w) 0).hasDerivAt).deriv

private theorem second_kb (w : ℝ) :
    deriv (deriv (fun t => k 0 w t*b t)) 0 = j w 0 / 2 - 2*f w := by
  rw [show deriv (fun t => k 0 w t*b t) = fun t => deriv (k 0 w) t*b t+k 0 w t*deriv b t from
    funext fun t => ((diff (k_smooth 0 w) t).hasDerivAt.mul (diff b_smooth t).hasDerivAt).deriv]
  rw [(((diff (deriv_smooth (k_smooth 0 w)) 0).hasDerivAt.mul (b_deriv 0)).add
    (((k_deriv_zero 0 w)).mul (diff (deriv_smooth b_smooth) 0).hasDerivAt)).deriv,
    k_second,b_second,(b_deriv 0).deriv,(k_deriv_zero 0 w).deriv]
  norm_num [b,k,f]
  ring

/-- The third directional derivative of the first normal spray profile. -/
theorem cubic_formula (w : ℝ) :
    iteratedDeriv 3 (fun t : ℝ => -(A (0,v 0 w+t • q) 2)/2) 0 =
      -6*f w+12*w^2*deriv chi (argument 0 0 w)/(1+w^2)^2 := by
  have hfun : (fun t : ℝ => -(A (0,v 0 w+t • q) 2)/2) =
      (fun t => k 0 w t*((1-t^4)/(4*(1+t^2)))) + (fun t => t*(k 0 w t*b t)) := by
    funext t
    rw [acceleration_line]
    change -(-2*k 0 w t*p t)/2 = k 0 w t*((1-t^4)/(4*(1+t^2)))+t*(k 0 w t*b t)
    unfold p b
    field_simp; ring
  have heven (t : ℝ) : k 0 w (-t)*((1-(-t)^4)/(4*(1+(-t)^2))) =
      k 0 w t*((1-t^4)/(4*(1+t^2)))  := by rw [show (-t)^4 = t^4 by ring]; simp [k,argument]
  have h₁ : ContDiff ℝ ∞ (fun t => k 0 w t*((1-t^4)/(4*(1+t^2)))) :=
    (k_smooth 0 w).mul ((by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 1-t^4)).div
      (by fun_prop) (fun t => by positivity))
  have h₂ : ContDiff ℝ ∞ (fun t => t*(k 0 w t*b t)) := contDiff_id.mul ((k_smooth 0 w).mul b_smooth)
  rw [hfun,iteratedDeriv_add (h₁.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))
    (h₂.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))),
    third_even heven,third_t_mul ((k_smooth 0 w).mul b_smooth),second_kb]
  simp only [j,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,add_zero,zero_add]
  ring


private theorem f_smooth : ContDiff ℝ ∞ f := by
  have h : ContDiff ℝ ∞ (fun w : ℝ => 4*((1:ℝ)/(1+w^2))-1) :=
    ((contDiff_const (c := (4 : ℝ))).mul ((contDiff_const (c := (1 : ℝ))).div
      (by fun_prop) (fun w => by positivity))).sub contDiff_const
  have he : f = chi ∘ (fun w : ℝ => 4*((1:ℝ)/(1+w^2))-1) := by
    funext w
    simp [f,argument,Function.comp_def]
  rw [he]
  exact (Real.smoothTransition.contDiff : ContDiff ℝ ∞ chi).comp h

private theorem f_deriv (w : ℝ) :
    deriv f w = deriv chi (argument 0 0 w) * (-8*w/(1+w^2)^2) := by
  have h : HasDerivAt (fun t : ℝ => t) 1 w := hasDerivAt_id w
  have hx : HasDerivAt (fun t => argument 0 0 t) (-8*w/(1+w^2)^2) w := by
    have h' := (((hasDerivAt_const w (4 : ℝ)).div ((h.pow 2).const_add 1)
      (by positivity)).sub_const 1)
    convert h' using 1
    · funext t
      simp [argument,div_eq_mul_inv]
    · ring
  have hc : DifferentiableAt ℝ chi (argument 0 0 w) :=
    Real.smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)
  exact (hc.hasDerivAt.comp w hx).deriv

private theorem arg_eq (w : ℝ) : argument 0 0 w = 4/(1+w^2)-1 := by simp [argument,div_eq_mul_inv]

private def cubicValue (w : ℝ) : ℝ :=
  -6*f w+12*w^2*deriv chi (argument 0 0 w)/(1+w^2)^2

/-- One tilt has both nonzero tests, with the cutoff evaluated strictly
inside its transition region. -/
theorem exists_tilt : ∃ w > 1, argument 0 0 w ∈ Ioo (0 : ℝ) 1 ∧
    curvature A (0,v 0 w) q 2 ≠ 0 ∧
    iteratedDeriv 3 (fun t : ℝ => -(A (0,v 0 w+t • q) 2)/2) 0 ≠ 0 := by
  have hchi : ContDiff ℝ ∞ chi := Real.smoothTransition.contDiff
  have hdchi : deriv chi 1 = 0 := by
    apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall fun x =>
      (Real.smoothTransition.le_one x).trans_eq Real.smoothTransition.one.symm
  have harg : Continuous (argument 0 0) := by
    have he : argument 0 0 = (fun w : ℝ => 4/(1+w^2)-1) := funext arg_eq
    rw [he]
    exact (continuous_const.div (by fun_prop) (fun w => by positivity)).sub continuous_const
  have hval : Continuous cubicValue := by
    unfold cubicValue
    exact (continuous_const.mul f_smooth.continuous).add
      (((continuous_const.mul (continuous_id.pow 2)).mul ((deriv_smooth hchi).continuous.comp harg)).div
        (by fun_prop) (fun w => by positivity))
  have harg1 : argument 0 0 1 = 1 := by norm_num [arg_eq]
  have hf1 : f 1 = 1 := by rw [f,harg1]; exact Real.smoothTransition.one
  have hval1 : cubicValue 1 = -6 := by norm_num [cubicValue,hf1,harg1,hdchi]
  have H : ∀ᶠ w in 𝓝 (1 : ℝ), cubicValue w ≠ 0 ∧ 0 < argument 0 0 w := by
    have hv := hval.continuousAt (x := (1 : ℝ))
    have ha := harg.continuousAt (x := (1 : ℝ))
    filter_upwards [hv.tendsto (isOpen_ne.mem_nhds (show cubicValue 1 ≠ 0 by rw [hval1]; norm_num)),
      ha.tendsto (Ioi_mem_nhds (show 0 < argument 0 0 1 by rw [harg1]; norm_num))] with w hw h'
    exact ⟨hw,h'⟩
  obtain ⟨δ,hδ,hδball⟩ := Metric.mem_nhds_iff.mp H
  set b := 1+δ/2
  have hb : 1 < b := by dsimp [b]; linarith
  have upper (w : ℝ) (hw : 1 < w) : argument 0 0 w < 1 := by
    rw [arg_eq,sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    nlinarith
  have hbval : f b < 1 := Real.smoothTransition.lt_one_of_lt_one (upper b hb)
  obtain ⟨w,hw,hder⟩ := exists_deriv_eq_slope f hb f_smooth.continuous.continuousOn
    (f_smooth.differentiable (by simp)).differentiableOn
  have hwi : w ∈ ball (1 : ℝ) δ := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hw.1)]
    have hw' := hw.2
    dsimp [b] at hw'
    linarith
  obtain ⟨hcubic,hpos⟩ := hδball hwi
  have hder' : deriv f w ≠ 0 := by
    rw [hder,hf1]
    exact div_ne_zero (sub_ne_zero.mpr hbval.ne) (sub_ne_zero.mpr hb.ne')
  have hf : 0 < f w := Real.smoothTransition.pos_of_pos hpos
  exact ⟨w,hw.1,⟨hpos,upper w hw.1⟩,
    by rw [jacobi_formula,← f_deriv]; exact div_ne_zero (mul_ne_zero hf.ne' hder') (by norm_num),
    by rw [cubic_formula]; exact hcubic⟩


private def pr (i : Fin 4) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def planarForward : Point →L[ℝ] Point :=
  ContinuousLinearMap.pi ![c • (pr 0-pr 1),c • (pr 0+pr 1),pr 2,pr 3]

private def planarInverse : Point →L[ℝ] Point :=
  ContinuousLinearMap.pi ![c • (pr 0+pr 1),c • (pr 1-pr 0),pr 2,pr 3]

private theorem planarForward_apply (x : Point) :
    planarForward x = ![c*(x 0-x 1),c*(x 0+x 1),x 2,x 3] := by
  ext i
  fin_cases i <;> simp [planarForward,planarInverse,pr,Matrix.cons_val_three,mul_add]

private theorem planarInverse_apply (x : Point) :
    planarInverse x = ![c*(x 0+x 1),c*(x 1-x 0),x 2,x 3] := by
  ext i
  fin_cases i <;> simp [planarForward,planarInverse,pr,Matrix.cons_val_three,mul_add]

private def planar : Point ≃L[ℝ] Point :=
  ContinuousLinearEquiv.equivOfInverse planarForward planarInverse
    (by
      intro x
      rw [planarForward_apply,planarInverse_apply]
      ext i
      fin_cases i <;> simp [Matrix.cons_val_three]
      · linear_combination 2*x 0*c_sq
      · linear_combination 2*x 1*c_sq)
    (by
      intro x
      rw [planarInverse_apply,planarForward_apply]
      ext i
      fin_cases i <;> simp [Matrix.cons_val_three]
      · linear_combination 2*x 0*c_sq
      · linear_combination 2*x 1*c_sq)

private def d (w : ℝ) : ℝ := Real.sqrt (1+w^2)
private theorem d_pos (w : ℝ) : 0 < d w := Real.sqrt_pos.2 (by positivity)
private theorem d_sq (w : ℝ) : d w^2 = 1+w^2 := Real.sq_sqrt (by positivity)

private def axialMap (w : ℝ) : Point →L[ℝ] Point :=
  ContinuousLinearMap.pi ![(d w)⁻¹ • (pr 0-w • pr 3),pr 1,pr 2,(d w)⁻¹ • (w • pr 0+pr 3)]

private theorem axialMap_apply (w : ℝ) (x : Point) :
    axialMap w x = ![(d w)⁻¹*(x 0-w*x 3),x 1,x 2,(d w)⁻¹*(w*x 0+x 3)] := by
  ext i
  fin_cases i <;> simp [axialMap,pr,Matrix.cons_val_three,mul_add]

private theorem axial_inv (w : ℝ) : Function.LeftInverse (axialMap (-w)) (axialMap w) := by
  intro x
  have hd : d (-w) = d w := by simp [d]
  rw [axialMap_apply,axialMap_apply,hd]
  ext i
  fin_cases i <;> simp [Matrix.cons_val_three]
  · field_simp [(d_pos w).ne']
    linear_combination -x 0*(d_sq w)
  · field_simp [(d_pos w).ne']
    linear_combination (-x 3*d w)*(d_sq w)

private def axial (w : ℝ) : Point ≃L[ℝ] Point :=
  ContinuousLinearEquiv.equivOfInverse (axialMap w) (axialMap (-w)) (axial_inv w)
    (by simpa using axial_inv (-w))

/-- The orthogonal chart with columns given by the unit tilted axis, the test
direction, the first normal, and the remaining unit vector. -/
def frame (w : ℝ) : Point ≃L[ℝ] Point := (axial w).trans planar

open private lift vertices from SixthHarmonicHull

private theorem frame_axis (w : ℝ) : frame w (lift 0 1 0) = (d w)⁻¹ • v 0 w := by
  change planarForward (axialMap w (lift 0 1 0)) = _
  rw [axialMap_apply,planarForward_apply]
  ext i
  fin_cases i <;> simp [lift,v,Matrix.cons_val_three] <;> ring

private theorem frame_q (w : ℝ) : frame w (tiltedDirection 0) = q := by
  change planarForward (axialMap w (tiltedDirection 0)) = _
  rw [axialMap_apply,planarForward_apply]
  ext i
  fin_cases i <;> simp [tiltedDirection,q,Matrix.cons_val_three]

private theorem frame_normal (w : ℝ) (x : Point) : (frame w x) 2 = x 2 := rfl

/-- The chart preserves the Euclidean squared norm. -/
theorem frame_orthogonal (w : ℝ) (x : Point) : speedSq (frame w x) = speedSq x := by
  change speedSq (planarForward (axialMap w x)) = _
  have hp (y : Point) : speedSq (planarForward y) = speedSq y := by
    rw [planarForward_apply]
    simp [speedSq,Fin.sum_univ_four,Matrix.cons_val_three]
    linear_combination (2*(y 0^2+y 1^2))*c_sq
  rw [hp,axialMap_apply]
  simp [speedSq,Fin.sum_univ_four,Matrix.cons_val_three]
  field_simp [(d_pos w).ne']
  linear_combination -(x 0^2+x 3^2)*d_sq w

/-- The coordinate expression of the cutoff acceleration in the frame. -/
def inFrame (F : Point ≃L[ℝ] Point) (z : Phase) : Point := F.symm (A (F.prod F z))

private theorem inFrame_smooth (F : Point ≃L[ℝ] Point) {z : Phase} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (inFrame F) z :=
  F.symm.contDiff.contDiffAt.comp z
    ((acceleration_smooth (z := F.prod F z) (fun h => hz (F.injective (h.trans F.map_zero.symm)))).comp z
      (F.prod F).contDiff.contDiffAt)

private theorem inFrame_homogeneous (F : Point ≃L[ℝ] Point) (x u : Point) (r : ℝ) :
    inFrame F (x,r • u) = r^2 • inFrame F (x,u) := by
  simp [inFrame,acceleration_homogeneous]

private theorem conjugate_derivative (F : Point ≃L[ℝ] Point) {z : Phase} (hz : z.2 ≠ 0) (D : Phase) :
    fderiv ℝ (inFrame F) z D = F.symm (fderiv ℝ A (F.prod F z) (F.prod F D)) := by
  have gd := (acceleration_smooth (z := F.prod F z)
    (fun h => hz (F.injective (h.trans F.map_zero.symm)))).differentiableAt (by simp)
  have hd := F.symm.toContinuousLinearMap.hasFDerivAt.comp z
    (gd.hasFDerivAt.comp z (F.prod F).toContinuousLinearMap.hasFDerivAt)
  exact congrArg (fun L : Phase →L[ℝ] Point => L D) hd.fderiv

private theorem velocity_conjugate (F : Point ≃L[ℝ] Point) {z : Phase} (hz : z.2 ≠ 0) (u : Point) :
    velocityCoeff (inFrame F) z u = F.symm (velocityCoeff A (F.prod F z) (F u)) := by
  change (-1/2 : ℝ) • fderiv ℝ (inFrame F) z (0,u) =
    F.symm ((-1/2 : ℝ) • fderiv ℝ A (F.prod F z) (0,F u))
  rw [conjugate_derivative F hz]
  simp

private theorem position_conjugate (F : Point ≃L[ℝ] Point) {z : Phase} (hz : z.2 ≠ 0) (u : Point) :
    positionCoeff (inFrame F) z u = F.symm (positionCoeff A (F.prod F z) (F u)) := by
  change -(fderiv ℝ (inFrame F) z (u,0)) = F.symm (-(fderiv ℝ A (F.prod F z) (F u,0)))
  rw [conjugate_derivative F hz]
  simp

private theorem connectionDerivative_conjugate (F : Point ≃L[ℝ] Point) {z : Phase} (hz : z.2 ≠ 0)
    (D : Phase) (u : Point) :
    fderiv ℝ (velocityCoeff (inFrame F)) z D u =
      F.symm (fderiv ℝ (velocityCoeff A) (F.prod F z) (F.prod F D) (F u)) := by
  have hN := velocityCoeff_differentiable ((inFrame_smooth F hz).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hN' := velocityCoeff_differentiable ((acceleration_smooth (z := F.prod F z)
    (fun h => hz (F.injective (h.trans F.map_zero.symm)))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hd := (ContinuousLinearMap.apply ℝ Point u).hasFDerivAt.comp_hasDerivAt 0 (line_fderiv hN D)
  have hd' := F.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousLinearMap.apply ℝ Point (F u)).hasFDerivAt.comp_hasDerivAt 0
      (line_fderiv hN' (F.prod F D)))
  change HasDerivAt (fun t => velocityCoeff (inFrame F) (z+t • D) u) _ 0 at hd
  change HasDerivAt (fun t => F.symm (velocityCoeff A (F.prod F z+t • F.prod F D) (F u))) _ 0 at hd'
  have ht : ∀ᶠ t : ℝ in 𝓝 0, (z+t • D).2 ≠ 0 := by
    have hc : Continuous (fun t : ℝ => (z+t • D).2) := by fun_prop
    have ht : Tendsto (fun t : ℝ => (z+t • D).2) (𝓝 0) (𝓝 z.2) := by
      simpa only [zero_smul,add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact ht (isOpen_ne.mem_nhds hz)
  exact hd.unique (hd'.congr_of_eventuallyEq (ht.mono fun t ht => by
    dsimp only
    rw [velocity_conjugate F ht,map_add,map_smul]))

private theorem curvature_conjugate (F : Point ≃L[ℝ] Point) {z : Phase} (hz : z.2 ≠ 0) (u : Point) :
    curvature (inFrame F) z u = F.symm (curvature A (F.prod F z) (F u)) := by
  have hs : F.prod F (spray (inFrame F) z) = spray A (F.prod F z) := by simp [inFrame,spray]
  have hN : (velocityCoeff (inFrame F) z^2) u =
      F.symm ((velocityCoeff A (F.prod F z)^2) (F u)) := by
    change velocityCoeff (inFrame F) z (velocityCoeff (inFrame F) z u) = _
    rw [velocity_conjugate F hz,velocity_conjugate F hz,F.apply_symm_apply]
    rfl
  simp only [curvature,sub_apply,position_conjugate F hz,
    connectionDerivative_conjugate F hz,hs,hN,map_sub]


open HullInterpolation
open scoped unitInterval
open private curvature_dilation from CoupledQuarticEndpoint
open private triangle_trap from SprayQuadraticLocalization
open private shortInterp from EinsteinRankOneDescent

private theorem frame_inverse_normal (w : ℝ) (x : Point) : ((frame w).symm x) 2 = x 2 := by
  rw [← frame_normal w ((frame w).symm x),ContinuousLinearEquiv.apply_symm_apply]

private theorem lift_slope (t : ℝ) : lift 0 1 t = lift 0 1 0 + t • tiltedDirection 0 := by
  ext i
  fin_cases i <;> simp [lift,tiltedDirection,Matrix.cons_val_three]

private theorem slope_smooth (w : ℝ) :
    ContDiff ℝ 3 (fun t => profile (inFrame (frame w)) (1,t)) := by
  have hv (t : ℝ) : lift 0 1 t ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hl : ContDiff ℝ 3 (fun t : ℝ => ((0 : Point),lift 0 1 t)) := by
    rw [show (fun t : ℝ => ((0 : Point),lift 0 1 t)) =
      (fun t : ℝ => ((0 : Point),lift 0 1 0+t • tiltedDirection 0)) from
        funext fun t => congrArg (fun u => ((0 : Point),u)) (lift_slope t)]
    fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hs := (inFrame_smooth (frame w) (z := ((0 : Point),lift 0 1 t)) (hv t)).of_le
    (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have he := (ev 2).contDiff.contDiffAt.comp t (hs.comp t hl.contDiffAt)
  exact he.neg.div_const 2

private theorem slope_third (w : ℝ)
    (h : iteratedDeriv 3 (fun t : ℝ => -(A (0,v 0 w+t • q) 2)/2) 0 ≠ 0) :
    iteratedDeriv 3 (fun t => profile (inFrame (frame w)) (1,t)) 0 ≠ 0 := by
  let g : ℝ → ℝ := fun t => -(A (0,v 0 w+t • q) 2)/2
  have hg : ContDiff ℝ 3 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hv : v 0 w+t • q ≠ 0 := by
      intro he
      have hh := horizontal_line 0 w t
      rw [he] at hh
      simp [horizontalSq] at hh
      nlinarith
    have hl : ContDiff ℝ 3 (fun s : ℝ => ((0 : Point),v 0 w+s • q)) := by fun_prop
    have hs := (acceleration_smooth (z := ((0 : Point),v 0 w+t • q)) hv).of_le
      (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
    exact ((ev 2).contDiff.contDiffAt.comp t (hs.comp t hl.contDiffAt)).neg.div_const 2
  have hd : d w ≠ 0 := (d_pos w).ne'
  have hvel (t : ℝ) : frame w (lift 0 1 t) = (d w)⁻¹ • (v 0 w+(d w*t) • q) := by
    rw [lift_slope,map_add,map_smul,frame_axis,frame_q,smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ hd,one_mul]
  have he : (fun t => profile (inFrame (frame w)) (1,t)) =
      fun t => (d w)⁻¹^2 * g (d w*t) := by
    funext t
    unfold profile inFrame
    rw [frame_inverse_normal]
    simp only [ContinuousLinearEquiv.prod_apply,map_zero,hvel,acceleration_homogeneous,Pi.smul_apply,smul_eq_mul]
    dsimp [g]
    ring
  have hh : ContDiff ℝ 3 (fun t : ℝ => g (d w*t)) := hg.comp (by fun_prop : ContDiff ℝ 3 (fun t : ℝ => d w*t))
  rw [he,iteratedDeriv_const_mul hh.contDiffAt,iteratedDeriv_comp_const_mul hg]
  simp only [mul_zero]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd)) (mul_ne_zero (pow_ne_zero _ hd) h)

private theorem axis_nonzero (w : ℝ) (h : curvature A (0,v 0 w) q 2 ≠ 0) :
    axisJacobi (inFrame (frame w)) ≠ 0 := by
  have hv : lift 0 1 0 ≠ 0 := fun H => one_ne_zero (congrFun H 0)
  have ht : (d w)⁻¹ ≠ 0 := inv_ne_zero (d_pos w).ne'
  have hz : (d w)⁻¹ • v 0 w ≠ 0 := smul_ne_zero ht (v_ne 0 w)
  have hs (u : Point) (hu : u ≠ 0) : ContDiffAt ℝ 2 A (0,u) :=
    (acceleration_smooth (z := ((0 : Point),u)) hu).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have H := curvature_dilation acceleration_homogeneous ht (hs _ (v_ne 0 w)) (hs _ hz)
  change curvature A (0,(d w)⁻¹ • v 0 w) = _ at H
  change curvature (inFrame (frame w)) (0,lift 0 1 0) (tiltedDirection 0) 2 ≠ 0
  rw [curvature_conjugate _ (z := ((0 : Point),lift 0 1 0)) hv,frame_inverse_normal]
  simp only [ContinuousLinearEquiv.prod_apply,map_zero,frame_axis,frame_q,H,smul_apply,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ ht) h

private theorem stage_subset {F : Phase → Point} (g : ShortExponential F 0)
    (G : Set Point) (n : ℕ) :
    HullStageDescent.stage (shortInterp g) G n ⊆ shortHull g G := by
  intro p hp
  exact Set.mem_iUnion.mpr ⟨n,hp⟩

private theorem stages_image {F F' : Phase → Point}
    (L : Point ≃L[ℝ] Point) (g : ShortExponential F 0) (g' : ShortExponential F' 0)
    (G : Set Point)
    (h : ∀ a ∈ shortHull g G, ∀ b ∈ shortHull g G,
      (a,b) ∈ g.segmentDomain ∧ (L a,L b) ∈ g'.segmentDomain ∧
      ∀ t, g'.segment (L a,L b) t = L (g.segment (a,b) t)) (n : ℕ) :
    L '' HullStageDescent.stage (shortInterp g) G n =
      HullStageDescent.stage (shortInterp g') (L '' G) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases hx with hx | ⟨a,ha,b,hb,t,rfl⟩
      · exact Or.inl (ih ▸ ⟨x,hx,rfl⟩)
      · obtain ⟨h₁,h₂,h₃⟩ := h a (stage_subset g G n ha) b (stage_subset g G n hb)
        exact Or.inr ⟨L a,ih ▸ ⟨a,ha,rfl⟩,L b,ih ▸ ⟨b,hb,rfl⟩,t,
          by simpa only [shortInterp,if_pos h₁,if_pos h₂] using h₃ t⟩
    · rintro (hy | ⟨a,ha,b,hb,t,rfl⟩)
      · obtain ⟨x,hx,rfl⟩ := ih.symm ▸ hy
        exact ⟨x,Or.inl hx,rfl⟩
      · rw [← ih] at ha hb
        obtain ⟨a,ha,rfl⟩ := ha
        obtain ⟨b,hb,rfl⟩ := hb
        obtain ⟨h₁,h₂,h₃⟩ := h a (stage_subset g G n ha) b (stage_subset g G n hb)
        exact ⟨shortInterp g a b t,Or.inr ⟨a,ha,b,hb,t,rfl⟩,
          by simpa only [shortInterp,if_pos h₁,if_pos h₂] using (h₃ t).symm⟩

def tiltedTriangle (w s k r : ℝ) : Set Point := frame w '' triangle s k r

/-- A single tilted generator plane works for every sufficiently small
positive scale, with stage equality on the same scale range. -/
theorem tilted_hulls_nonclosed (g : ShortExponential A 0) :
    ∃ w > 1, argument 0 0 w ∈ Ioo (0 : ℝ) 1 ∧
      ∃ s > 0, ∃ k > 0, ∃ g₀ : ShortExponential (inFrame (frame w)) 0,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∀ n, frame w '' HullStageDescent.stage (shortInterp g₀) (triangle s k r) n =
          HullStageDescent.stage (shortInterp g) (tiltedTriangle w s k r) n) ∧
        IsCompact (closure (shortHull g (tiltedTriangle w s k r))) ∧
        ¬ IsClosed (shortHull g (tiltedTriangle w s k r)) := by
  obtain ⟨w,hw,htransition,haxis,hthird⟩ := exists_tilt
  let F := frame w
  obtain ⟨g₀,hpath⟩ := g.exists_linear_change (A' := inFrame F) F.symm (Filter.Eventually.of_forall fun x u => by
    simp [inFrame])
  have hp (z : Phase) (t : ℝ) : g.path (F.prod F z) t = F.prod F (g₀.path z t) := by
    have he := congrArg (F.prod F) (hpath (F.prod F z) t)
    simpa using he.symm
  have hhom := inFrame_homogeneous F
  have hs (v : Point) (hv : v ≠ 0) : ContDiffAt ℝ 2 (inFrame F) (0,v) :=
    (inFrame_smooth F (z := ((0 : Point),v)) hv).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨s,hs₀,k,hk,a,b,c,l₀,l₁,hHull⟩ := actual_hulls_nonclosed_of_axisJacobi hhom hs g₀
    (slope_smooth w) (slope_third w hthird) (axis_nonzero w haxis)
  obtain ⟨N,hN,htrap⟩ := triangle_trap hhom hs g₀ s k
  obtain ⟨δ,hδ,hseg⟩ := Metric.mem_nhds_iff.mp (g₀.eventually_segment_linear_change F g hp)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, N*r < δ := by
    have hc : Continuous (fun r : ℝ => N*r) := by fun_prop
    have ht : Tendsto (fun r : ℝ => N*r) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  refine ⟨w,hw,htransition,s,hs₀,k,hk,g₀,?_⟩
  filter_upwards [hHull,htrap,hsmall] with r hH hT hS
  have hpairs (a : Point) (ha : a ∈ shortHull g₀ (triangle s k r))
      (b : Point) (hb : b ∈ shortHull g₀ (triangle s k r)) :
      (a,b) ∈ g₀.segmentDomain ∧ (F a,F b) ∈ g.segmentDomain ∧
      ∀ t, g.segment (F a,F b) t = F (g₀.segment (a,b) t) := by
    apply hseg
    rw [mem_ball,Prod.dist_eq,dist_zero_right,dist_zero_right]
    exact max_lt_iff.mpr ⟨((hT.2.2 a (subset_closure ha)).1.trans_lt hS),
      ((hT.2.2 b (subset_closure hb)).1.trans_lt hS)⟩
  have hst := stages_image F g₀ g (triangle s k r) hpairs
  have hJ : F '' shortHull g₀ (triangle s k r) = shortHull g (tiltedTriangle w s k r) :=
    shortHull_image_of_segments F g₀ g _ fun a ha b hb =>
      ⟨(hpairs a ha b hb).1,(hpairs a ha b hb).2.1,fun t _ => (hpairs a ha b hb).2.2 t⟩
  have hQ : F '' closure (shortHull g₀ (triangle s k r)) =
      closure (shortHull g (tiltedTriangle w s k r)) := by
    change F.toHomeomorph '' closure _ = _
    rw [F.toHomeomorph.image_closure,show F.toHomeomorph '' shortHull g₀ (triangle s k r) = _ from hJ]
  refine ⟨hst,?_,?_⟩
  · rw [← hQ]
    exact hH.1.image F.continuous
  · rw [← hJ]
    exact fun hc => hH.2.2 (F.toHomeomorph.isClosed_image.mp hc)

#print axioms jacobi_formula
#print axioms cubic_formula
#print axioms exists_tilt
#print axioms frame_orthogonal
#print axioms tilted_hulls_nonclosed

end
end KKM.SprayTiltedControl
