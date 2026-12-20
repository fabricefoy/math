import CoupledQuarticSupportDescent
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform signed separation for the coupled quartic spray. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.CoupledQuarticSpray

open KKM.CoupledQuarticContact KKM.SprayFiveArcDescent
noncomputable section

private abbrev FrameData := Point × (Point × Point)
private abbrev SlopeData := FrameData × ℝ

/-- The imaginary component after undoing the fourth power of the
horizontal rotation. The subtraction takes the quotient by the lifted plane. -/
private def rotatedValue (u v w : Point) : ℝ :=
  let c := u 0
  let d := u 1
  let R := c^4-6*c^2*d^2+d^4
  let I := 4*c*d*(c^2-d^2)
  let x := c*w 0+d*w 1
  let y := -d*w 0+c*w 1
  R*(w 3-x*u 3-y*v 3)-I*(w 2-x*u 2-y*v 2)

private def projectedSpray (a : ℝ) (y w : Point) : Point :=
  (-1/2 : ℝ) • acceleration a (y,w)

private def slopePhase (q : SlopeData) : Phase :=
  (q.1.1,q.1.2.1+q.2 • q.1.2.2)

private def slopeError (a : ℝ) (q : SlopeData) : ℝ :=
  rotatedValue q.1.2.1 q.1.2.2 (projectedSpray a (slopePhase q).1 (slopePhase q).2) -
    a*imagSlope q.2

private theorem slopePhase_smooth : ContDiff ℝ 3 slopePhase := by
  unfold slopePhase
  fun_prop

private theorem slopeError_smooth {a : ℝ} {q : SlopeData}
    (h : ContDiffAt ℝ 3 (acceleration a) (slopePhase q)) :
    ContDiffAt ℝ 3 (slopeError a) q := by
  have hA : ContDiffAt ℝ 3 (fun w => acceleration a (slopePhase w)) q :=
    h.comp q slopePhase_smooth.contDiffAt
  have hi : ContDiffAt ℝ 3 imagSlope q.2 := by
    unfold imagSlope
    exact (by fun_prop : ContDiffAt ℝ 3 (fun t : ℝ => 4*t*(1-t^2)) q.2).div
      (by fun_prop) (by positivity)
  have hx (i : Fin 4) : ContDiffAt ℝ 3
      (fun p : SlopeData => projectedSpray a (slopePhase p).1 (slopePhase p).2 i) q := by
    simp only [projectedSpray,Pi.smul_apply,smul_eq_mul,Prod.mk.eta]
    exact contDiffAt_const.mul ((contDiff_apply ℝ ℝ i).contDiffAt.comp q hA)
  have hu (i : Fin 4) : ContDiffAt ℝ 3 (fun p : SlopeData => p.1.2.1 i) q := by
    exact (contDiff_apply ℝ ℝ i).contDiffAt.comp q (by fun_prop)
  have hv (i : Fin 4) : ContDiffAt ℝ 3 (fun p : SlopeData => p.1.2.2 i) q := by
    exact (contDiff_apply ℝ ℝ i).contDiffAt.comp q (by fun_prop)
  have H := hi.comp q (contDiffAt_snd (n := 3))
  unfold slopeError rotatedValue
  dsimp only
  fun_prop

private theorem projectedSpray_flat (a x y : ℝ) :
    projectedSpray a 0 (horizontal x y) =
      a • normal (reProfile (horizontal x y)) (imProfile (horizontal x y)) := by
  have H : force (horizontal x y) =
    normal (reProfile (horizontal x y)) (imProfile (horizontal x y)) := by
    ext i
    fin_cases i <;> simp [force,normal,horizontal]
  simp only [projectedSpray,acceleration,fundamental_zero,inv_one,
    Matrix.one_mulVec,smul_smul,H]
  congr 1
  ring

private theorem slopeError_flat (a c d : ℝ) (h : c^2+d^2=1) (s : ℝ) :
    slopeError a ((0,(horizontal c d,horizontal (-d) c)),s) = 0 := by
  have hv : horizontal c d+s • horizontal (-d) c = horizontal (c-s*d) (d+s*c) := by
    ext i
    fin_cases i <;> simp [horizontal,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_comm,sub_eq_add_neg]
  have hsq : speedSq (horizontal (c-s*d) (d+s*c)) = 1+s^2 := by
    simp [speedSq,Fin.sum_univ_four,horizontal]
    calc
      (c - s*d)^2+(d+s*c)^2 = (c^2+d^2)*(1+s^2) := by ring
      _ = _ := by rw [h,one_mul]
  have hnum :
      (c^4-6*c^2*d^2+d^4)*(4*(c-s*d)*(d+s*c)*((c-s*d)^2-(d+s*c)^2)) -
      (4*c*d*(c^2-d^2))*((c-s*d)^4-6*(c-s*d)^2*(d+s*c)^2+(d+s*c)^4) =
        (c^2+d^2)^4*(4*s*(1-s^2)) := by ring
  unfold slopeError slopePhase
  dsimp only
  rw [hv,projectedSpray_flat]
  simp only [rotatedValue,horizontal,normal,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Pi.smul_apply,smul_eq_mul,mul_zero,add_zero,
    sub_zero, reProfile, imProfile, hsq, imagSlope]
  have hden : (1:ℝ)+s^2 ≠ 0 := by positivity
  rw [show speedSq ![c-s*d,d+s*c,0,0] = 1+s^2 from hsq]
  rw [h,one_pow,one_mul] at hnum
  field_simp [hden]
  linear_combination a * hnum

private def slopeD (f : SlopeData → ℝ) (q : SlopeData) : ℝ :=
  fderiv ℝ f q (0,1)

private theorem slopeD_smooth {f : SlopeData → ℝ} {q : SlopeData} {n : ℕ}
    (h : ContDiffAt ℝ (n+1 : ℕ) f q) : ContDiffAt ℝ n (slopeD f) q := by
  have hf := h.fderiv_right (m := n) (by exact_mod_cast (le_refl (n+1)))
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : SlopeData)).contDiff.contDiffAt).comp q hf

private theorem slope_hasDeriv {f : SlopeData → ℝ} {p : FrameData} {s : ℝ}
    (h : DifferentiableAt ℝ f (p,s)) :
    HasDerivAt (fun t => f (p,t)) (slopeD f (p,s)) s := by
  have H : HasDerivAt (fun t : ℝ => (p,t)) ((0,1) : SlopeData) s :=
    (hasDerivAt_const s p).prodMk (hasDerivAt_id s)
  exact h.hasFDerivAt.comp_hasDerivAt s H

private theorem slopeError_flat_third (a c d : ℝ) (h : c^2+d^2=1) (s : ℝ) :
    slopeD (slopeD (slopeD (slopeError a))) ((0,(horizontal c d,horizontal (-d) c)),s) = 0 := by
  let p : FrameData := (0,(horizontal c d,horizontal (-d) c))
  have hsm (s : ℝ) : ContDiffAt ℝ 3 (slopeError a) (p,s) := by
    apply slopeError_smooth
    apply acceleration_smooth_origin
    intro he
    have H (i : Fin 4) := congrFun he i
    have hx := H 0
    have hy := H 1
    simp [p,slopePhase,horizontal,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx hy
    have hh : c*(c+s*(-d))+d*(d+s*c) = 1 := by linear_combination h
    rw [show s * -d = -(s*d) by ring,hx,hy] at hh
    norm_num at hh
  have h₀ : (fun s => slopeError a (p,s)) = fun _ => 0 := funext (slopeError_flat a c d h)
  have h₁ : (fun s => slopeD (slopeError a) (p,s)) = fun _ => 0 := by
    funext s
    have H := slope_hasDeriv ((hsm s).differentiableAt (by norm_num))
    rw [h₀] at H
    exact H.unique (hasDerivAt_const s 0)
  have h₂ : (fun s => slopeD (slopeD (slopeError a)) (p,s)) = fun _ => 0 := by
    funext s
    have H := slope_hasDeriv ((slopeD_smooth (n := 2) (hsm s)).differentiableAt (by norm_num))
    rw [h₁] at H
    exact H.unique (hasDerivAt_const s 0)
  have H := slope_hasDeriv ((slopeD_smooth (n := 1)
    (slopeD_smooth (n := 2) (hsm s))).differentiableAt (by norm_num))
  rw [h₂] at H
  exact H.unique (hasDerivAt_const s 0)

private theorem acceleration_smooth_uniform (a : ℝ) :
    ∃ ρ > (0 : ℝ), ∀ y v : Point, ‖y‖ < ρ → v ≠ 0 →
      ContDiffAt ℝ 3 (acceleration a) (y,v) := by
  let S := {z : Phase | ContDiffAt ℝ 3 (acceleration a) z}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 3 (acceleration a) z from hz).eventually (by norm_num)
  have hsub : ({0} : Set Point) ×ˢ sphere (0 : Point) 1 ⊆ S := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    change x = 0 at hx
    subst x
    change ContDiffAt ℝ 3 (acceleration a) (0,v)
    exact acceleration_smooth_origin a (v := v) (by rintro rfl; simp at hv)
  obtain ⟨U,V,hUo,_,hU,hV,hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Point))) (isCompact_sphere (0 : Point) 1) hS hsub
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hU (mem_singleton 0)))
  refine ⟨ρ,hρ,fun y v hy hv => ?_⟩
  let c := ‖v‖
  have hc : 0 < c := norm_pos_iff.mpr hv
  have hq : (y,c⁻¹ • v) ∈ S := hUV
    ⟨hball (by simpa using hy),hV (by
      change dist (c⁻¹ • v) 0 = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
        inv_mul_cancel₀ hc.ne'])⟩
  have H := ((show ContDiffAt ℝ 3 (acceleration a) (y,c⁻¹ • v) from hq).comp
    (y,v) (velocityDilation (E := Point) c⁻¹).contDiff.contDiffAt).const_smul (c^2)
  convert H using 1
  ext w i
  have he := acceleration_velocity_smul a w.1 (c⁻¹ • w.2) c
  simpa [smul_smul,hc.ne'] using congrFun he i

private theorem lifted_slope_ne_zero (u v : Point)
    (hu : u 0^2+u 1^2=1) (hv₀ : v 0= -u 1) (hv₁ : v 1=u 0) (s : ℝ) :
    u+s • v ≠ 0 := by
  intro he
  have h (i : Fin 4) := congrFun he i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hv₀,hv₁] at h
  have hz : u 0*(u 0+s*(-u 1))+u 1*(u 1+s*u 0) = 1 := by linear_combination hu
  have h₀ := h 0
  have h₁ := h 1
  rw [hv₀] at h₀
  rw [hv₁] at h₁
  rw [h₀,h₁] at hz
  norm_num at hz

/-- One radius works for every horizontal rotation and every slope in
the closed interval. The derivative is with respect to slope alone. -/
private theorem uniform_rotated_error (a ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ (y u v : Point), ‖y‖ < ρ →
      u 0^2+u 1^2=1 → v 0= -u 1 → v 1=u 0 →
      ‖u-horizontal (u 0) (u 1)‖ < ρ → ‖v-horizontal (-u 1) (u 0)‖ < ρ →
      let p : FrameData := (y,(u,v))
      (∀ s, ContDiffAt ℝ 3 (slopeError a) (p,s)) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, |slopeD (slopeD (slopeD (slopeError a))) (p,s)| < ε := by
  obtain ⟨d,hd,hA⟩ := acceleration_smooth_uniform a
  let circle : Set (ℝ × ℝ) := {z | z.1^2+z.2^2=1}
  have hc : IsCompact circle := by
    have hclosed : IsClosed circle := isClosed_eq (by fun_prop) continuous_const
    apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed
    rintro ⟨c,e⟩ (h : c^2+e^2=1)
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg c,sq_nonneg e]
  let base (q : (ℝ × ℝ) × ℝ) : SlopeData :=
    ((0,(horizontal q.1.1 q.1.2,horizontal (-q.1.2) q.1.1)),q.2)
  let K := base '' (circle ×ˢ Icc (-1 : ℝ) 1)
  have hbase : Continuous base := by
    have hH : Continuous fun q : ℝ × ℝ => horizontal q.1 q.2 := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [horizontal] <;> fun_prop
    unfold base
    fun_prop
  have hK : IsCompact K := (hc.prod isCompact_Icc).image hbase
  let F := slopeD (slopeD (slopeD (slopeError a)))
  let O : Set SlopeData := {q | ContDiffAt ℝ 3 (slopeError a) q ∧ |F q| < ε}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun q ⟨hs,he⟩ => by
    have hf : ContinuousAt F q := (slopeD_smooth (n := 0)
      (slopeD_smooth (n := 1) (slopeD_smooth (n := 2) hs))).continuousAt
    exact (hs.eventually (by norm_num)).and (hf.abs.eventually_lt continuousAt_const he)
  have hKO : K ⊆ O := by
    rintro q ⟨⟨⟨c,e⟩,s⟩,⟨h,_⟩,rfl⟩
    change c^2+e^2=1 at h
    refine ⟨slopeError_smooth (hA 0 _ (by simpa using hd) ?_),?_⟩
    · exact lifted_slope_ne_zero (horizontal c e) (horizontal (-e) c) h rfl rfl s
    · change |F ((0,(horizontal c e,horizontal (-e) c)),s)| < ε
      simpa [F,slopeError_flat_third a c e h s] using hε
  obtain ⟨η,hη,hηO⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨min d η,lt_min hd hη,?_⟩
  intro y u v hy hu hv₀ hv₁ hu' hv'
  refine ⟨fun s => slopeError_smooth (hA y _ (hy.trans_le (min_le_left _ _))
    (lifted_slope_ne_zero u v hu hv₀ hv₁ s)),fun s hs => ?_⟩
  apply (hηO (Metric.mem_thickening_iff.mpr ?_)).2
  refine ⟨base ((u 0,u 1),s),⟨((u 0,u 1),s),⟨hu,hs⟩,rfl⟩,?_⟩
  have hy' := hy.trans_le (min_le_right d η)
  have hu'' := hu'.trans_le (min_le_right d η)
  have hv'' := hv'.trans_le (min_le_right d η)
  simpa [base,Prod.dist_eq,dist_self,dist_zero_right,dist_eq_norm,max_lt_iff,hη] using
    (show (‖y‖ < η ∧ ‖u-horizontal (u 0) (u 1)‖ < η ∧
      ‖v-horizontal (-u 1) (u 0)‖ < η) ∧ 0 < η from ⟨⟨hy',hu'',hv''⟩,hη⟩)

private def hdot (u v : Point) : ℝ := u 0*v 0+u 1*v 1

private def hcross (u v : Point) : ℝ := u 0*v 1-u 1*v 0

private theorem hnorm_smul (u : Point) (k : ℝ) : hdot (k • u) (k • u) = k^2*hdot u u := by
  simp only [hdot,Pi.smul_apply,smul_eq_mul]
  ring

private theorem hcross_smul (u v : Point) (k l : ℝ) :
    hcross (k • u) (l • v) = k*l*hcross u v := by
  simp only [hcross,Pi.smul_apply,smul_eq_mul]
  ring

/-- Normalize the directions with a choice of their signs, then use the
sum and difference to get bisector coordinates. The second slope may be
negative because the frame is required to be oriented. -/
private theorem bisector_lifts (U V : Point) (hUV : hcross U V ≠ 0) :
    ∃ u v : Point, ∃ k l t : ℝ, k ≠ 0 ∧ l ≠ 0 ∧ t ≠ 0 ∧ |t| ≤ 1 ∧
      u 0^2+u 1^2=1 ∧ v 0= -u 1 ∧ v 1=u 0 ∧
      u+(-t) • v = k • U ∧ u+t • v = l • V ∧
      (∀ n : Point →L[ℝ] ℝ, n U=0 → n V=0 → n u=0 ∧ n v=0) := by
  have hU : 0 < hdot U U := by
    by_contra! hn
    have h₀ : U 0 = 0 := by dsimp [hdot] at hn; nlinarith [sq_nonneg (U 1)]
    have h₁ : U 1 = 0 := by dsimp [hdot] at hn; nlinarith [sq_nonneg (U 0)]
    exact hUV (by simp [hcross,h₀,h₁])
  have hV : 0 < hdot V V := by
    by_contra! hn
    have h₀ : V 0 = 0 := by dsimp [hdot] at hn; nlinarith [sq_nonneg (V 1)]
    have h₁ : V 1 = 0 := by dsimp [hdot] at hn; nlinarith [sq_nonneg (V 0)]
    exact hUV (by simp [hcross,h₀,h₁])
  let A := (Real.sqrt (hdot U U))⁻¹
  let B := (Real.sqrt (hdot V V))⁻¹
  have hA : A ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hU).ne'
  have hB : B ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hV).ne'
  let X := A • U
  let Y := B • V
  let σ : ℝ := if hdot X Y < 0 then -1 else 1
  let Z := σ • Y
  have hσ : σ ≠ 0 := by dsimp [σ]; split <;> norm_num
  have hσsq : σ^2=1 := by dsimp [σ]; split <;> norm_num
  have hsX : hdot X X = 1 := by
    rw [hnorm_smul]
    dsimp [A]
    rw [inv_pow,Real.sq_sqrt hU.le,inv_mul_cancel₀ hU.ne']
  have hsY : hdot Y Y = 1 := by
    rw [hnorm_smul]
    dsimp [B]
    rw [inv_pow,Real.sq_sqrt hV.le,inv_mul_cancel₀ hV.ne']
  have hsZ : hdot Z Z = 1 := by rw [hnorm_smul,hσsq,hsY,one_mul]
  have hdXZ : 0 ≤ hdot X Z := by
    have H : hdot X Z = σ*hdot X Y := by
      simp only [Z,hdot,Pi.smul_apply,smul_eq_mul]
      ring
    rw [H]
    dsimp [σ]
    split <;> linarith
  have hxZ : hcross X Z ≠ 0 := by
    change hcross (A • U) (σ • (B • V)) ≠ 0
    rw [smul_smul,hcross_smul]
    exact mul_ne_zero (mul_ne_zero hA (mul_ne_zero hσ hB)) hUV
  let W := X+Z
  let D := Z-X
  have hWW : hdot W W = 2+2*hdot X Z := by
    simp only [W,hdot,Pi.add_apply] at *
    linear_combination hsX + hsZ
  have hDD : hdot D D = 2-2*hdot X Z := by
    simp only [D,hdot,Pi.sub_apply] at *
    linear_combination hsX + hsZ
  have hWD : hdot W D = 0 := by
    simp only [W,D,hdot,Pi.add_apply,Pi.sub_apply] at *
    linear_combination hsZ - hsX
  have hxWD : hcross W D = 2*hcross X Z := by
    simp only [W,D,hcross,Pi.add_apply,Pi.sub_apply]
    ring
  have hW : 0 < hdot W W := by linarith
  let t := hcross W D / hdot W W
  have ht : t ≠ 0 := div_ne_zero (hxWD ▸ mul_ne_zero (by norm_num) hxZ) hW.ne'
  have htW : t*hdot W W=hcross W D := by
    exact div_mul_cancel₀ _ hW.ne'
  have hD₀ : D 0 = -W 1*t := by
    apply (mul_right_cancel₀ hW.ne')
    calc
      D 0*hdot W W = -W 1*hcross W D := by
        simp only [hdot,hcross] at *
        linear_combination W 0 * hWD
      _ = (-W 1*t)*hdot W W := by rw [mul_assoc,htW]
  have hD₁ : D 1 = W 0*t := by
    apply (mul_right_cancel₀ hW.ne')
    calc
      D 1*hdot W W = W 0*hcross W D := by
        simp only [hdot,hcross] at *
        linear_combination W 1 * hWD
      _ = (W 0*t)*hdot W W := by rw [mul_assoc,htW]
  have ht₁ : |t| ≤ 1 := by
    have H : hdot D D = t^2 * hdot W W := by
      simp only [hdot,hD₀,hD₁]
      ring
    have hh : t^2 ≤ 1 := (mul_le_mul_right hW).mp (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  let m := (Real.sqrt (hdot W W))⁻¹
  have hm : m ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hW).ne'
  let u := m • W
  let v := (m/t) • D
  have hu : hdot u u=1 := by
    rw [hnorm_smul]
    dsimp [m]
    rw [inv_pow,Real.sq_sqrt hW.le,inv_mul_cancel₀ hW.ne']
  have hv₀ : v 0= -u 1 := by
    simp only [u,v,Pi.smul_apply,smul_eq_mul,hD₀]
    field_simp
    ring
  have hv₁ : v 1=u 0 := by
    simp only [u,v,Pi.smul_apply,smul_eq_mul,hD₁]
    field_simp
    ring
  have hv_scal : t • v = m • D := by
    dsimp [v]
    rw [smul_smul,show t*(m/t)=m by field_simp]
  refine ⟨u,v,2*m*A,2*m*σ*B,t,mul_ne_zero (mul_ne_zero (by norm_num) hm) hA,?_,ht,ht₁,?_,hv₀,hv₁,?_,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) hσ) hB
  · simpa [hdot,pow_two] using hu
  · rw [neg_smul,hv_scal]
    ext i
    simp only [u,W,D,X,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rw [hv_scal]
    ext i
    simp only [u,W,D,Z,Y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro n hU' hV'
    simp [u,v,W,D,X,Y,Z,hU',hV']

/-- The rotated imaginary normal covector on a lifted horizontal frame. -/
def quarticRotatedCovector (u v : Point) : Point →L[ℝ] ℝ :=
  let c := u 0
  let d := u 1
  let R := c^4-6*c^2*d^2+d^4
  let I := 4*c*d*(c^2-d^2)
  let ev (i : Fin 4) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let x := c • ev 0+d • ev 1
  let y := (-d) • ev 0+c • ev 1
  R • (ev 3-u 3 • x-v 3 • y)-I • (ev 2-u 2 • x-v 2 • y)

@[simp] private theorem quarticRotatedCovector_apply (u v w : Point) :
    quarticRotatedCovector u v w = rotatedValue u v w := by
  simp only [quarticRotatedCovector,rotatedValue,sub_apply,smul_apply,add_apply,proj_apply,smul_eq_mul]
  ring

private def KernelSlope (κ : ℝ) (n₁ n₂ : Point →L[ℝ] ℝ) : Prop :=
  ∀ w, n₁ w = 0 → n₂ w = 0 →
    |w 2| ≤ κ*(|w 0|+|w 1|) ∧ |w 3| ≤ κ*(|w 0|+|w 1|)

private theorem kernel_zero {κ : ℝ} {n₁ n₂ : Point →L[ℝ] ℝ}
    (H : KernelSlope κ n₁ n₂) {w : Point} (h₁ : n₁ w=0) (h₂ : n₂ w=0)
    (hx : w 0=0) (hy : w 1=0) : w=0 := by
  obtain ⟨h₂',h₃'⟩ := H w h₁ h₂
  simp only [hx,hy,abs_zero,add_zero,mul_zero,abs_nonpos_iff] at h₂' h₃'
  ext i
  fin_cases i <;> assumption

private theorem cross_ne_of_noncollinear {κ : ℝ} {n₁ n₂ : Point →L[ℝ] ℝ}
    (H : KernelSlope κ n₁ n₂) {U V : Point} (hU : U ≠ 0)
    (hU₁ : n₁ U=0) (hU₂ : n₂ U=0) (hV₁ : n₁ V=0) (hV₂ : n₂ V=0)
    (hcol : ¬ ∃ k : ℝ, V = k • U) : hcross U V ≠ 0 := by
  intro h
  have hz (k : ℝ) (hx : V 0-k*U 0=0) (hy : V 1-k*U 1=0) : V=k • U := by
    apply sub_eq_zero.mp
    apply kernel_zero H (by simp [hU₁,hV₁]) (by simp [hU₂,hV₂])
    · exact hx
    · exact hy
  apply hcol
  by_cases h₀ : U 0=0
  · have h₁ : U 1 ≠ 0 := fun he => hU (kernel_zero H hU₁ hU₂ h₀ he)
    have hv₀ : V 0=0 := by
      unfold hcross at h
      rw [h₀,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
      exact h.resolve_left h₁
    refine ⟨V 1/U 1,hz _ (by simp [h₀,hv₀]) ?_⟩
    field_simp
  · refine ⟨V 0/U 0,hz _ ?_ ?_⟩
    · field_simp
    · field_simp
      unfold hcross at h
      linear_combination h

private theorem rotated_annihilates_kernel {κ : ℝ} {n₁ n₂ : Point →L[ℝ] ℝ}
    (H : KernelSlope κ n₁ n₂) {u v : Point}
    (hu : u 0^2+u 1^2=1) (hv₀ : v 0= -u 1) (hv₁ : v 1=u 0)
    (hu₁ : n₁ u=0) (hu₂ : n₂ u=0) (hv₁' : n₁ v=0) (hv₂' : n₂ v=0)
    {w : Point} (hw₁ : n₁ w=0) (hw₂ : n₂ w=0) :
    quarticRotatedCovector u v w = 0 := by
  let x := u 0*w 0+u 1*w 1
  let z := -u 1*w 0+u 0*w 1
  let q := w-x • u-z • v
  have he : q = 0 := by
    apply kernel_zero H (by simp [q,hw₁,hu₁,hv₁']) (by simp [q,hw₂,hu₂,hv₂'])
    · simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hv₀,x,z]
      linear_combination -w 0 * hu
    · simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hv₁,x,z]
      linear_combination -w 1 * hu
  have hq (i : Fin 4) : w i-x*u i-z*v i=0 := congrFun he i
  simp only [quarticRotatedCovector_apply,rotatedValue]
  change _*(w 3-x*u 3-z*v 3)-_*(w 2-x*u 2-z*v 2)=0
  rw [hq,hq,mul_zero,mul_zero,sub_self]

private theorem kernel_lift_close {κ : ℝ} (hκ : 0 ≤ κ) {n₁ n₂ : Point →L[ℝ] ℝ}
    (H : KernelSlope κ n₁ n₂) {u : Point}
    (hu₁ : n₁ u=0) (hu₂ : n₂ u=0) (hu : u 0^2+u 1^2=1) :
    ‖u-horizontal (u 0) (u 1)‖ ≤ 2*κ := by
  have hp (i : Fin 4) (h : i=0 ∨ i=1) : |u i| ≤ 1 := by
    rcases h with rfl|rfl <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]
  have hs : κ*(|u 0|+|u 1|) ≤ 2*κ := by
    calc
      _ ≤ κ*(1+1) := mul_le_mul_of_nonneg_left (add_le_add (hp 0 (Or.inl rfl))
        (hp 1 (Or.inr rfl))) hκ
      _ = _ := by ring
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*κ)).mpr
  intro i
  fin_cases i
  · simp [horizontal, hκ]
  · simp [horizontal, hκ]
  · simpa [horizontal,Real.norm_eq_abs] using (H u hu₁ hu₂).1.trans hs
  · simpa [horizontal,Real.norm_eq_abs] using (H u hu₁ hu₂).2.trans hs

private theorem projectedSpray_smooth {a : ℝ} {y v : Point}
    (h : ContDiffAt ℝ 3 (acceleration a) (y,v)) :
    ContDiffAt ℝ 3 (projectedSpray a y) v :=
  (h.comp v (contDiffAt_const.prodMk contDiffAt_id)).const_smul (-1/2 : ℝ)

private theorem scalar_residual_eq {F : Point → Point} {U V : Point}
    (hU : DifferentiableAt ℝ F U) (hV : DifferentiableAt ℝ F V)
    (n : Point →L[ℝ] ℝ) :
    contactResidual (fun w => n (F w)) U V = n (fderiv ℝ F U V-fderiv ℝ F V U) := by
  change fderiv ℝ (n ∘ F) U V-fderiv ℝ (n ∘ F) V U = _
  rw [(n.hasFDerivAt.comp U hU.hasFDerivAt).fderiv,
    (n.hasFDerivAt.comp V hV.hasFDerivAt).fderiv, map_sub]
  rfl

private theorem signed_residual_ne {P : Point → ℝ} {u v : Point} {a t : ℝ}
    (ha : 0 < a) (ht : t ≠ 0) (ht₁ : |t| ≤ 1)
    (hP : ∀ c : ℝ, ∀ x : Point, P (c • x) = c^2*P x)
    (hDiff : ∀ s : ℝ, DifferentiableAt ℝ P (u+s • v))
    {e e₁ e₂ e₃ : ℝ → ℝ}
    (hval : ∀ s, P (u+s • v) = a*imagSlope s+e s)
    (h₁ : ∀ s, HasDerivAt e (e₁ s) s) (h₂ : ∀ s, HasDerivAt e₁ (e₂ s) s)
    (h₃ : ∀ s, HasDerivAt e₂ (e₃ s) s) (hc : Continuous e₃)
    (hb : ∀ s ∈ Icc (-1 : ℝ) 1, |e₃ s| ≤ 6*a) :
    contactResidual P (u+(-t) • v) (u+t • v) ≠ 0 := by
  have H : contactResidual P (u+(-|t|) • v) (u+|t| • v) ≠ 0 :=
    quartic_centered_contact_exclusion ha (abs_pos.mpr ht) ht₁ hP (hDiff _) (hDiff _)
      hval h₁ h₂ h₃ hc (fun s hs => hb s ⟨(neg_le_neg ht₁).trans hs.1,hs.2.trans ht₁⟩)
  rcases lt_or_gt_of_ne ht with hneg|hpos
  · rw [abs_of_neg hneg,neg_neg,contactResidual_swap] at H
    exact neg_ne_zero.mp H
  · rwa [abs_of_pos hpos] at H

/-- The actual coupled spray separates the simultaneous signed contacts
on every sufficiently horizontal common kernel, even at merging slopes. -/
theorem quartic_uniform_profile_separation {a : ℝ} (ha : 0 < a) :
    QuarticUniformProfileSeparation a := by
  obtain ⟨d,hd,huniform⟩ := uniform_rotated_error a (6*a) (by positivity)
  obtain ⟨ρ,hρ,hA⟩ := acceleration_smooth_uniform a
  refine ⟨min d ρ,lt_min hd hρ,d/4,by positivity,?_⟩
  intro y U V hy hU n₁ n₂ _ hU₁ hU₂ hV₁ hV₂ hker hres₁ hres₂
  by_contra hcol
  have hX := cross_ne_of_noncollinear hker hU hU₁ hU₂ hV₁ hV₂ hcol
  obtain ⟨u,v,k,l,t,hk,hl,ht,ht₁,hun,hv₀,hv₁,hkU,hlV,hK⟩ := bisector_lifts U V hX
  obtain ⟨hu₁,hv₁'⟩ := hK n₁ hU₁ hV₁
  obtain ⟨hu₂,hv₂'⟩ := hK n₂ hU₂ hV₂
  have hvn : v 0^2+v 1^2=1 := by rw [hv₀,hv₁]; nlinarith
  have hu' : ‖u-horizontal (u 0) (u 1)‖ < d :=
    (kernel_lift_close (by positivity) hker hu₁ hu₂ hun).trans_lt (by linarith)
  have hv' : ‖v-horizontal (-u 1) (u 0)‖ < d := by
    rw [← hv₀,← hv₁]
    exact (kernel_lift_close (by positivity) hker hv₁' hv₂' hvn).trans_lt (by linarith)
  obtain ⟨hsmooth,hbound⟩ := huniform y u v (hy.trans_le (min_le_left _ _)) hun hv₀ hv₁ hu' hv'
  let f := projectedSpray a y
  let n := quarticRotatedCovector u v
  let P := fun w => n (f w)
  have hF {w : Point} (hw : w ≠ 0) : DifferentiableAt ℝ f w :=
    (projectedSpray_smooth (hA y w (hy.trans_le (min_le_right _ _)) hw)).differentiableAt (by norm_num)
  have hV : V ≠ 0 := by rintro rfl; exact hX (by simp [hcross])
  have Pdiff {w : Point} (hw : w ≠ 0) : DifferentiableAt ℝ P w :=
    n.differentiableAt.comp w (hF hw)
  have Pquad (c : ℝ) (w : Point) : P (c • w) = c^2 * P w := by
    change n ((-1/2 : ℝ) • acceleration a (y,c • w)) = c^2*n ((-1/2 : ℝ) • acceleration a (y,w))
    rw [acceleration_velocity_smul,smul_comm (-1/2 : ℝ) (c^2),map_smul,smul_eq_mul]
  have hres : contactResidual P U V = 0 := by
    rw [scalar_residual_eq (hF hU) (hF hV)]
    apply rotated_annihilates_kernel hker hun hv₀ hv₁ hu₁ hu₂ hv₁' hv₂'
    · rwa [← scalar_residual_eq (hF hU) (hF hV)]
    · rwa [← scalar_residual_eq (hF hU) (hF hV)]
  let p : FrameData := (y,(u,v))
  let E := slopeError a
  let E₁ := slopeD E
  let E₂ := slopeD E₁
  let E₃ := slopeD E₂
  have h₀ (s : ℝ) : ContDiffAt ℝ 3 E (p,s) := hsmooth s
  have h₁ (s : ℝ) : ContDiffAt ℝ 2 E₁ (p,s) := slopeD_smooth (n := 2) (h₀ s)
  have h₂ (s : ℝ) : ContDiffAt ℝ 1 E₂ (p,s) := slopeD_smooth (n := 1) (h₁ s)
  have hc : Continuous (fun s => E₃ (p,s)) := continuous_iff_continuousAt.mpr fun s =>
    (slopeD_smooth (n := 0) (h₂ s)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hval (s : ℝ) : P (u+s • v) = a*imagSlope s+E (p,s) := by
    simp only [P,n,f,E,slopeError,slopePhase,p,quarticRotatedCovector_apply]
    ring
  have hne := signed_residual_ne ha ht ht₁ Pquad
    (fun s => Pdiff (lifted_slope_ne_zero u v hun hv₀ hv₁ s)) hval
    (fun s => slope_hasDeriv ((h₀ s).differentiableAt (by norm_num)))
    (fun s => slope_hasDeriv ((h₁ s).differentiableAt (by norm_num)))
    (fun s => slope_hasDeriv ((h₂ s).differentiableAt (by norm_num))) hc
    (fun s hs => (hbound s hs).le)
  rw [hkU,hlV,contactResidual_rescale Pquad (Pdiff hU) (Pdiff hV) hk hl,hres,mul_zero] at hne
  exact hne rfl

/-- On the whole closed slope interval the third derivative of the error
from the flat rotated profile is smaller than any prescribed positive bound,
uniformly over all lifted oriented frames close to the horizontal plane. -/
theorem quartic_rotated_slope_third_derivative_bound (a ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ (y u v : Point), ‖y‖ < ρ →
      u 0^2+u 1^2=1 → v 0= -u 1 → v 1=u 0 →
      ‖u-horizontal (u 0) (u 1)‖ < ρ → ‖v-horizontal (-u 1) (u 0)‖ < ρ →
      ∀ s ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv 3 (fun t => quarticRotatedCovector u v
          ((-1/2 : ℝ) • acceleration a (y,u+t • v))-a*imagSlope t) s| < ε := by
  obtain ⟨ρ,hρ,h⟩ := uniform_rotated_error a ε hε
  refine ⟨ρ,hρ,?_⟩
  intro y u v hy hu hv₀ hv₁ hu' hv' s hs
  obtain ⟨h₀,hb⟩ := h y u v hy hu hv₀ hv₁ hu' hv'
  let p : FrameData := (y,(u,v))
  let E := slopeError a
  let E₁ := slopeD E
  let E₂ := slopeD E₁
  let E₃ := slopeD E₂
  have h₁ (s : ℝ) : ContDiffAt ℝ 2 E₁ (p,s) := slopeD_smooth (n := 2) (h₀ s)
  have h₂ (s : ℝ) : ContDiffAt ℝ 1 E₂ (p,s) := slopeD_smooth (n := 1) (h₁ s)
  have hD₁ : deriv (fun t => E (p,t)) = fun t => E₁ (p,t) :=
    funext fun t => (slope_hasDeriv ((h₀ t).differentiableAt (by norm_num))).deriv
  have hD₂ : deriv (fun t => E₁ (p,t)) = fun t => E₂ (p,t) :=
    funext fun t => (slope_hasDeriv ((h₁ t).differentiableAt (by norm_num))).deriv
  have hD₃ : deriv (fun t => E₂ (p,t)) = fun t => E₃ (p,t) :=
    funext fun t => (slope_hasDeriv ((h₂ t).differentiableAt (by norm_num))).deriv
  have he : (fun t => quarticRotatedCovector u v
      ((-1/2 : ℝ) • acceleration a (y,u+t • v))-a*imagSlope t) = fun t => E (p,t) := by
    funext t
    simp only [quarticRotatedCovector_apply]
    rfl
  rw [he,show (3 : ℕ) = 2+1 by rfl,iteratedDeriv_succ,
    show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hD₁,hD₂,hD₃]
  exact hb s hs

open KKM.ShortGeodesicChart KKM.HullInterpolation KKM.TangentChord

/-- Normal determinants tend uniformly to zero at attained maxima of the
coupled quartic hull, with the transverse test discharged by its spray. -/
theorem quartic_maximizer_normal_det_decay {a : ℝ} (ha : 0 < a)
    (g : ShortExponential (acceleration a) 0) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ), (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      (B 0*C 1-B 1*C 0 ≠ 0) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let H := shortHull g G
        let Q := closure H
        ∀ x ∈ H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q x →
          ∀ m₁ m₂ : Point →L[ℝ] ℝ, ‖m₁‖ = 1 → ‖m₂‖ = 1 →
            ArcSupport Q x m₁ → ArcSupport Q x m₂ →
            |normalSupportDet m₁ m₂| < δ :=
  quartic_maximizer_normal_det_of_profile_separation ha g (quartic_uniform_profile_separation ha)

end
end KKM.CoupledQuarticSpray
