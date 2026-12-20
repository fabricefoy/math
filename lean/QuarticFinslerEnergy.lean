import QuarticFinslerSpray
import Mathlib.Analysis.Normed.Group.Bounded

/-! Homogeneity, coercivity and the physical rescaling of the quartic energy. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open private velocity_energy_D D_apply_sum from QuarticFinslerSpray

namespace KKM.QuarticFinslerThickness

open CoordinateMetricJet

theorem sqSpeed_smul (r : ℝ) (v : Point) :
    sqSpeed (r • v) = r^2 * sqSpeed v := by
  simp only [sqSpeed,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem quarticRatio_smul (r : ℝ) (v : Point) :
    quarticRatio (r • v) = r^2 * quarticRatio v := by
  by_cases hr : r = 0
  · subst r
    simp [quarticRatio,sqSpeed]
  have hnum : (r*v 0)^4-6*(r*v 0)^2*(r*v 1)^2+(r*v 1)^4 =
      r^4*(v 0^4-6*v 0^2*v 1^2+v 1^4) := by ring
  simp only [quarticRatio,sqSpeed_smul,Pi.smul_apply,smul_eq_mul,hnum]
  rw [show r^4 = r^2*r^2 by ring,mul_assoc,mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hr)]

theorem abs_quarticRatio_le (v : Point) : |quarticRatio v| ≤ sqSpeed v := by
  by_cases hv : v = 0
  · subst v
    simp [quarticRatio,sqSpeed]
  have hs := sqSpeed_pos hv
  have hxy : v 0^2+v 1^2 ≤ sqSpeed v := by
    simp only [sqSpeed,Fin.sum_univ_three]
    linarith [sq_nonneg (v 2)]
  have hb : |v 0^4-6*v 0^2*v 1^2+v 1^4| ≤ (v 0^2+v 1^2)^2 := by
    refine abs_le.2 ⟨?_,?_⟩
    · nlinarith only [sq_nonneg (v 0^2-v 1^2)]
    · nlinarith only [sq_nonneg (v 0*v 1)]
  rw [quarticRatio,abs_div,abs_of_pos hs,div_le_iff₀ hs,← pow_two]
  exact hb.trans (pow_le_pow_left₀ (by positivity) hxy _)

theorem quartic_energy_coercive (a : ℝ) {x : Point}
    (hx : |2*a*x 2| ≤ 1/4) (v : Point) :
    sqSpeed v/4 ≤ energy a x v ∧ energy a x v ≤ 3*sqSpeed v/4 := by
  have H := mul_le_mul hx (abs_quarticRatio_le v) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [← abs_mul] at H
  unfold energy
  constructor <;> linarith only [(abs_le.mp H).1,(abs_le.mp H).2]

theorem energy_smul (a : ℝ) (x v : Point) (r : ℝ) :
    energy a x (r • v) = r^2 * energy a x v := by
  rw [energy,sqSpeed_smul,quarticRatio_smul,energy]
  ring

private theorem D_comp_smul (f : Point → ℝ) (v : Point) (r : ℝ) (i : Fin 3)
    (hf : DifferentiableAt ℝ f (r • v)) :
    D i (fun u => f (r • u)) v = r * D i f (r • v) := by
  let L : Point →L[ℝ] Point := r • ContinuousLinearMap.id ℝ Point
  have hh := hf.hasFDerivAt.comp v (L.hasFDerivAt (x := v))
  have he := congrArg (fun m : Point →L[ℝ] ℝ => m (axis i)) hh.fderiv
  simpa [D,L,ContinuousLinearMap.comp_apply,smul_eq_mul] using he

private theorem D_of_homogeneous {f : Point → ℝ} {r : ℝ} (hr : r ≠ 0) {v : Point}
    (h : ∀ w, f (r • w) = r^2*f w)
    (hv : DifferentiableAt ℝ f v) (hrv : DifferentiableAt ℝ f (r • v)) (i : Fin 3) :
    D i f (r • v) = r * D i f v := by
  have H := D_comp_smul f v r i hrv
  rw [show (fun w => f (r • w)) = fun w => r^2*f w from funext h,D_scale _ _ hv] at H
  apply mul_left_cancel₀ hr
  linear_combination -H

private theorem ratio_D_smul {r : ℝ} (hr : r ≠ 0) {v : Point} (hv : v ≠ 0) (i : Fin 3) :
    D i quarticRatio (r • v) = r * D i quarticRatio v := by
  exact D_of_homogeneous hr (quarticRatio_smul r)
    ((quarticRatio_smooth (n := 1) hv).differentiableAt (by norm_num))
    ((quarticRatio_smooth (n := 1) (smul_ne_zero hr hv)).differentiableAt (by norm_num)) i

private theorem ratio_DD_smul {r : ℝ} (hr : r ≠ 0) {v : Point} (hv : v ≠ 0) (i j : Fin 3) :
    D j (D i quarticRatio) (r • v) = D j (D i quarticRatio) v := by
  have hne : r • v ≠ 0 := smul_ne_zero hr hv
  have h : (fun w => D i quarticRatio (r • w)) =ᶠ[𝓝 v] fun w => r*D i quarticRatio w := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact ratio_D_smul hr hw i
  have H := D_comp_smul (D i quarticRatio) v r j (D_diff i (quarticRatio_smooth hne))
  rw [(D_congr j h).eq_of_nhds,D_scale _ _ (D_diff i (quarticRatio_smooth hv))] at H
  exact mul_left_cancel₀ hr H.symm

theorem fundamental_smul (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    fundamental a x (r • v) = fundamental a x v := by
  ext i j
  rw [fundamental_eq a _ _ (smul_ne_zero hr hv),fundamental_eq a _ _ hv,ratio_DD_smul hr hv]

theorem quarticSpray_smul (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    quarticSpray a x (r • v) = r^2 • quarticSpray a x v := by
  have hF : force a x (r • v) = r^2 • force a x v := by
    funext i
    change force a x (r • v) i = r^2 * force a x v i
    rw [force_eq a _ _ (smul_ne_zero hr hv),force_eq a _ _ hv,ratio_D_smul hr hv,quarticRatio_smul]
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [quarticSpray,quarticSpray,fundamental_smul a x hv hr,hF,Matrix.mulVec_smul,smul_comm]

private def ratioGradient (v : Point) := fderiv ℝ quarticRatio v
private def ratioHessian (v : Point) := fderiv ℝ ratioGradient v

private theorem gradient_smooth {n : WithTop ℕ∞} {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ n ratioGradient v :=
  (quarticRatio_smooth (n := n+1) hv).fderiv_right le_rfl

private theorem gradient_smul {r : ℝ} (hr : r ≠ 0) {v : Point} (hv : v ≠ 0) :
    ratioGradient (r • v) = r • ratioGradient v := by
  let L : Point →L[ℝ] Point := r • ContinuousLinearMap.id ℝ Point
  have H := (((quarticRatio_smooth (n := 1) (smul_ne_zero hr hv)).differentiableAt
    (by norm_num)).hasFDerivAt.comp v (L.hasFDerivAt (x := v)))
  have H' := (((quarticRatio_smooth (n := 1) hv).differentiableAt
    (by norm_num)).hasFDerivAt.const_smul (r^2))
  have HH := H.unique (H'.congr_of_eventuallyEq (Eventually.of_forall (quarticRatio_smul r)))
  ext w
  have he := congrArg (fun M : Point →L[ℝ] ℝ => M w) HH
  change ratioGradient (r • v) (r • w) = r^2 * ratioGradient v w at he
  rw [map_smul, smul_eq_mul] at he
  change _ = r * ratioGradient v w
  apply mul_left_cancel₀ hr
  linear_combination he

private theorem hessian_smul {r : ℝ} (hr : r ≠ 0) {v : Point} (hv : v ≠ 0) :
    ratioHessian (r • v) = ratioHessian v := by
  let L : Point →L[ℝ] Point := r • ContinuousLinearMap.id ℝ Point
  have H := (((gradient_smooth (n := 1) (smul_ne_zero hr hv)).differentiableAt
    (by norm_num)).hasFDerivAt.comp v (L.hasFDerivAt (x := v)))
  have H' := (((gradient_smooth (n := 1) hv).differentiableAt
    (by norm_num)).hasFDerivAt.const_smul r)
  have he : (fun w => ratioGradient (r • w)) =ᶠ[𝓝 v] fun w => r • ratioGradient w := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact gradient_smul hr hw
  have HH := H.unique (H'.congr_of_eventuallyEq he)
  ext w x
  have he := congrArg (fun A : Point →L[ℝ] Point →L[ℝ] ℝ => A w) HH
  change ratioHessian (r • v) (r • w) = r • ratioHessian v w at he
  rw [map_smul] at he
  exact congrArg (fun A : Point →L[ℝ] ℝ => A x) (smul_right_injective _ hr he)

theorem quarticRatio_derivative_bounds :
    ∃ B > (0 : ℝ), ∀ v : Point, v ≠ 0 →
      ‖fderiv ℝ quarticRatio v‖ ≤ B*‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ quarticRatio) v‖ ≤ B := by
  let S := Metric.sphere (0 : Point) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hn (w : Point) (hw : w ∈ S) : ‖w‖ = 1 := by
    simpa [S,Metric.mem_sphere,dist_zero_right] using hw
  have hne (w : Point) (hw : w ∈ S) : w ≠ 0 := by
    intro he; simpa [he] using hn w hw
  have hcg : ContinuousOn ratioGradient S := fun w hw =>
    (gradient_smooth (n := 0) (hne w hw)).continuousAt.continuousWithinAt
  have hch : ContinuousOn ratioHessian S := fun w hw => by
    have H : ContDiffAt ℝ 0 ratioHessian w :=
      (gradient_smooth (n := (0 : WithTop ℕ∞)+1) (hne w hw)).fderiv_right le_rfl
    exact H.continuousAt.continuousWithinAt
  have hcg' : IsCompact (ratioGradient '' S) := hS.image_of_continuousOn hcg
  have hch' : IsCompact (ratioHessian '' S) := hS.image_of_continuousOn hch
  obtain ⟨Cg,hg⟩ := Bornology.IsBounded.exists_norm_le (E := Point →L[ℝ] ℝ) hcg'.isBounded
  obtain ⟨Ch,hh⟩ := Bornology.IsBounded.exists_norm_le (E := Point →L[ℝ] (Point →L[ℝ] ℝ)) hch'.isBounded
  let B := max 1 (max Cg Ch)
  refine ⟨B,zero_lt_one.trans_le (le_max_left _ _),fun v hv => ?_⟩
  let w := ‖v‖⁻¹ • v
  have hnv := norm_pos_iff.mpr hv
  have hw : w ∈ S := by
    simp [S,dist_zero_right,w,norm_smul,abs_of_pos (inv_pos.mpr hnv),hnv.ne']
  have hvw : ‖v‖ • w = v := by simp [w,smul_smul,hnv.ne']
  change ‖ratioGradient v‖ ≤ B*‖v‖ ∧ ‖ratioHessian v‖ ≤ B
  rw [← hvw,gradient_smul hnv.ne' (hne w hw),hessian_smul hnv.ne' (hne w hw),
    norm_smul,Real.norm_eq_abs,abs_of_pos hnv,hn w hw,mul_one]
  exact ⟨by
    rw [mul_comm B]
    exact (norm_smul_le (‖v‖ : ℝ) (ratioGradient w)).trans (by
      rw [Real.norm_eq_abs,abs_of_pos hnv]
      exact mul_le_mul_of_nonneg_left ((hg _ ⟨w,hw,rfl⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))) hnv.le),
    (hh _ ⟨w,hw,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem sqSpeed_le_norm (v : Point) : sqSpeed v ≤ 3*‖v‖^2 := by
  have h (i : Fin 3) : (v i)^2 ≤ ‖v‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (show |v i| ≤ ‖v‖ from norm_le_pi_norm v i) _
  simp only [sqSpeed,Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

/-- A uniform first-order remainder for the quartic profile. The base
velocity is nonzero, and the comparison velocity may be zero. -/
theorem quarticRatio_uniform_remainder :
    ∃ C > (0 : ℝ), ∀ v w : Point, v ≠ 0 →
      |quarticRatio w-quarticRatio v-fderiv ℝ quarticRatio v (w-v)| ≤ C*‖w-v‖^2 := by
  obtain ⟨B,hB,h⟩ := quarticRatio_derivative_bounds
  refine ⟨39+2*B,by positivity,fun v w hv => ?_⟩
  let d := w-v
  by_cases hn : ‖d‖ < ‖v‖/2
  · let γ (t : ℝ) := v+t • d
    have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ≠ 0 := by
      intro he
      have hv' : v = -(t • d) := by
        apply eq_neg_of_add_eq_zero_left
        exact he
      have H : ‖v‖ = t*‖d‖ := calc
        ‖v‖ = ‖-(t • d)‖ := congrArg norm hv'
        _ = _ := by rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (not_le_of_gt (norm_pos_iff.mpr hv)) (by linarith only
        [H,(mul_le_of_le_one_left (norm_nonneg d) ht.2),hn])
    have hd (t : ℝ) : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add v
    have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (ratioGradient ∘ γ) (ratioHessian (γ t) d) (Icc 0 1) t :=
      (((gradient_smooth (n := 1) (hg t ht)).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).hasDerivWithinAt
    have hGbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖ratioHessian (γ t) d‖ ≤ B*‖d‖ :=
      ((ratioHessian (γ t)).le_opNorm d).trans (mul_le_mul_of_nonneg_right
        (h _ (hg t ht)).2 (norm_nonneg _))
    let error (t : ℝ) := quarticRatio (γ t)-t*(ratioGradient v d)
    have hE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt error ((ratioGradient (γ t)-ratioGradient v) d) (Icc 0 1) t := by
      have H := (((quarticRatio_smooth (n := 1) (hg t ht)).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).sub
          ((hasDerivAt_id t).mul_const (ratioGradient v d))
      simpa [error,ratioGradient,Function.comp_def] using H.hasDerivWithinAt (s := Icc 0 1)
    have hg₀ : γ 0 = v := by simp [γ]
    have hEbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        ‖(ratioGradient (γ t)-ratioGradient v) d‖ ≤ B*‖d‖^2 := by
      have H := norm_image_sub_le_of_norm_deriv_le_segment' hG
        (fun s hs => hGbound s (Ico_subset_Icc_self hs)) t (Ico_subset_Icc_self ht)
      simp only [Function.comp_apply,hg₀,sub_zero] at H
      calc
        _ ≤ ‖ratioGradient (γ t)-ratioGradient v‖*‖d‖ := (ratioGradient (γ t)-ratioGradient v).le_opNorm d
        _ ≤ (B*‖d‖)*‖d‖ := mul_le_mul_of_nonneg_right
          (H.trans (mul_le_of_le_one_right (by positivity) ht.2.le)) (norm_nonneg _)
        _ = _ := by ring
    have H := norm_image_sub_le_of_norm_deriv_le_segment_01' hE hEbound
    have hg₁ : γ 1 = w := by simp [γ,d]
    simp only [error,hg₀,hg₁,one_mul,zero_mul,sub_zero,Real.norm_eq_abs] at H
    change |quarticRatio w-quarticRatio v-ratioGradient v d| ≤ _
    rw [show quarticRatio w-quarticRatio v-ratioGradient v d =
      quarticRatio w-ratioGradient v d-quarticRatio v by ring]
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have hnv : ‖v‖ ≤ 2*‖d‖ := by linarith [le_of_not_gt hn]
    have hnw : ‖w‖ ≤ 3*‖d‖ := by
      have hw : w = d+v := (sub_add_cancel w v).symm
      calc
        ‖w‖ = ‖d+v‖ := congrArg norm hw
        _ ≤ ‖d‖+‖v‖ := norm_add_le ..
        _ ≤ _ := by linarith
    have hv' := (abs_quarticRatio_le v).trans ((sqSpeed_le_norm v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnv 2) (by norm_num : (0 : ℝ) ≤ 3)))
    have hw' := (abs_quarticRatio_le w).trans ((sqSpeed_le_norm w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnw 2) (by norm_num : (0 : ℝ) ≤ 3)))
    have hd' := ((ratioGradient v).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right ((h v hv).1.trans
        (mul_le_mul_of_nonneg_left hnv hB.le)) (norm_nonneg _))
    change |quarticRatio w-quarticRatio v-ratioGradient v d| ≤ _
    have H := (abs_sub_le (quarticRatio w-quarticRatio v) 0 (ratioGradient v d))
    simp only [sub_zero,zero_sub,abs_neg] at H
    exact H.trans (by
      have hsum : |quarticRatio w-quarticRatio v| ≤ |quarticRatio w|+|quarticRatio v| := by
        simpa [sub_eq_add_neg] using abs_add_le (quarticRatio w) (-quarticRatio v)
      rw [Real.norm_eq_abs] at hd'
      nlinarith only [hsum,hv',hw',hd'])

private theorem sq_norm_le_sqSpeed (v : Point) : ‖v‖^2 ≤ sqSpeed v := by
  have hn : 0 ≤ sqSpeed v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖v‖ ≤ Real.sqrt (sqSpeed v) := by
    refine (pi_norm_le_iff_of_nonneg (x := v) (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : (v i)^2 ≤ sqSpeed v := Finset.single_le_sum (f := fun j => v j^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    change |v i| ≤ Real.sqrt (sqSpeed v)
    by_contra! h
    have H := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs,Real.sq_sqrt hn] at H
    exact (not_lt_of_ge hi) H
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hn)

/-- The work terms from the position and velocity derivatives of the energy. -/
def energyWork (a : ℝ) (x v dx dv : Point) : ℝ :=
  (∑ i, D i (energy a x) v * dv i) - 2*a*quarticRatio v*dx 2

/-- Uniform coercivity of the relative energy for every comparison velocity,
including velocity zero. Only the reference speed needs to be small. -/
theorem quartic_energy_support :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (a : ℝ) (x v y w : Point), v ≠ 0 →
      |2*a*y 2| * C ≤ 1/4 → |2*a| * B*‖v‖ ≤ 1/8 →
      ‖w-v‖^2/4 - ‖y-x‖*‖w-v‖/8 ≤
        energy a y w-energy a x v-energyWork a x v (y-x) (w-v) := by
  obtain ⟨B,hB,hgrad⟩ := quarticRatio_derivative_bounds
  obtain ⟨C,hC,hrem⟩ := quarticRatio_uniform_remainder
  refine ⟨B,hB,C,hC,fun a x v y w hv hY hV => ?_⟩
  let d := w-v
  let e := y-x
  let q := fderiv ℝ quarticRatio v
  have hs : sqSpeed w/2 - sqSpeed v/2 - (∑ i, v i*d i) = sqSpeed d/2 := by
    unfold sqSpeed
    simp only [Fin.sum_univ_three,d,Pi.sub_apply]
    ring
  have hw : energyWork a x v e d = (∑ i, v i*d i)-2*a*x 2*q d-2*a*quarticRatio v*e 2 := by
    simp only [energyWork,velocity_energy_D a x v hv,sub_mul,Finset.sum_sub_distrib]
    congr 1
    rw [D_apply_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdecomp : energy a y w-energy a x v-energyWork a x v e d =
      sqSpeed d/2 - 2*a*y 2*(quarticRatio w-quarticRatio v-q d) -2*a*e 2*q d := by
    rw [hw]
    unfold energy
    change _ = sqSpeed d/2 - 2*a*y 2*(quarticRatio w-quarticRatio v-q d) -
      2*a*(y 2-x 2)*q d
    dsimp only [e,Pi.sub_apply]
    linear_combination hs
  have h₁ : 2*a*y 2*(quarticRatio w-quarticRatio v-q d) ≤ ‖d‖^2/4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have H := mul_le_mul_of_nonneg_left (hrem v w hv) (abs_nonneg (2*a*y 2))
    exact H.trans (by
      change |2*a*y 2| * (C*‖d‖^2) ≤ _
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hY (sq_nonneg _)).trans_eq (by ring))
  have h₂ : 2*a*e 2*q d ≤ ‖e‖*‖d‖/8 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    have HQ : |q d| ≤ B*‖v‖*‖d‖ :=
      (q.le_opNorm d).trans (mul_le_mul_of_nonneg_right (hgrad v hv).1 (norm_nonneg _))
    calc
      _ ≤ (|2*a| * ‖e‖)*(B*‖v‖*‖d‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm e 2) (abs_nonneg _)) HQ (abs_nonneg _) (by positivity)
      _ = (|2*a| * B*‖v‖)*(‖e‖*‖d‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hV (by positivity)).trans_eq (by ring)
  change ‖d‖^2/4-‖e‖*‖d‖/8 ≤ energy a y w-energy a x v-energyWork a x v e d
  rw [hdecomp]
  linarith only [h₁,h₂,sq_norm_le_sqSpeed d]

set_option maxHeartbeats 600000 in
/-- At each interior time the physical rescaling solves the Euler--Lagrange
equation of the original energy. -/
theorem physical_eulerLagrange (a : ℝ) {r : ℝ} (hr : r ≠ 0) {X V : ℝ → Point} {t : ℝ}
    (hv : V t ≠ 0) (hdet : (fundamental a (r • X t) (V t)).det ≠ 0)
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V ((-2*r) • quarticSpray a (r • X t) (V t)) t) (i : Fin 3) :
    HasDerivAt (fun s => D i (energy a (r • X s)) (r • V s))
      (D i (fun x => energy a x (r • V t)) (r • X t)) t := by
  have hacc : r • ((-2*r) • quarticSpray a (r • X t) (V t)) =
      (-2 : ℝ) • quarticSpray a (r • X t) (r • V t) := by
    rw [quarticSpray_smul a _ hv hr,smul_smul,smul_smul]
    congr 1
    ring
  have hV' := hV.const_smul r
  rw [hacc] at hV'
  have hdet' : (fundamental a (r • X t) (r • V t)).det ≠ 0 := by
    rwa [fundamental_smul a _ hv hr]
  exact eulerLagrange_of_quarticSpray a (X := fun s => r • X s) (V := fun s => r • V s)
    (smul_ne_zero hr hv) hdet' (hX.const_smul r) hV' i

end KKM.QuarticFinslerThickness
