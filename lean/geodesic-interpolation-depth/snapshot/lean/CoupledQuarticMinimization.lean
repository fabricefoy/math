import CoupledQuarticSeparation
import FinslerActionComparison

/-! The energy and Euler--Lagrange comparison for the four-dimensional metric. -/

open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Interval Matrix

namespace KKM.CoupledQuarticSpray
open CoordinateMetricJet intervalIntegral
open KKM.FinslerAction (Curve continuous_extend primitive_eq_sub square_mean_le)
open KKM.QuarticFinslerThickness (Time t₀ t₁ time time_eq)
open private profile_smul from CoupledQuarticRegularity
open private fderiv_smul_of_homogeneous from SprayFiveArcDescent
open private D_affine_position from CoupledQuarticSpray

noncomputable section
set_option maxHeartbeats 3200000

private theorem speedSq_smul (v : Point) (c : ℝ) : speedSq (c • v) = c^2*speedSq v := by
  simp only [speedSq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem energy_smul (a : ℝ) (x v : Point) (c : ℝ) :
    energy a x (c • v) = c^2*energy a x v := by
  rw [energy,speedSq_smul,(profile_smul c v).1,(profile_smul c v).2,energy]
  ring

private theorem profile_bounds {f : Point → ℝ}
    (hF : ∀ v ≠ (0 : Point), ContDiffAt ℝ 2 f v)
    (hhom : ∀ (c : ℝ) (v : Point), f (c • v) = c^2*f v) :
    (∀ v, DifferentiableAt ℝ f v) ∧
    ∃ C > (0 : ℝ), ∀ v w : Point,
      ‖fderiv ℝ f v‖ ≤ C*‖v‖ ∧
      |f w-f v-fderiv ℝ f v (w-v)| ≤ C*‖w-v‖^2 := by
  let F (p : Phase) : Point := normal (f p.2) 0
  have hsm (v : Point) (hv : v ≠ 0) : ContDiffAt ℝ 2 F (0,v) := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_const
    · change ContDiffAt ℝ 2 (fun p : Phase => f p.2) (0,v)
      exact (hF v hv).comp ((0 : Point),v) contDiffAt_snd
    · exact contDiffAt_const
  have hQ (x v : Point) (r : ℝ) : F (x,r • v) = r^2 • F (x,v) := by
    ext i
    fin_cases i <;> simp [F,normal,hhom,Pi.smul_apply,smul_eq_mul]
  obtain ⟨ρ,hρ,K,hD,_,hrest,hLip,_⟩ := homogeneous_c11 hQ hsm
  let j : Point →L[ℝ] Phase := inr ℝ Point Point
  let e : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hball (w : Point) (hw : ‖w‖ < ρ) : j w ∈ ball ((0 : Point),(0 : Point)) ρ := by
    simpa [j,mem_ball,Prod.dist_eq,dist_zero_right,hρ] using hw
  have heq : e ∘ F ∘ j = f := by
    ext w
    simp [e,F,j,normal]
  have hdiff (v : Point) : DifferentiableAt ℝ f v := by
    by_cases hv : v=0
    · subst v
      rw [← heq]
      exact e.differentiableAt.comp 0
        ((hrest 0 (hball 0 (by simpa using hρ))).differentiableAt.comp 0 j.differentiableAt)
    · exact (hF v hv).differentiableAt (by norm_num)
  have fD (v : Point) (hv : ‖v‖ < ρ) :
      fderiv ℝ f v = e.comp ((fderiv ℝ F (j v)).comp j) := by
    rw [← heq]
    exact (e.hasFDerivAt.comp v ((hD (j v) (hball v hv)).hasFDerivAt.comp v j.hasFDerivAt)).fderiv
  have fD₀ : fderiv ℝ f 0 = 0 := by
    rw [fD 0 (by simpa using hρ)]
    rw [j.map_zero]
    change e.comp ((fderiv ℝ F ((0 : Point),(0 : Point))).comp j) = 0
    rw [(hrest 0 (hball 0 (by simpa using hρ))).fderiv]
    simp
  let C := 1+‖e‖*(K : ℝ)*‖j‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hlocal (v w : Point) (hv : ‖v‖ < ρ) (hw : ‖w‖ < ρ) :
      ‖fderiv ℝ f v-fderiv ℝ f w‖ ≤ C*‖v-w‖ := by
    rw [fD _ hv,fD _ hw,← comp_sub,← sub_comp]
    have H := hLip.dist_le_mul _ (hball v hv) _ (hball w hw)
    rw [dist_eq_norm,dist_eq_norm,← j.map_sub] at H
    have hj : ‖j (v-w)‖ = ‖v-w‖ := by simp [j,Prod.norm_def]
    rw [hj] at H
    calc
      _ ≤ ‖e‖*(‖fderiv ℝ F (j v)-fderiv ℝ F (j w)‖*‖j‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖e‖*((K : ℝ)*‖v-w‖*‖j‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by dsimp [C]; nlinarith [norm_nonneg (v-w)]
  have hscale (v : Point) (c : ℝ) (hc : c ≠ 0) :
      fderiv ℝ f (c • v) = c • fderiv ℝ f v :=
    fderiv_smul_of_homogeneous hhom hc (hdiff v)
  have hglobal (v w : Point) : ‖fderiv ℝ f v-fderiv ℝ f w‖ ≤ C*‖v-w‖ := by
    let r := ρ/(1+‖v‖+‖w‖)
    have hr : 0 < r := by dsimp [r]; positivity
    have hs (x : Point) (hx : ‖x‖ ≤ ‖v‖+‖w‖) : ‖r • x‖ < ρ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      dsimp [r]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
    have H := hlocal (r • v) (r • w) (hs v (le_add_of_nonneg_right (norm_nonneg _)))
      (hs w (le_add_of_nonneg_left (norm_nonneg _)))
    rw [hscale _ _ hr.ne',hscale _ _ hr.ne'] at H
    have e₁ : r • fderiv ℝ f v-r • fderiv ℝ f w = r • (fderiv ℝ f v-fderiv ℝ f w) :=
      (smul_sub _ _ _).symm
    have e₂ : r • v-r • w = r • (v-w) := (smul_sub _ _ _).symm
    simp only [e₁,e₂,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
    rw [show C*(r*‖v-w‖) = r*(C*‖v-w‖) by ring] at H
    let A := fderiv ℝ f v-fderiv ℝ f w
    apply opNorm_le_bound _ (by positivity)
    intro x
    have Hx := (r • A : Point →L[ℝ] ℝ).le_opNorm x
    change ‖r * A x‖ ≤ ‖r • A‖ * ‖x‖ at Hx
    rw [norm_mul,Real.norm_eq_abs r,abs_of_pos hr] at Hx
    apply (mul_le_mul_left hr).mp
    exact (Hx.trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))).trans_eq (by ring)
  refine ⟨hdiff,C,hC,fun v w => ⟨?_,?_⟩⟩
  · simpa [fD₀] using hglobal v 0
  · let d := w-v
    let γ (t : ℝ) := v+t • d
    have hγ (t : ℝ) : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add v
    let error (t : ℝ) := f (γ t)-t*fderiv ℝ f v d
    have hE (t : ℝ) : HasDerivAt error ((fderiv ℝ f (γ t)-fderiv ℝ f v) d) t := by
      simpa [error,Function.comp_def] using
        (((hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).sub
          ((hasDerivAt_id t).mul_const (fderiv ℝ f v d)))
    have hB (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        ‖(fderiv ℝ f (γ t)-fderiv ℝ f v) d‖ ≤ C*‖d‖^2 := by
      have H := hglobal (γ t) v
      rw [show γ t-v=t • d by simp [γ,add_comm],norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at H
      apply ((fderiv ℝ f (γ t)-fderiv ℝ f v).le_opNorm d).trans
      exact (mul_le_mul_of_nonneg_right (H.trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) hC.le))
        (norm_nonneg _)).trans_eq (by ring)
    have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hE t).hasDerivWithinAt) hB
    have hγ₁ : γ 1 = w := by simp [γ,d,add_comm]
    simp only [error,γ,zero_smul,add_zero,zero_mul,sub_zero,one_mul,Real.norm_eq_abs] at H
    rw [show v+(1 : ℝ) • d=w by exact hγ₁] at H
    rw [show f w-f v-fderiv ℝ f v d=f w-fderiv ℝ f v d-f v by ring]
    exact H

private theorem real_bounds :
    (∀ v, DifferentiableAt ℝ reProfile v) ∧
    ∃ C > (0 : ℝ), ∀ v w : Point,
      ‖fderiv ℝ reProfile v‖ ≤ C*‖v‖ ∧
      |reProfile w-reProfile v-fderiv ℝ reProfile v (w-v)| ≤ C*‖w-v‖^2 :=
  profile_bounds (fun _ h => (profiles_smooth h).1) (fun c v => (profile_smul c v).1)

private theorem imag_bounds :
    (∀ v, DifferentiableAt ℝ imProfile v) ∧
    ∃ C > (0 : ℝ), ∀ v w : Point,
      ‖fderiv ℝ imProfile v‖ ≤ C*‖v‖ ∧
      |imProfile w-imProfile v-fderiv ℝ imProfile v (w-v)| ≤ C*‖w-v‖^2 :=
  profile_bounds (fun _ h => (profiles_smooth h).2) (fun c v => (profile_smul c v).2)

private theorem energy_cont (a : ℝ) : Continuous (fun p : Phase => energy a p.1 p.2) := by
  have hR := (show Differentiable ℝ reProfile from real_bounds.1).continuous
  have hI := (show Differentiable ℝ imProfile from imag_bounds.1).continuous
  have hS : Continuous speedSq := by unfold speedSq; fun_prop
  have hx (i : Fin 4) : Continuous (fun p : Phase => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  unfold energy
  exact ((hS.comp continuous_snd).div_const 2).sub
    (continuous_const.mul (((hx 2).mul (hR.comp continuous_snd)).add
      ((hx 3).mul (hI.comp continuous_snd))))

private theorem D_apply_sum4 (f : Point → ℝ) (v w : Point) :
    fderiv ℝ f v w = ∑ j, w j*D j f v := by
  have H : ∑ j, w j • axis j = w := by
    simp_rw [axis,← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  conv_lhs => rw [← H]
  simp [D]

private theorem spatial_partial (a : ℝ) (x v : Point) (i : Fin 4) :
    D i (fun y => energy a y v) x =
      -(2*a*reProfile v*(if i = 2 then 1 else 0)+2*a*imProfile v*(if i = 3 then 1 else 0)) := by
  rw [show (fun y => energy a y v) = fun y => speedSq v/2 -
    ((2*a*reProfile v)*y 2+(2*a*imProfile v)*y 3) by ext y; unfold energy; ring]
  exact D_affine_position i x _ _ _

private theorem fundamental_nonsingular (a : ℝ) :
    ∃ d > (0 : ℝ), ∀ x v : Point, ‖x‖ < d → v ≠ 0 → (fundamental a x v).det ≠ 0 := by
  let f (p : Phase) := (fundamental a p.1 p.2).det
  have hc (p : Phase) (hv : p.2 ≠ 0) : ContinuousAt f p := by
    have h (i j : Fin 4) : ContDiffAt ℝ 0 (fun z : Phase => fundamental a z.1 z.2 i j) p := by
      have hR := (D_smooth (n := 0) j (D_smooth (n := 1) i (profiles_smooth hv).1))
      have hI := (D_smooth (n := 0) j (D_smooth (n := 1) i (profiles_smooth hv).2))
      have hx (i : Fin 4) : ContDiffAt ℝ 0 (fun z : Phase => z.1 i) p :=
        (contDiff_apply ℝ ℝ i).contDiffAt.comp p contDiffAt_fst
      unfold fundamental
      exact contDiffAt_const.sub (contDiffAt_const.mul (((hx 2).mul
        (hR.comp p contDiffAt_snd)).add ((hx 3).mul
        (hI.comp p contDiffAt_snd))))
    unfold f
    simp only [Matrix.det_apply']
    have H := fun (σ : Equiv.Perm (Fin 4)) => (contDiffAt_const (c := (Equiv.Perm.sign σ : ℝ))).mul
      (contDiffAt_prod (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => h (σ i) i))
    exact (ContDiffAt.sum (fun σ (_ : σ ∈ Finset.univ) => H σ)).continuousAt
  let O : Set Phase := {z | z.2 ≠ 0 ∧ f z ≠ 0}
  have ho : IsOpen O := isOpen_iff_mem_nhds.mpr fun z ⟨hv,hdet⟩ =>
    (continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hv)).and
      ((hc z hv).eventually (isOpen_ne.mem_nhds hdet))
  have hs : ({0} : Set Point) ×ˢ sphere (0 : Point) 1 ⊆ O := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    change x=0 at hx
    subst x
    exact ⟨by change v ≠ 0; rintro rfl; simp at hv,by simp [f,fundamental_zero]⟩
  obtain ⟨U,V,hU,_,hU₀,hV,hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Point))) (isCompact_sphere (0 : Point) 1) ho hs
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hU₀ (mem_singleton 0)))
  refine ⟨d,hd,fun x v hx hv => ?_⟩
  let s := ‖v‖
  have hp : 0 < s := norm_pos_iff.mpr hv
  have H : (x,s⁻¹ • v) ∈ O := hUV ⟨hball (by simpa using hx),hV (by
    change dist (s⁻¹ • v) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])⟩
  exact (fundamental_velocity_smul a x hv (inv_ne_zero hp.ne') ▸ H.2)

private theorem euler_lagrange (a : ℝ) {X V : ℝ → Point} {t : ℝ}
    (hv : V t ≠ 0) (hdet : (fundamental a (X t) (V t)).det ≠ 0)
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (acceleration a (X t,V t)) t)
    (i : Fin 4) :
    HasDerivAt (fun s => D i (energy a (X s)) (V s))
      (D i (fun x => energy a x (V t)) (X t)) t := by
  let w := acceleration a (X t,V t)
  let R := D i reProfile
  let I := D i imProfile
  let ev (j : Fin 4) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hr := ((D_smooth (n := 1) i (profiles_smooth hv).1).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t hV
  have hi := ((D_smooth (n := 1) i (profiles_smooth hv).2).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t hV
  have hpos (j : Fin 4) := (ev j).hasFDerivAt.comp_hasDerivAt t hX
  have hVi := (ev i).hasFDerivAt.comp_hasDerivAt t hV
  have H := hVi.sub ((((hpos 2).const_mul (2*a)).mul hr).add
    (((hpos 3).const_mul (2*a)).mul hi))
  have he : (fun s => D i (energy a (X s)) (V s)) =ᶠ[𝓝 t]
      fun s => V s i-(2*a*X s 2*R (V s)+2*a*X s 3*I (V s)) := by
    filter_upwards [hV.continuousAt.eventually (isOpen_ne.mem_nhds hv)] with s hs
    exact energy_velocity_partial a (X s) (V s) hs i
  have hw : fundamental a (X t) (V t) *ᵥ w = (-2*a) • force (V t) := by
    unfold w acceleration
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hw' :
      w i-(2*a*X t 2*fderiv ℝ R (V t) w+2*a*X t 3*fderiv ℝ I (V t) w) =
        (-2*a)*force (V t) i := by
    have hh := congrFun hw i
    simp only [Matrix.mulVec,dotProduct,fundamental,sub_mul,Finset.sum_sub_distrib,Pi.smul_apply,
      smul_eq_mul] at hh
    have he₁ (j : Fin 4) : (if j=i then (1 : ℝ) else 0)*w j = if j=i then w j else 0 := by
      split <;> simp
    simp only [he₁,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    rw [D_apply_sum4,D_apply_sum4]
    simp only [R,I,Finset.mul_sum,add_mul,Finset.sum_add_distrib] at hh ⊢
    convert hh using 2
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert H using 1
  change D i (fun x => energy a x (V t)) (X t) =
    w i-(2*a*V t 2*R (V t)+2*a*X t 2*fderiv ℝ R (V t) w+
      (2*a*V t 3*I (V t)+2*a*X t 3*fderiv ℝ I (V t) w))
  rw [spatial_partial]
  simp only [force, R,I] at hw'
  dsimp only [R,I]
  split_ifs at hw' ⊢ <;> linarith only [hw']

private def work (a : ℝ) (x v dx dv : Point) : ℝ :=
  (∑ i, v i*dv i) - 2*a*(dx 2*reProfile v+dx 3*imProfile v+
    x 2*fderiv ℝ reProfile v dv+x 3*fderiv ℝ imProfile v dv)

private theorem work_eq_partials (a : ℝ) (x v dx dv : Point) (hv : v ≠ 0) :
    work a x v dx dv =
      (∑ i, D i (fun y => energy a y v) x * dx i) +
        (∑ i, D i (energy a x) v * dv i) := by
  simp only [work,spatial_partial,energy_velocity_partial a x v hv,D_apply_sum4,sub_mul,
    Finset.sum_sub_distrib,add_mul,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib,
    Fin.sum_univ_four, Matrix.cons_val_zero]
  simp only [show (0 : Fin 4) ≠ 2 by decide,show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide,show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide,show (3 : Fin 4) ≠ 2 by decide,if_false,if_true]
  ring

private theorem energy_derivative (a : ℝ) {X V : ℝ → Point} {t : ℝ} {dx dv : Point}
    (hX : HasDerivAt X dx t) (hV : HasDerivAt V dv t) :
    HasDerivAt (fun s => energy a (X s) (V s)) (work a (X t) (V t) dx dv) t := by
  let ev (j : Fin 4) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hpos (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivAt t hX
  have hvel (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivAt t hV
  have hR := (real_bounds.1 (V t)).hasFDerivAt.comp_hasDerivAt t hV
  have hI := (imag_bounds.1 (V t)).hasFDerivAt.comp_hasDerivAt t hV
  have H := ((HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    (hvel i).pow 2)).div_const 2).sub
    ((((hpos 2).mul hR).add ((hpos 3).mul hI)).const_mul (2*a))
  convert H using 1
  simp only [work,Fin.sum_univ_four,ContinuousLinearMap.proj_apply,ev,Function.comp_apply]
  ring

private theorem energy_double (a : ℝ) (x v : Point) (hv : v ≠ 0) :
    ∑ i, D i (energy a x) v * v i = 2*energy a x v := by
  have he (f : Point → ℝ) (hd : DifferentiableAt ℝ f v)
      (hh : ∀ (c : ℝ) (w : Point), f (c • w) = c^2*f w) : fderiv ℝ f v v=2*f v := by
    have H := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1
      ((hasDerivAt_id (1 : ℝ)).smul_const v) (by simp)
    have H' : HasDerivAt (fun s : ℝ => f (s • v)) (2*f v) 1 := by
      simp_rw [hh]
      simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (f v)
    simpa using H.unique H'
  have hR := he reProfile (real_bounds.1 v) (fun c v => (profile_smul c v).1)
  have hI := he imProfile (imag_bounds.1 v) (fun c v => (profile_smul c v).2)
  simp only [energy_velocity_partial a x v hv,sub_mul,Finset.sum_sub_distrib,add_mul,
    Finset.sum_add_distrib]
  have hsum (f : Point → ℝ) (b : ℝ) :
      ∑ i, b * D i f v * v i = b * fderiv ℝ f v v := by
    rw [D_apply_sum4,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum,hsum,hR,hI]
  simp only [energy,speedSq,Fin.sum_univ_four]
  ring

private theorem sq_norm_le_speed (v : Point) : ‖v‖^2 ≤ speedSq v := by
  have hn : 0 ≤ speedSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖v‖ ≤ Real.sqrt (speedSq v) := by
    refine (pi_norm_le_iff_of_nonneg (x := v) (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : (v i)^2 ≤ speedSq v := Finset.single_le_sum (f := fun j => v j^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    change |v i| ≤ Real.sqrt (speedSq v)
    by_contra! h
    have H := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs,Real.sq_sqrt hn] at H
    exact (not_lt_of_ge hi) H
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hn)

private theorem energy_estimates (a : ℝ) :
    ∃ d > (0 : ℝ), ∃ η > (0 : ℝ),
      (∀ x v : Point, ‖x‖ < d → speedSq v / 4 ≤ energy a x v) ∧
      ∀ x v y w : Point, ‖y‖ < d → ‖v‖ < η →
        ‖w-v‖^2/4-‖y-x‖*‖w-v‖/8 ≤
          energy a y w-energy a x v-work a x v (y-x) (w-v) := by
  obtain ⟨C₁,h₁,H₁⟩ := real_bounds.2
  obtain ⟨C₂,h₂,H₂⟩ := imag_bounds.2
  let C := max C₁ C₂
  have hC : 0 < C := h₁.trans_le (le_max_left _ _)
  let K := 1+2 * |2*a| * C
  have hK : 0 < K := by dsimp [K]; positivity
  let d := 1/(4*K)
  let η := 1/(8*K)
  have hd : 0 < d := by dsimp [d]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall (x : Point) (hx : ‖x‖ < d) :
      |2*a| *(|x 2|+|x 3|)*C ≤ 1/4 := by
    calc
      _ ≤ |2*a| *(‖x‖+‖x‖)*C := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (norm_le_pi_norm x 2) (norm_le_pi_norm x 3))
          (abs_nonneg _)) hC.le
      _ ≤ K*d := by
        have H := mul_le_mul_of_nonneg_left hx.le (show 0 ≤ 2 * |2*a| * C by positivity)
        dsimp [K]
        nlinarith [H,hd.le]
      _ = _ := by dsimp [d]; field_simp; ring
  have hterm (x : Point) (ξ ζ b : ℝ) (hξ : |ξ| ≤ C*b) (hζ : |ζ| ≤ C*b) :
      2*a*(x 2*ξ+x 3*ζ) ≤ |2*a| *(|x 2|+|x 3|)*C*b := by
    calc
      _ ≤ |(2*a)*(x 2*ξ+x 3*ζ)| := le_abs_self _
      _ = |2*a| * |x 2*ξ+x 3*ζ| := abs_mul _ _
      _ ≤ |2*a| * (|x 2*ξ|+|x 3*ζ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ |2*a| * (|x 2| *(C*b)+|x 3| *(C*b)) := by
        rw [abs_mul (x 2) ξ,abs_mul (x 3) ζ]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hξ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hζ (abs_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  have hzero₁ : reProfile 0 = 0 := by simp [reProfile]
  have hzero₂ : imProfile 0 = 0 := by simp [imProfile]
  have hval₁ (v : Point) : |reProfile v| ≤ C*‖v‖^2 := by
    have hD : fderiv ℝ reProfile 0 = 0 := by
      have H := (H₁ 0 0).1
      rw [norm_zero,mul_zero,norm_le_zero_iff] at H
      exact H
    have H := (H₁ 0 v).2
    simp only [hzero₁,hD,zero_apply,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hval₂ (v : Point) : |imProfile v| ≤ C*‖v‖^2 := by
    have hD : fderiv ℝ imProfile 0 = 0 := by
      have H := (H₂ 0 0).1
      rw [norm_zero,mul_zero,norm_le_zero_iff] at H
      exact H
    have H := (H₂ 0 v).2
    simp only [hzero₂,hD,zero_apply,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨d,hd,η,hη,fun x v hx => ?_,fun x v y w hy hv => ?_⟩
  · have H := (hterm x _ _ _ (hval₁ v) (hval₂ v)).trans
      (mul_le_mul_of_nonneg_right (hsmall x hx) (sq_nonneg _))
    unfold energy
    linarith [sq_norm_le_speed v]
  · let h := w-v
    let j := y-x
    let P := fderiv ℝ reProfile v h
    let Q := fderiv ℝ imProfile v h
    have he : energy a y w-energy a x v-work a x v j h =
        speedSq h/2 - 2*a*(y 2*(reProfile w-reProfile v-P)+y 3*(imProfile w-imProfile v-Q)) -
          2*a*(j 2*P+j 3*Q) := by
      simp only [energy,work,Fin.sum_univ_four,speedSq,j,h,P,Q,Pi.sub_apply]
      ring
    have hrem₁ : |reProfile w-reProfile v-P| ≤ C*‖h‖^2 :=
      (H₁ v w).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hrem₂ : |imProfile w-imProfile v-Q| ≤ C*‖h‖^2 :=
      (H₂ v w).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hr := (hterm y _ _ _ hrem₁ hrem₂).trans
      (mul_le_mul_of_nonneg_right (hsmall y hy) (sq_nonneg _))
    have hP : |P| ≤ C*(‖v‖*‖h‖) := by
      exact ((fderiv ℝ reProfile v).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_right ((H₁ v w).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _)).trans_eq
          (by ring))
    have hQ : |Q| ≤ C*(‖v‖*‖h‖) := by
      exact ((fderiv ℝ imProfile v).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_right ((H₂ v w).1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (norm_nonneg _)).trans_eq
          (by ring))
    have hk : K*‖v‖ ≤ 1/8 := (mul_le_mul_of_nonneg_left hv.le hK.le).trans_eq
      (by dsimp [η]; field_simp; ring)
    have hm : 2*a*(j 2*P+j 3*Q) ≤ ‖j‖*‖h‖/8 := by
      apply (hterm j P Q _ hP hQ).trans
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (norm_le_pi_norm j 2) (norm_le_pi_norm j 3))
          (abs_nonneg (2*a))) hC.le) (by positivity : 0 ≤ ‖v‖*‖h‖)
      apply H.trans
      have H₂ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (show 2 * |2*a| * C ≤ K by dsimp [K]; linarith)
          (norm_nonneg v)).trans hk) (by positivity : 0 ≤ ‖j‖*‖h‖)
      convert H₂ using 1 <;> ring
    change ‖h‖^2/4-‖j‖*‖h‖/8 ≤ _
    rw [he]
    linarith only [hr,hm,sq_norm_le_speed h]

private theorem path_energy_cont (a : ℝ) {u v : Point} (c : Curve u v) :
    Continuous (fun t => energy a (c.position (time t)) (c.velocity (time t))) :=
  (energy_cont a).comp ((continuous_extend c.position).prodMk (continuous_extend c.velocity))

private def EulerLagrange (a : ℝ) {u v : Point} (c : Curve u v) : Prop :=
  ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
    HasDerivAt (fun s => D i (energy a (c.position (time s))) (c.velocity (time s)))
      (D i (fun x => energy a x (c.velocity (time t))) (c.position (time t))) t

private theorem work_integral_zero {u v : Point} (a : ℝ) (c d : Curve u v)
    (hv : ∀ t, c.velocity t ≠ 0) (hEL : EulerLagrange a c) :
    let X := c.position ∘ time
    let V := c.velocity ∘ time
    let Δ := (d.position-c.position) ∘ time
    let Δ' := (d.velocity-c.velocity) ∘ time
    let W := fun t => work a (X t) (V t) (Δ t) (Δ' t)
    Continuous W ∧ (∫ t in (0 : ℝ)..1, W t)=0 := by
  dsimp only
  let X := c.position ∘ time
  let V := c.velocity ∘ time
  let Δ := (d.position-c.position) ∘ time
  let Δ' := (d.velocity-c.velocity) ∘ time
  let m (i : Fin 4) (t : ℝ) := D i (energy a (X t)) (V t)
  let b (t : ℝ) := ∑ i, m i t*Δ t i
  let W := fun t => work a (X t) (V t) (Δ t) (Δ' t)
  have hV : Continuous V := continuous_extend c.velocity
  have hX : Continuous X := continuous_extend c.position
  have hD : Continuous Δ := continuous_extend _
  have hm (i : Fin 4) : Continuous (m i) := by
    have hmi (t : ℝ) : m i t = V t i - (2*a*X t 2*D i reProfile (V t) +
        2*a*X t 3*D i imProfile (V t)) := energy_velocity_partial a _ _ (hv (time t)) i
    rw [funext hmi]
    have hr : Continuous (fun t => D i reProfile (V t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (D_smooth (n := 0) i (profiles_smooth (hv (time t))).1).continuousAt.comp (f := V) hV.continuousAt
    have hi : Continuous (fun t => D i imProfile (V t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (D_smooth (n := 0) i (profiles_smooth (hv (time t))).2).continuousAt.comp (f := V) hV.continuousAt
    have hpos (j : Fin 4) : Continuous (fun t => X t j) := (continuous_apply j).comp hX
    exact ((continuous_apply i).comp hV).sub
      (((continuous_const.mul (hpos 2)).mul hr).add ((continuous_const.mul (hpos 3)).mul hi))
  have hW : Continuous W := by
    change Continuous (fun t => work a (X t) (V t) (Δ t) (Δ' t))
    have he (t : ℝ) := work_eq_partials a (X t) (V t) (Δ t) (Δ' t) (hv (time t))
    rw [funext he]
    simp only [spatial_partial]
    have hr := (show Differentiable ℝ reProfile from real_bounds.1).continuous.comp hV
    have hi := (show Differentiable ℝ imProfile from imag_bounds.1).continuous.comp hV
    have hh : Continuous Δ' := continuous_extend _
    refine (continuous_finset_sum _ (fun i _ => ?_)).add
      (continuous_finset_sum _ fun i _ => (hm i).mul ((continuous_apply i).comp hh))
    exact (((continuous_const.mul hr).mul continuous_const).add ((continuous_const.mul hi).mul
      continuous_const)).neg.mul ((continuous_apply i).comp hD)
  have hb : Continuous b := continuous_finset_sum _ fun i _ =>
    (hm i).mul ((continuous_apply i).comp hD)
  have hb' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt b (W t) t := by
    have hd := ((d.deriv t (Ioo_subset_Icc_self ht)).sub (c.deriv t (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hdi (i : Fin 4) : HasDerivAt (fun s => Δ s i) (Δ' t i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    have H := HasDerivAt.sum (u := Finset.univ) (fun i _ => (hEL i t ht).mul (hdi i))
    convert H using 1
    rw [show W t = _ from work_eq_partials a (X t) (V t) (Δ t) (Δ' t) (hv (time t)),
      Finset.sum_add_distrib]
    rfl
  have h0 : Δ 0 = 0 := by
    change d.position (time 0)-c.position (time 0) = _
    rw [show time 0 = t₀ from time_eq t₀.2,d.start,c.start,sub_self]
  have h1 : Δ 1 = 0 := by
    change d.position (time 1)-c.position (time 1) = _
    rw [show time 1 = t₁ from time_eq t₁.2,d.finish,c.finish,sub_self]
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := 1)
    hb.continuousOn (fun t ht => (hb' t (by simpa using ht)).hasDerivWithinAt)
    (hW.intervalIntegrable _ _)
  exact ⟨hW,by simpa [b,h0,h1] using H⟩

private theorem constant_energy (a : ℝ) {u v : Point} (c : Curve u v)
    (hv : ∀ t, c.velocity t ≠ 0)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (c.velocity ∘ time) t)
    (hEL : EulerLagrange a c) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      energy a (c.position (time t)) (c.velocity (time t)) = energy a u (c.velocity t₀) := by
  let e (t : ℝ) := energy a (c.position (time t)) (c.velocity (time t))
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt e 0 t := by
    let x := c.position ∘ time
    let v := c.velocity ∘ time
    let w := deriv v t
    have Hx := (c.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have Hv := (hV t ht).hasDerivAt
    have H : HasDerivAt e (work a (x t) (v t) (v t) w) t := energy_derivative a Hx Hv
    have hm (i : Fin 4) := (hEL i t ht).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t Hv)
    have Hm : HasDerivAt (fun s => 2*e s) (work a (x t) (v t) (v t) w) t := by
      convert HasDerivAt.sum (u := Finset.univ) (fun i _ => hm i) using 1
      · funext s
        exact (energy_double a _ _ (hv (time s))).symm
      · rw [work_eq_partials a (x t) (v t) (v t) w (hv (time t)),Finset.sum_add_distrib]
        rfl
    have hEq := (H.const_mul 2).unique Hm
    have hzero : work a (x t) (v t) (v t) w = 0 := by
      change 2*work a (x t) (v t) (v t) w = _ at hEq
      linarith
    rwa [hzero] at H
  intro t ht
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := t)
    (path_energy_cont a c).continuousOn (fun s hs => by
      rw [min_eq_left ht.1,max_eq_right ht.1] at hs
      exact (he s ⟨hs.1,hs.2.trans_le ht.2⟩).hasDerivWithinAt)
    (continuous_const.intervalIntegrable (0 : ℝ) t)
  simp only [intervalIntegral.integral_zero] at H
  rw [sub_eq_zero.mp H.symm]
  rw [show time 0 = t₀ from time_eq t₀.2,c.start]

private theorem action_gap (a : ℝ) {u v : Point} (c d : Curve u v)
    (hv : ∀ t, c.velocity t ≠ 0) (hEL : EulerLagrange a c)
    (hpoint : ∀ t : Time, ‖d.velocity t-c.velocity t‖^2/4 -
        ‖d.position t-c.position t‖*‖d.velocity t-c.velocity t‖/8 ≤
      energy a (d.position t) (d.velocity t)-energy a (c.position t) (c.velocity t)-
        work a (c.position t) (c.velocity t) (d.position t-c.position t) (d.velocity t-c.velocity t)) :
    (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2)/8 ≤
      d.action (energy a)-c.action (energy a) := by
  let Δ := d.velocity-c.velocity
  let f (t : ℝ) := ‖Δ (time t)‖
  let M := ∫ t in (0 : ℝ)..1, f t
  let W (t : ℝ) := work a (c.position (time t)) (c.velocity (time t))
    ((d.position-c.position) (time t)) (Δ (time t))
  have hf : Continuous f := (continuous_extend Δ).norm
  have hd (t : Time) : ‖(d.position-c.position) t‖ ≤ M := by
    have H := primitive_eq_sub (X := d.position-c.position) (V := Δ) (fun s hs =>
      (d.deriv s hs).sub (c.deriv s hs)) t
    have he : (d.position-c.position) t₀ = 0 := by simp [d.start,c.start]
    rw [he,sub_zero] at H
    rw [← H]
    exact (intervalIntegral.norm_integral_le_integral_norm (μ := volume) t.2.1).trans
      (integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun s => norm_nonneg (Δ (time s))) (hf.intervalIntegrable _ _))
  have hL (t : ℝ) : (f t)^2/4 - M*f t/8 ≤
      energy a (d.position (time t)) (d.velocity (time t))-
        energy a (c.position (time t)) (c.velocity (time t))-W t := by
    have H := hpoint (time t)
    have HH := mul_le_mul_of_nonneg_right (hd (time t)) (norm_nonneg (Δ (time t)))
    simp only [ContinuousMap.sub_apply,Δ] at HH
    dsimp [f,Δ,W]
    linarith
  obtain ⟨hW,hW₀⟩ := work_integral_zero a c d hv hEL
  change Continuous W at hW
  change (∫ t in (0 : ℝ)..1, W t) = (0 : ℝ) at hW₀
  have H := intervalIntegral.integral_mono (μ := volume) zero_le_one
    (((hf.pow 2).div_const 4).sub ((continuous_const.mul hf).div_const 8) |>.intervalIntegrable _ _)
    (((path_energy_cont a d).sub (path_energy_cont a c)).sub hW |>.intervalIntegrable _ _) hL
  rw [integral_sub ((hf.pow 2).div_const 4 |>.intervalIntegrable _ _)
      ((continuous_const.mul hf).div_const 8 |>.intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    integral_sub (((path_energy_cont a d).sub (path_energy_cont a c)).intervalIntegrable _ _)
      (hW.intervalIntegrable _ _),
    integral_sub ((path_energy_cont a d).intervalIntegrable _ _) ((path_energy_cont a c).intervalIntegrable _ _),
    hW₀,sub_zero] at H
  have hM := square_mean_le f hf
  change (∫ t in (0 : ℝ)..1, (f t)^2)/8 ≤ d.action (energy a)-c.action (energy a)
  change (∫ t in (0 : ℝ)..1, (f t)^2)/4-M*M/8 ≤
    d.action (energy a)-c.action (energy a) at H
  linarith only [H,hM]

open KKM.ShortGeodesicChart
open private PairAffine nonzero_velocity from EinsteinRankOneDescent
open private quartic_pair_affine from CoupledQuarticSupportDescent

/-- Length of a continuously differentiable curve for the actual coupled
quartic metric in the chosen coordinate domain. -/
def coupledLength {p q : Point} (a : ℝ) (c : Curve p q) : ℝ :=
  c.length (energy a)

def CoupledMinimizingIn {p q : Point} (a : ℝ) (U : Set Point) (c : Curve p q) : Prop :=
  range c.position ⊆ U ∧ ∀ d : Curve p q, range d.position ⊆ U →
    coupledLength a c ≤ coupledLength a d

private def segmentCurve {a : ℝ} (g : ShortExponential (acceleration a) 0)
    {ab : Phase} (h : ab ∈ g.segmentDomain) : Curve ab.1 ab.2 := by
  let z := g.endpointChart.symm ab
  have HP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 (Icc 0 1) t :=
    (g.follows z h.1.2 t ht).fst
  have HV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (g.path z s).2) (acceleration a (g.path z t)) (Icc 0 1) t :=
    (g.follows z h.1.2 t ht).snd
  let P : C(Time,Point) := ⟨fun t => (g.path z t).1,continuousOn_iff_continuous_restrict.mp
    (fun t ht => (HP t ht).continuousWithinAt)⟩
  let V : C(Time,Point) := ⟨fun t => (g.path z t).2,continuousOn_iff_continuous_restrict.mp
    (fun t ht => (HV t ht).continuousWithinAt)⟩
  refine ⟨P,V,g.segment_zero h,g.segment_one h,fun t ht => ?_⟩
  have htime : (time t : ℝ) = t := congrArg Subtype.val (time_eq ht)
  change HasDerivWithinAt (fun s => (g.path z (time s)).1) (g.path z (time t)).2 (Icc 0 1) t
  rw [htime]
  apply (HP t ht).congr
  · intro s hs
    rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
  · rw [htime]

private theorem segmentCurve_range {a : ℝ} (g : ShortExponential (acceleration a) 0)
    {ab : Phase} (h : ab ∈ g.segmentDomain) :
    range (segmentCurve g h).position = (g.segment ab) '' Icc (0 : ℝ) 1 := by
  ext x
  exact ⟨fun ⟨t,ht⟩ => ⟨t,t.2,ht⟩,fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

private theorem constant_curve_minimizes {a : ℝ} {U : Set Point}
    (hE : ∀ x ∈ U, ∀ v, speedSq v/4 ≤ energy a x v) {p : Point} (hp : p ∈ U) :
    ∃ c : Curve p p, range c.position = {p} ∧ CoupledMinimizingIn a U c ∧
      (∀ d : Curve p p, CoupledMinimizingIn a U d → range d.position = range c.position) ∧
      ∀ d : Curve p p, range d.position ⊆ U → KKM.FinslerAction.ImageEstimate (energy a) c d := by
  let c : Curve p p :=
    ⟨ContinuousMap.const _ p,0,rfl,rfl,fun t ht =>
      (hasDerivAt_const t p).hasDerivWithinAt⟩
  have hr : range c.position = {p} := by
    ext x
    exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨t₀,(mem_singleton_iff.mp h).symm⟩⟩
  have hcU : range c.position ⊆ U := by rw [hr]; exact singleton_subset_iff.mpr hp
  have hconst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      energy a (c.position (time t)) (c.velocity (time t)) = energy a p (c.velocity t₀) := rfl
  have hgap (d : Curve p p) (hd : range d.position ⊆ U) :
      (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2)/8 ≤
        d.action (energy a)-c.action (energy a) := by
    have h0 : energy a p 0 = 0 := by simp [energy,reProfile,imProfile,speedSq]
    have ha : c.action (energy a) = 0 := by simp [KKM.FinslerAction.Curve.action,c,h0]
    have hv : Continuous (fun t => ‖d.velocity (time t)‖^2/8) :=
      ((continuous_extend d.velocity).norm.pow 2).div_const 8
    have H := intervalIntegral.integral_mono (μ := volume) zero_le_one (hv.intervalIntegrable _ _)
      ((path_energy_cont a d).intervalIntegrable _ _) (fun t => by
        have H := hE _ (hd (mem_range_self (time t))) (d.velocity (time t))
        linarith [sq_norm_le_speed (d.velocity (time t)), sq_nonneg (‖d.velocity (time t)‖)])
    rw [intervalIntegral.integral_div] at H
    simpa [c,ha,KKM.FinslerAction.Curve.action,h0] using H
  have hlen (d : Curve p p) (hd : range d.position ⊆ U) :=
    KKM.FinslerAction.length_minimizer_with_image_estimate c (energy_cont a) (energy_smul a)
      (fun x hx v => (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num) :
        0 ≤ speedSq v/4).trans (hE x hx v)) hcU hconst hgap d hd
  refine ⟨c,hr,⟨hcU,fun d hd => (hlen d hd).1⟩,(fun d hd => ?_),fun d hd => (hlen d hd).2.2⟩
  exact ((hlen d hd.1).2.1 (le_antisymm (hlen d hd.1).1 (hd.2 c hcU))).symm

/-- On a fixed metric ball the selected short chords realize the length
infimum over all continuously differentiable paths and have unique images. -/
theorem actual_quartic_short_chords_with_image_estimate_and_coercivity (a : ℝ)
    (g : ShortExponential (acceleration a) 0) {D : ℝ} (hD : 0 < D) :
    ∃ d > (0 : ℝ), d ≤ D ∧ (∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v) ∧
      ∀ᶠ ab : Phase in 𝓝 ((0 : Point),(0 : Point)),
      ab ∈ g.segmentDomain ∧
      ∃ c : Curve ab.1 ab.2, CoupledMinimizingIn a (ball 0 d) c ∧
        range c.position = (g.segment ab) '' Icc (0 : ℝ) 1 ∧
        (∀ c' : Curve ab.1 ab.2, CoupledMinimizingIn a (ball 0 d) c' →
          range c'.position = range c.position) ∧
        ∀ c' : Curve ab.1 ab.2, range c'.position ⊆ ball 0 d →
          KKM.FinslerAction.ImageEstimate (energy a) c c' := by
  obtain ⟨d₁,hd₁,η,hη,hE,hgap⟩ := energy_estimates a
  obtain ⟨d₂,hd₂,hdet⟩ := fundamental_nonsingular a
  let d := min d₁ (min d₂ D)
  have hd : 0 < d := lt_min hd₁ (lt_min hd₂ hD)
  obtain ⟨C,hC,hvel⟩ := quartic_chord_uniform_velocity a g
  have hnear : ∀ᶠ ab : Phase in 𝓝 (0,0),
      ‖ab.1‖+2*‖ab.2-ab.1‖ < d ∧ 2*‖ab.2-ab.1‖ < η := by
    have h₁ : Continuous (fun ab : Phase => ‖ab.1‖+2*‖ab.2-ab.1‖) := by fun_prop
    have h₂ : Continuous (fun ab : Phase => 2*‖ab.2-ab.1‖) := by fun_prop
    exact (h₁.continuousAt.eventually_lt continuousAt_const (by simpa using hd)).and
      (h₂.continuousAt.eventually_lt continuousAt_const (by simpa using hη))
  have hE' (x : Point) (hx : x ∈ ball (0 : Point) d) (v : Point) :
      speedSq v/4 ≤ energy a x v := hE x v ((mem_ball_zero_iff.mp hx).trans_le (min_le_left _ _))
  refine ⟨d,hd,(min_le_right _ _).trans (min_le_right _ _),hE',?_⟩
  filter_upwards [hvel,hnear,quartic_pair_affine a g] with ab hab hz haff
  refine ⟨hab.1,?_⟩
  by_cases he : ab.1=ab.2
  · rcases ab with ⟨p,q⟩
    change p=q at he
    subst q
    have hp : p ∈ ball (0 : Point) d :=
      mem_ball_zero_iff.mpr (by simpa using hz.1)
    obtain ⟨c,hr,hmin,hu,hest⟩ := constant_curve_minimizes hE' hp
    refine ⟨c,hmin,hr.trans ?_,hu,hest⟩
    ext x
    constructor
    · rintro rfl
      exact ⟨0,by norm_num,g.segment_zero hab.1⟩
    · rintro ⟨t,ht,rfl⟩
      exact g.segment_constant hab.1 ht
  · let c := segmentCurve g hab.1
    let z := g.endpointChart.symm ab
    have hne : (g.path z 0).1 ≠ (g.path z 1).1 := by
      change g.segment ab 0 ≠ g.segment ab 1
      rwa [g.segment_zero hab.1,g.segment_one hab.1]
    have hv (t : Time) : c.velocity t ≠ 0 :=
      nonzero_velocity g haff.2.1 hne t.2
    have hcU : range c.position ⊆ ball 0 d := by
      rintro x ⟨t,rfl⟩
      exact mem_ball_zero_iff.mpr ((hab.2 t t.2).2.2.trans_lt hz.1)
    have hV (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (c.velocity ∘ time) (acceleration a (c.position (time t),c.velocity (time t))) t := by
      have Hw : HasDerivWithinAt (fun s => (g.path z s).2) (acceleration a (g.path z t))
          (Icc 0 1) t := (g.follows z hab.1.1.2 t (Ioo_subset_Icc_self ht)).snd
      have H := Hw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have heq : (c.velocity ∘ time) =ᶠ[𝓝 t] fun s => (g.path z s).2 := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        change (g.path z (time s)).2 = _
        rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
      have ht' : (time t : ℝ) = t := congrArg Subtype.val (time_eq (Ioo_subset_Icc_self ht))
      change HasDerivAt _ (acceleration a ((g.path z (time t)).1,(g.path z (time t)).2)) t
      rw [ht',Prod.mk.eta]
      exact H.congr_of_eventuallyEq heq
    have hEL : EulerLagrange a c := by
      intro i t ht
      have hcpos : ‖c.position (time t)‖ < d₂ :=
        (mem_ball_zero_iff.mp (hcU (mem_range_self (time t)))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hx : HasDerivAt (fun s => c.position (time s)) (c.velocity (time t)) t :=
        (c.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact euler_lagrange a (X := fun s => c.position (time s)) (V := fun s => c.velocity (time s))
        (hv (time t)) (hdet _ _ hcpos (hv (time t))) hx (hV t ht) i
    have hconst := constant_energy a c hv (fun t ht => (hV t ht).differentiableAt) hEL
    have hspeed (t : Time) : ‖c.velocity t‖ < η :=
      ((hab.2 t t.2).1).trans_lt hz.2
    have haction (e : Curve ab.1 ab.2) (heU : range e.position ⊆ ball 0 d) :=
      action_gap a c e hv hEL fun t => hgap (c.position t) (c.velocity t) (e.position t) (e.velocity t)
        ((mem_ball_zero_iff.mp (heU (mem_range_self t))).trans_le (min_le_left _ _)) (hspeed t)
    have hlen (e : Curve ab.1 ab.2) (heU : range e.position ⊆ ball 0 d) :=
      KKM.FinslerAction.length_minimizer_with_image_estimate c (energy_cont a) (energy_smul a)
        (fun x hx v => (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num) :
          0 ≤ speedSq v/4).trans (hE' x hx v)) hcU hconst haction e heU
    refine ⟨c,⟨hcU,fun e heU => (hlen e heU).1⟩,segmentCurve_range g hab.1,
      (fun e heU => ?_),fun e heU => (hlen e heU).2.2⟩
    exact ((hlen e heU.1).2.1 (le_antisymm (hlen e heU.1).1 (heU.2 c hcU))).symm

theorem actual_quartic_short_chords_with_image_estimate (a : ℝ)
    (g : ShortExponential (acceleration a) 0) :
    ∃ d > (0 : ℝ), ∀ᶠ ab : Phase in 𝓝 ((0 : Point),(0 : Point)),
      ab ∈ g.segmentDomain ∧
      ∃ c : Curve ab.1 ab.2, CoupledMinimizingIn a (ball 0 d) c ∧
        range c.position = (g.segment ab) '' Icc (0 : ℝ) 1 ∧
        (∀ c' : Curve ab.1 ab.2, CoupledMinimizingIn a (ball 0 d) c' →
          range c'.position = range c.position) ∧
        ∀ c' : Curve ab.1 ab.2, range c'.position ⊆ ball 0 d →
          KKM.FinslerAction.ImageEstimate (energy a) c c' := by
  obtain ⟨d,hd,_,_,h⟩ := actual_quartic_short_chords_with_image_estimate_and_coercivity a g zero_lt_one
  exact ⟨d,hd,h⟩

/-- The selected short chords minimize length among continuously differentiable
paths in a fixed ball, with a unique minimizing image. -/
theorem actual_quartic_short_chords_minimize (a : ℝ)
    (g : ShortExponential (acceleration a) 0) :
    ∃ d > (0 : ℝ), ∀ᶠ ab : Phase in 𝓝 ((0 : Point),(0 : Point)),
      ab ∈ g.segmentDomain ∧
      ∃ c : Curve ab.1 ab.2, CoupledMinimizingIn a (ball 0 d) c ∧
        range c.position = (g.segment ab) '' Icc (0 : ℝ) 1 ∧
        ∀ c' : Curve ab.1 ab.2, CoupledMinimizingIn a (ball 0 d) c' →
          range c'.position = range c.position := by
  obtain ⟨d,hd,h⟩ := actual_quartic_short_chords_with_image_estimate a g
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with ab hab
  obtain ⟨hdom,c,hmin,hr,hu,_⟩ := hab
  exact ⟨hdom,c,hmin,hr,hu⟩

end
end KKM.CoupledQuarticSpray
