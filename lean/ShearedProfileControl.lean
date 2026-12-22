import HomogeneousCircleProfiles
import SprayContentShearBounds

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.SignedWindowApplication
open KKM.AngularNearApplication KKM.HomogeneousCircleProfiles
open KKM.SprayContentSlopeBounds KKM.SprayContentShearBounds

namespace KKM.ShearedProfileControl
noncomputable section

theorem jet_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    jet (fun x => f x-g x) t = jet f t - jet g t := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hg₁ := (contDiff_infty_iff_deriv.mp hg).2
  have he : deriv (fun x => f x-g x) = fun x => deriv f x-deriv g x :=
    funext fun x => deriv_sub ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)
  have he' : deriv (fun x => deriv f x-deriv g x) =
      fun x => deriv (deriv f) x-deriv (deriv g) x :=
    funext fun x => deriv_sub ((hf₁.differentiable (by simp)) x) ((hg₁.differentiable (by simp)) x)
  simp only [jet,he,he']
  rfl

theorem local_jet {f g g₁ g₂ : ℝ → ℝ} {t : ℝ} (he : f =ᶠ[𝓝 t] g)
    (hd : ∀ᶠ x in 𝓝 t, HasDerivAt g (g₁ x) x) (hd₂ : HasDerivAt g₁ (g₂ t) t) :
    jet f t = (g t,g₁ t,g₂ t) := by
  have he' : deriv f =ᶠ[𝓝 t] g₁ := he.deriv.trans (hd.mono fun x hx => hx.deriv)
  simp only [jet,he.eq_of_nhds,he'.eq_of_nhds,he'.deriv_eq,hd₂.deriv]

/-- A fixed shear sends two-chart jet closeness to two-chart jet
closeness. The larger raw slope window is fixed before the error size. -/
theorem shear_near {P : ℝ × ℝ → ℝ} (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    {a M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hp : ContDiff ℝ ∞ (fun s => P (1,s)))
    (hq : ContDiff ℝ ∞ (fun s => P (s,1)))
    (hQ : ContDiff ℝ ∞ (fun s => P (s,1+a*s))) :
    ∃ L η : ℝ, 0 ≤ L ∧ 0 < η ∧ ∀ {P' : ℝ × ℝ → ℝ},
      (∀ w (r : ℝ), P' (r • w) = r^2*P' w) →
      ContDiff ℝ ∞ (fun s => P' (1,s)) → ContDiff ℝ ∞ (fun s => P' (s,1)) →
      ContDiff ℝ ∞ (fun s => P' (s,1+a*s)) →
      Near L η (fun s => P (1,s)) (fun s => P (s,1))
        (fun s => P' (1,s)) (fun s => P' (s,1)) →
      Near M δ (fun s => P (1,s+a)) (fun s => P (s,1+a*s))
        (fun s => P' (1,s+a)) (fun s => P' (s,1+a*s)) := by
  obtain ⟨c,D,hc,hD,HB⟩ := shear_jet_bounds a M hM
  have hD0 : 0 ≤ D := by linarith
  have hL : 0 ≤ 2*D^2 := by positivity
  let η := δ/(24*D^2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : 12*D^2*η < δ := by
    have he : 12*D^2*η = δ/2 := by dsimp [η]; field_simp; ring
    rw [he]
    linarith
  refine ⟨2*D^2,η,hL,hη,?_⟩
  intro P' hP' hp' hq' hQ' hnear t ht
  let p := fun s => P (1,s)
  let q := fun s => P (s,1)
  let p' := fun s => P' (1,s)
  let q' := fun s => P' (s,1)
  let dp := fun x => p' x-p x
  let dq := fun x => q' x-q x
  have hdp : ContDiff ℝ ∞ dp := hp'.sub hp
  have hdq : ContDiff ℝ ∞ dq := hq'.sub hq
  have hraw : ∀ z, |z| ≤ 2*D^2 →
      |dp z| ≤ η ∧ |deriv dp z| ≤ η ∧ |deriv (deriv dp) z| ≤ η ∧
      |dq z| ≤ η ∧ |deriv dq z| ≤ η ∧ |deriv (deriv dq) z| ≤ η := by
    intro z hz
    have H := hnear z (abs_le.mp hz)
    have H₁ : jet dp z = jet p' z - jet p z := jet_sub hp' hp z
    have H₂ : jet dq z = jet q' z - jet q z := jet_sub hq' hq z
    have H' : dist (jet p' z) (jet p z) ≤ η ∧ dist (jet q' z) (jet q z) ≤ η :=
      ⟨H.1.le,H.2.le⟩
    simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at H'
    change _ ∧ _ at H'
    have A : |dp z| ≤ η ∧ |deriv dp z| ≤ η ∧ |deriv (deriv dp) z| ≤ η := by
      have H'' := H₁
      have h0 := congrArg Prod.fst H''
      have h1 := congrArg (fun v : Jet => v.2.1) H''
      have h2 := congrArg (fun v : Jet => v.2.2) H''
      change dp z = _ at h0
      change deriv dp z = _ at h1
      change deriv (deriv dp) z = _ at h2
      rw [h0,h1,h2]
      exact ⟨H'.1.1,H'.1.2.1,H'.1.2.2⟩
    have B : |dq z| ≤ η ∧ |deriv dq z| ≤ η ∧ |deriv (deriv dq) z| ≤ η := by
      have h0 := congrArg Prod.fst H₂
      have h1 := congrArg (fun v : Jet => v.2.1) H₂
      have h2 := congrArg (fun v : Jet => v.2.2) H₂
      change dq z = _ at h0
      change deriv dq z = _ at h1
      change deriv (deriv dq) z = _ at h2
      rw [h0,h1,h2]
      exact ⟨H'.2.1,H'.2.2.1,H'.2.2.2⟩
    exact ⟨A.1,A.2.1,A.2.2,B.1,B.2.1,B.2.2⟩
  have H := HB dp (deriv dp) (deriv (deriv dp)) dq (deriv dq) (deriv (deriv dq))
    η hraw t (abs_le.mpr ht)
  have hshift : ContDiff ℝ ∞ (fun x => P (1,x+a)) := hp.comp (contDiff_id.add contDiff_const)
  have hshift' : ContDiff ℝ ∞ (fun x => P' (1,x+a)) := hp'.comp (contDiff_id.add contDiff_const)
  have hsj : jet (fun x => dp (x+a)) t =
      jet (fun x => P' (1,x+a)) t - jet (fun x => P (1,x+a)) t :=
    jet_sub hshift' hshift t
  have hsj' : jet (fun x => dp (x+a)) t = jet dp (t+a) := by
    have he : deriv (fun x => dp (x+a)) = fun x => deriv dp (x+a) :=
      funext fun x => deriv_comp_add_const dp a x
    simp only [jet,he,deriv_comp_add_const]
  have hqj : jet (fun x => P' (x,1+a*x)-P (x,1+a*x)) t =
      jet (fun x => P' (x,1+a*x)) t - jet (fun x => P (x,1+a*x)) t :=
    jet_sub hQ' hQ t
  constructor
  · rw [dist_eq_norm, ← hsj, hsj']
    simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
    exact ⟨H.1.trans_lt hη',H.2.1.trans_lt hη',H.2.2.1.trans_lt hη'⟩
  · let f := fun x => P' (x,1+a*x)-P (x,1+a*x)
    have hfj : jet f t = jet (fun x => P' (x,1+a*x)) t - jet (fun x => P (x,1+a*x)) t := hqj
    have hp₁ := (contDiff_infty_iff_deriv.mp hdp).2
    have hq₁ := (contDiff_infty_iff_deriv.mp hdq).2
    have hpd (x : ℝ) := ((hdp.differentiable (by simp)) x).hasDerivAt
    have hpd' (x : ℝ) := ((hp₁.differentiable (by simp)) x).hasDerivAt
    have hqd (x : ℝ) := ((hdq.differentiable (by simp)) x).hasDerivAt
    have hqd' (x : ℝ) := ((hq₁.differentiable (by simp)) x).hasDerivAt
    have hjet : ‖jet f t‖ ≤ 12*D^2*η := by
      rcases H.2.2.2 with hl | hr
      · have he : f =ᶠ[𝓝 t] largeValue a dp := by
          filter_upwards [isOpen_ne.mem_nhds hl.2.1] with x hx
          dsimp [f,dp,p,p']
          rw [shear_value_large (fun r w => hP' w r) a x hx, shear_value_large (fun r w => hP w r) a x hx]
          unfold largeValue
          ring
        have hd : ∀ᶠ x in 𝓝 t, HasDerivAt (largeValue a dp) (largeFirst a dp (deriv dp) x) x := by
          filter_upwards [isOpen_ne.mem_nhds hl.2.1] with x hx
          exact (large_derivatives hx hpd hpd').1
        have hj := local_jet he hd (large_derivatives hl.2.1 hpd hpd').2
        rw [hj]
        simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
        exact ⟨hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2⟩
      · have he : f =ᶠ[𝓝 t] smallValue a dq := by
          have hcont : Continuous (fun x : ℝ => 1+a*x) := by fun_prop
          filter_upwards [(isOpen_ne.preimage hcont).mem_nhds hr.2.1] with x hx
          dsimp [f,dq,q,q']
          rw [shear_value_small (fun r w => hP' w r) a x hx, shear_value_small (fun r w => hP w r) a x hx]
          unfold smallValue
          ring
        have hd : ∀ᶠ x in 𝓝 t, HasDerivAt (smallValue a dq) (smallFirst a dq (deriv dq) x) x := by
          have hcont : Continuous (fun x : ℝ => 1+a*x) := by fun_prop
          filter_upwards [(isOpen_ne.preimage hcont).mem_nhds hr.2.1] with x hx
          exact (small_derivatives hx hqd hqd').1
        have hj := local_jet he hd (small_derivatives hr.2.1 hqd hqd').2
        rw [hj]
        simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
        exact ⟨hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2⟩
    rw [dist_eq_norm, ← hfj]
    exact hjet.trans_lt hη'

#print axioms jet_sub
#print axioms local_jet
#print axioms shear_near
end
end KKM.ShearedProfileControl
