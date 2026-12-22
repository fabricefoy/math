import SprayFlatContactSelection
import SprayFiveArcCompletion

/-! The flat tests for the five arcs of a thin triangle. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SprayFiveArcTriangle

open ShortGeodesicChart SprayScaledEndpoints SpraySignedPartners SprayMovingPlanes SprayFiveArcJoins
open SprayFiveArcDescent SprayFlatContactSelection SprayFiveArcCompletion HullInterpolation HullStageDescent

open private quadratic_eval_add_smul from SprayFlatContactSelection
open private fderiv_smul_of_homogeneous from SprayFiveArcDescent
open private reciprocalKernel partialU reciprocalKernel_smooth hasDerivAt_slice_u from SprayFlatContactSelection

noncomputable section

set_option maxHeartbeats 1800000

private abbrev BForm := Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ
private abbrev hor (x : Coord3) := x 2 = 0
private abbrev spanPair (u v z : Coord3) := ∃ a b : ℝ, z = a • u + b • v

private theorem minor_smul_left (s : ℝ) (u v : Coord3) :
    minor (s • u) v = s * minor u v := by
  simp only [minor,Pi.smul_apply,smul_eq_mul]
  ring

private theorem minor_smul_right (s : ℝ) (u v : Coord3) :
    minor u (s • v) = s * minor u v := by
  simp only [minor,Pi.smul_apply,smul_eq_mul]
  ring

private theorem minor_swap (u v : Coord3) : minor u v = -minor v u := by
  unfold minor
  ring

private theorem hor_decomp {u v z : Coord3} (hu : hor u) (hv : hor v) (hz : hor z)
    (hd : minor u v ≠ 0) :
    z = (minor z v / minor u v) • u + (minor u z / minor u v) • v := by
  funext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · unfold minor at *
    field_simp
    ring
  · unfold minor at *
    field_simp
    ring
  · simp [hu,hv,hz]

private theorem hor_smul_of_minor_zero {u w : Coord3} (hu : hor u) (hw : hor w)
    (hu₀ : u ≠ 0) (h : minor u w = 0) : ∃ a : ℝ, w = a • u := by
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu₀
      funext i
      fin_cases i <;> simp [h₀,hz,hu]
    have hw₀ : w 0 = 0 := by
      unfold minor at h
      rw [h₀,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₁
    refine ⟨w 1 / u 1,?_⟩
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,h₀,hu,hw₀,hw,h₁]
  · refine ⟨w 0 / u 0,?_⟩
    funext i
    fin_cases i
    · simp [Pi.smul_apply,smul_eq_mul,h₀]
    · simp only [Pi.smul_apply,smul_eq_mul]
      unfold minor at h
      field_simp
      linarith
    · simp [hu,hw]

private theorem quad_deriv (B : BForm) (hB : ∀ x y, B x y = B y x) (x : Coord3) :
    HasFDerivAt (fun w => B w w) ((2 : ℝ) • B x) x := by
  have H := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  convert H using 1
  ext y
  simp [hB x y,two_mul]

private theorem hess_smul {F : Coord3 → ℝ}
    (hF : ∀ r w, F (r • w) = r^2 * F w) {x : Coord3} {r : ℝ}
    (hr : r ≠ 0) (hx : ContDiffAt ℝ 2 F x) :
    fderiv ℝ (fderiv ℝ F) (r • x) = fderiv ℝ (fderiv ℝ F) x := by
  let L := r • ContinuousLinearMap.id ℝ Coord3
  have hLd : HasFDerivAt (fun y : Coord3 => r • y) L x := by
    exact (hasFDerivAt_id x).const_smul r
  have hG : ContDiffAt ℝ 2 F (r • x) := by
    have hM : ContDiff ℝ 2 (fun y : Coord3 => r⁻¹ • y) := contDiff_id.const_smul r⁻¹
    have he : (fun y : Coord3 => r^2 * F (r⁻¹ • y)) = F := by
      funext y
      rw [hF,← mul_assoc,← mul_pow,mul_inv_cancel₀ hr,one_pow,one_mul]
    have hx' : r⁻¹ • (r • x) = x := by simp [smul_smul,hr]
    rw [← he]
    have h := hx
    rw [← hx'] at h
    exact contDiffAt_const.mul (h.comp (r • x) hM.contDiffAt)
  have H₁ := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt.comp x hLd
  have H₂ := (((hx.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt).const_smul r
  have hEq : (fun y : Coord3 => fderiv ℝ F (r • y)) =ᶠ[𝓝 x] fun y => r • fderiv ℝ F y := by
    filter_upwards [hx.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    exact fderiv_smul_of_homogeneous hF hr (hy.differentiableAt (by norm_num))
  have h := (H₁.congr_of_eventuallyEq hEq.symm).unique H₂
  ext v w
  have h' := congrArg (fun D : BForm => D v w) h
  change fderiv ℝ (fderiv ℝ F) (r • x) (r • v) w =
    r * fderiv ℝ (fderiv ℝ F) x v w at h'
  rw [map_smul,smul_apply,smul_eq_mul] at h'
  exact mul_left_cancel₀ hr h'

/-- A strictly positive second derivative at a minimum follows from
nondegeneracy and the mean value theorem on its right. -/
private theorem positive_second_of_min {F : ℝ → ℝ} {t d : ℝ}
    (hF : Differentiable ℝ F) (hm : ∀ s, F t ≤ F s)
    (hd : HasDerivAt (deriv F) d t) (hne : d ≠ 0) : 0 < d := by
  by_contra! he
  have hn : d < 0 := lt_of_le_of_ne he hne
  have hz : deriv F t = 0 := (show IsLocalMin F t from Eventually.of_forall hm).deriv_eq_zero
  have H := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t)).eventually_lt_const hn
  have hneg : ∀ᶠ s in 𝓝[>] t, deriv F s < 0 := by
    filter_upwards [H,self_mem_nhdsWithin (s := Ioi t)] with s hs hs'
    rw [slope_def_field,hz,sub_zero,div_neg_iff] at hs
    exact (hs.resolve_left (fun hbad => (not_lt_of_ge (sub_pos.mpr (show t < s from hs')).le) hbad.2)).1
  obtain ⟨δ,hδ,hh⟩ := (nhdsGT_basis t).eventually_iff.mp hneg
  let b := (t + δ)/2
  have hb : t < b := by dsimp [b]; linarith
  obtain ⟨s,hs,hds⟩ := exists_deriv_eq_slope F hb hF.continuous.continuousOn hF.differentiableOn
  have hs' : s ∈ Ioo t δ := ⟨hs.1,hs.2.trans (by dsimp [b]; linarith)⟩
  have hd' := hh hs'
  rw [hds] at hd'
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hm b)) (sub_nonneg.mpr hb.le))) hd'


private theorem profile_smooth {A : Coord3 × Coord3 → Coord3} (h : SmoothOffRest A)
    (k : ℝ) {v : Coord3} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (signedProfile A 0 (k • vertical) 1) v := by
  obtain ⟨R,hR,hA⟩ := h
  exact contDiffAt_const.mul ((k • vertical).contDiff.contDiffAt.comp v
    ((hA 0 v (by simpa using hR) hv).comp v (contDiffAt_const.prodMk contDiffAt_id)))

private theorem profile_hom {A : Coord3 × Coord3 → Coord3}
    (h : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (k r : ℝ) (v : Coord3) :
    signedProfile A 0 (k • vertical) 1 (r • v) =
      r^2 * signedProfile A 0 (k • vertical) 1 v := by
  simp only [signedProfile,h,map_smul,smul_eq_mul]
  ring

private theorem profile_continuous {A : Coord3 × Coord3 → Coord3}
    (h : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest A) (k : ℝ) (v : Coord3) :
    ContinuousAt (signedProfile A 0 (k • vertical) 1) v := by
  obtain ⟨R,hR,hA⟩ := hs
  have hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v) :=
    fun v hv => (hA 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  exact continuousAt_const.mul ((k • vertical).continuous.continuousAt.comp
    ((profile_at_base_continuous h hC v).comp
      ((continuous_const.prodMk continuous_id).continuousAt (x := v))))

private theorem profile_factor (A : Coord3 × Coord3 → Coord3) (k s : ℝ) :
    signedProfile A 0 ((k*s) • vertical) 1 =
    fun v => k * signedProfile A 0 (s • vertical) 1 v := by
  funext v
  simp only [signedProfile,smul_apply,smul_eq_mul]
  ring

private structure FlatPair (P : Coord3 → ℝ) (u v : Coord3) where
  form : BForm
  symm : ∀ x y, form x y = form y x
  majorant : ∀ z, hor z → P z ≤ form z z
  contacts : ∀ z, hor z → (P z = form z z ↔ minor u z = 0 ∨ minor v z = 0)
  strictU : ∀ w, hor w → minor u w ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ (fun z => form z z - P z)) u w w
  strictV : ∀ w, hor w → minor v w ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ (fun z => form z z - P z)) v w w

private def FlatPair.swap {P : Coord3 → ℝ} {u v : Coord3} (h : FlatPair P u v) :
    FlatPair P v u :=
  ⟨h.form,h.symm,h.majorant,fun z hz => (h.contacts z hz).trans or_comm,h.strictV,h.strictU⟩

private theorem FlatPair.value {P : Coord3 → ℝ} {u v : Coord3}
    (h : FlatPair P u v) (hu : hor u) : P u = h.form u u :=
  (h.contacts u hu).mpr (Or.inl (by simp [minor, mul_comm]))

private theorem FlatPair.slope_deriv {P : Coord3 → ℝ} {u v w : Coord3}
    (h : FlatPair P u v) (hu : hor u) (hw : hor w) (hP : DifferentiableAt ℝ P u) :
    fderiv ℝ P u w = 2*h.form u w := by
  apply quadratic_contact_line_derivative h.form h.symm hP (h.value hu)
  intro r
  exact h.majorant _ (by simp [hor,hu,hw])

private theorem FlatPair.toTouch {P : Coord3 → ℝ} {u v : Coord3}
    (h : FlatPair P u v) (hu : hor u) (hv : hor v)
    (hPu : DifferentiableAt ℝ P u) (hPv : DifferentiableAt ℝ P v) :
    TouchingPair P u v := by
  have h₁ := h.slope_deriv hu hv hPu
  have h₂ : fderiv ℝ P v u = 2*h.form v u := h.swap.slope_deriv hv hu hPv
  have hval : P v = h.form v v := h.swap.value hv
  refine ⟨fun a b => ?_,?_⟩
  · rw [h.value hu,hval,h₁]
    have H := h.majorant (a • u + b • v) (by simp [hor,hu,hv])
    rw [quadratic_eval_add_smul _ h.symm] at H
    convert H using 1
    ring
  · rw [contactResidual,h₁,h₂,h.symm u v,sub_self]

private theorem FlatPair.unique {P : Coord3 → ℝ} {u v z : Coord3} (h : FlatPair P u v)
    (hu : hor u) (hv : hor v) (hz : hor z) (huv : minor u v ≠ 0) (huz : minor u z ≠ 0)
    (hP : DifferentiableAt ℝ P u) (ht : TouchingPair P u z) : minor v z = 0 := by
  have hj := reciprocal_touching_pair h.form h.symm hP (h.value hu) (h.swap.value hv)
    (fun r => h.majorant _ (by simp [hor,hu,hz])) (hor_decomp hu hv hz huv)
    (div_ne_zero huz huv) ht
  exact ((h.contacts z hz).mp (le_antisymm (h.majorant z hz) hj)).resolve_left huz

private def FlatPair.rescale {P : Coord3 → ℝ} {u v : Coord3} (h : FlatPair P u v)
    (hP : ∀ r w, P (r • w) = r^2 * P w) (hu : ContDiffAt ℝ 2 P u)
    (hv : ContDiffAt ℝ 2 P v) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    FlatPair P (r • u) (s • v) := by
  let F := fun z => h.form z z-P z
  have hF : ∀ k z, F (k • z) = k^2*F z := by
    intro k z
    simp only [F,map_smul,smul_apply,smul_eq_mul,hP]
    ring
  have hB (x : Coord3) : ContDiffAt ℝ 2 (fun z => h.form z z) x :=
    h.form.contDiff.contDiffAt.clm_apply contDiffAt_id
  have hU := hess_smul hF hr ((hB u).sub hu)
  have hV := hess_smul hF hs ((hB v).sub hv)
  refine ⟨h.form,h.symm,h.majorant,?_,?_,?_⟩
  · intro z hz
    simpa only [minor_smul_left,mul_eq_zero,hr,hs,false_or] using h.contacts z hz
  · intro w hw hd
    rw [hU]
    exact h.strictU w hw (fun hh => hd (by rw [minor_smul_left,hh,mul_zero]))
  · intro w hw hd
    rw [hV]
    exact h.strictV w hw (fun hh => hd (by rw [minor_smul_left,hh,mul_zero]))

private def FlatPair.mul {P : Coord3 → ℝ} {u v : Coord3} (h : FlatPair P u v)
    (hu : ContDiffAt ℝ 2 P u) (hv : ContDiffAt ℝ 2 P v) {k : ℝ} (hk : 0 < k) :
    FlatPair (fun z => k*P z) u v := by
  have he : (fun z => (k • h.form) z z - k*P z) = fun z => k*(h.form z z-P z) := by
    funext z
    simp [sub_mul,mul_sub,smul_apply,smul_eq_mul]
  have hD (x : Coord3) (hx : ContDiffAt ℝ 2 P x) : ∀ w,
      fderiv ℝ (fderiv ℝ (fun z => k*(h.form z z-P z))) x w w =
        k*fderiv ℝ (fderiv ℝ (fun z => h.form z z-P z)) x w w := by
    intro w
    let Q := fun z => h.form z z-P z
    have hQ : ContDiffAt ℝ 2 Q x :=
      (h.form.contDiff.contDiffAt.clm_apply contDiffAt_id).sub hx
    have hH := ((hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    have hK : HasFDerivAt (fderiv ℝ (fun z => k*Q z)) (k • fderiv ℝ (fderiv ℝ Q) x) x := by
      apply (hH.const_smul k).congr_of_eventuallyEq
      filter_upwards [hQ.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
      exact ((hw.differentiableAt (by norm_num)).hasFDerivAt.const_mul k).fderiv
    rw [hK.fderiv]
    rfl
  refine ⟨k • h.form,fun x y => by simp [h.symm x y],?_,?_,?_,?_⟩
  · intro z hz
    exact mul_le_mul_of_nonneg_left (h.majorant z hz) hk.le
  · intro z hz
    simp only [smul_apply,smul_eq_mul,mul_right_inj' hk.ne']
    exact h.contacts z hz
  · intro w hw hd
    rw [he,hD u hu w]
    exact mul_pos hk (h.strictU w hw hd)
  · intro w hw hd
    rw [he,hD v hv w]
    exact mul_pos hk (h.strictV w hw hd)

private theorem FlatPair.neg_hessian {P : Coord3 → ℝ} {u v : Coord3} (h : FlatPair P u v)
    (hPu : ContDiffAt ℝ 2 P u) (w : Coord3) :
    fderiv ℝ (fderiv ℝ (fun z => h.form z z-P z)) u w w =
      2*h.form w w - fderiv ℝ (fderiv ℝ P) u w w := by
  have hH := ((hPu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hK : HasFDerivAt (fderiv ℝ (fun z => h.form z z-P z))
      ((2 : ℝ) • h.form - fderiv ℝ (fderiv ℝ P) u) u := by
    apply ((h.form.hasFDerivAt (x := u)).const_smul (2 : ℝ) |>.sub hH).congr_of_eventuallyEq
    filter_upwards [hPu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with z hz
    exact ((quad_deriv h.form h.symm z).sub (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hK.fderiv]
  rfl

private theorem FlatPair.simple {P : Coord3 → ℝ} {u v : Coord3}
    (h : FlatPair P u v) (hu : hor u) (hv : hor v) (hn : v ≠ 0) (hd : minor u v ≠ 0)
    (hPu : ContDiffAt ℝ 2 P u) (hPv : DifferentiableAt ℝ P v) : SimpleFlatFoot P u v := by
  let Q := fun z => P z-h.form z z
  have hQ : ContDiffAt ℝ 2 Q u := hPu.sub
    (h.form.contDiff.contDiffAt.clm_apply contDiffAt_id)
  have hzero (x z : Coord3) (hx : DifferentiableAt ℝ P x)
      (he : fderiv ℝ P x z = 2*h.form x z) : fderiv ℝ Q x z = 0 := by
    rw [(hx.hasFDerivAt.sub (quad_deriv h.form h.symm x)).fderiv]
    simp [he]
  apply simpleFlatFoot_of_planar_hessian h.form h.symm hu hv hn hPu hPv
    (hzero u v (hPu.differentiableAt (by norm_num))
      (h.slope_deriv hu hv (hPu.differentiableAt (by norm_num))))
    (fun w hw => hzero v w hPv (h.swap.slope_deriv hv hw hPv))
    ((hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have H : fderiv ℝ (fderiv ℝ Q) u = fderiv ℝ (fderiv ℝ P) u - (2 : ℝ) • h.form := by
    have Hd := ((hPu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    apply HasFDerivAt.fderiv
    apply (Hd.sub ((h.form.hasFDerivAt (x := u)).const_smul (2 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hPu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with z hz
    exact (((hz.differentiableAt (by norm_num)).hasFDerivAt).sub (quad_deriv h.form h.symm z)).fderiv
  have hp := h.strictU v hv hd
  rw [h.neg_hessian hPu] at hp
  rw [H,sub_apply,sub_apply]
  simp only [smul_apply,smul_eq_mul]
  linarith


private def lift (shift : ℝ) (w : ℝ × ℝ) : Coord3 := ![w.1,w.2+shift*w.1,0]

private abbrev old (shift t : ℝ) := lift shift (1,t)
private abbrev partner (shift u : ℝ) := lift shift (u,1)

private theorem lift_hor (shift : ℝ) (w : ℝ × ℝ) : hor (lift shift w) := by
  simp [hor,lift]

private theorem lift_ne (shift : ℝ) {w : ℝ × ℝ} (h : w ≠ 0) : lift shift w ≠ 0 := by
  intro hz
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  simp only [lift,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] at h₀ h₁
  apply h
  exact Prod.ext h₀ (by simpa [h₀] using h₁)

private theorem lift_minor (shift : ℝ) (v w : ℝ × ℝ) :
    minor (lift shift v) (lift shift w) = v.1*w.2-v.2*w.1 := by
  simp only [lift,minor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

private theorem lift_surj (shift : ℝ) {v : Coord3} (hv : hor v) :
    lift shift (v 0,v 1-shift*v 0) = v := by
  funext i
  fin_cases i <;> simp [lift,hor] at hv ⊢
  · exact hv.symm

private theorem lift_smooth (shift : ℝ) : ContDiff ℝ ∞ (lift shift) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd.add (contDiff_const.mul contDiff_fst)
  · exact contDiff_const

private theorem lift_profile {A : Coord3 × Coord3 → Coord3} (shift : ℝ) (w : ℝ × ℝ) :
    signedProfile A 0 vertical 1 (lift shift w) = horizontalSprayProfile A (w.1,w.2+shift*w.1) :=
  rfl

private theorem shifted_second {F : Coord3 → ℝ} {x w : Coord3} {f : ℝ → ℝ} {t d : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (he : ∀ s : ℝ, f (t+s) = F (x+s • w))
    (hd : HasDerivAt (deriv f) d t) :
    fderiv ℝ (fderiv ℝ F) x w w = d := by
  have H := affine_profile_second_derivative (v := w) hF
  have H' := HasDerivAt.comp_const_add t 0 (by simpa using hd : HasDerivAt (deriv f) d (t+0))
  have he' : deriv (fun s : ℝ => F (x+s • w)) = fun s => deriv f (t+s) := by
    rw [← show (fun s : ℝ => f (t+s)) = (fun s => F (x+s • w)) from funext he]
    exact funext fun s => deriv_comp_const_add f t s
  rw [he'] at H
  exact H.unique (by simpa using H')

private theorem strict_transverse {P : Coord3 → ℝ} {x w : Coord3} (B : BForm)
    (hB : ∀ x y, B x y = B y x)
    (hP : ∀ r w, P (r • w) = r^2 * P w)
    (hPx : ContDiffAt ℝ 2 P x) (hx : hor x) (hw : hor w) (hd : minor x w ≠ 0)
    (he : P x = B x x) (hmaj : ∀ z, hor z → P z ≤ B z z)
    (hH : 0 < fderiv ℝ (fderiv ℝ (fun z => B z z - P z)) x w w)
    {z : Coord3} (hz : hor z) (hD : minor x z ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (fun z => B z z - P z)) x z z := by
  let Q := fun z => B z z - P z
  have hQ : ContDiffAt ℝ 2 Q x :=
    (B.contDiff.contDiffAt.clm_apply contDiffAt_id).sub hPx
  have hQh : ∀ r z, Q (r • z) = r^2 * Q z := by
    intro r z
    simp only [Q,map_smul,smul_apply,smul_eq_mul,hP]
    ring
  have hzero (d : Coord3) (hh : hor d) : fderiv ℝ Q x d = 0 := by
    have hgrad := quadratic_contact_line_derivative (v := d) B hB
      (hPx.differentiableAt (by norm_num)) he (fun r => hmaj _ (by simp [hor,hx,hh]))
    rw [((quad_deriv B hB x).sub (hPx.differentiableAt (by norm_num)).hasFDerivAt).fderiv,
      sub_apply,smul_apply,smul_eq_mul,hgrad,sub_self]
  have HH := homogeneous_hessian_transverse hQ hQh (hzero x hx) (hzero w hw)
    (a := minor z w / minor x w) (b := minor x z / minor x w)
  have heq := (hor_decomp hx hw hz hd)
  have hs := mul_pos (sq_pos_of_ne_zero (div_ne_zero hD hd)) hH
  change 0 < fderiv ℝ (fderiv ℝ Q) x z z
  calc
    0 < (minor x z / minor x w)^2 * fderiv ℝ (fderiv ℝ Q) x w w := hs
    _ = fderiv ℝ (fderiv ℝ Q) x z z := by
      dsimp at HH
      rw [← heq] at HH
      exact HH.symm

/-- A signed majorant in the two slope charts gives a flat pair in the
original chart, with its strict Hessians along every horizontal transverse. -/
private def pair_of_branch
    {A : Coord3 × Coord3 → Coord3} (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsm : SmoothOffRest A) (shift t u σ : ℝ) (hσ : σ ≠ 0)
    (hd : 1-t*u ≠ 0)
    (F : ℝ × ℝ → ℝ) (hF : F = fun w => horizontalSprayProfile A (w.1,w.2+shift*w.1))
    (p : ℝ → ℝ) (hp : p = fun s => F (1,s))
    (q : ℝ → ℝ) (hq : q = fun s => F (s,1))
    (K : ℝ × ℝ → ℝ) (hK : K = fun z => reciprocalKernel p q z.1 z.2)
    (hk : fderiv ℝ (partialU K) (t,u) (0,1) ≠ 0)
    (hc : 2*K (t,u) - deriv (deriv p) t ≠ 0)
    (hmaj : ∀ w, σ*F w ≤ σ*contactQuadratic p t (K (t,u)) w)
    (he : ∀ w, F w = contactQuadratic p t (K (t,u)) w ↔ w.2 = t*w.1 ∨ w.1 = u*w.2) :
    FlatPair (signedProfile A 0 (σ • vertical) 1) (old shift t) (partner shift u) := by
  let P := signedProfile A 0 (σ • vertical) 1
  let X : Coord3 →L[ℝ] ℝ := proj 0
  let Y : Coord3 →L[ℝ] ℝ := proj 1 - (shift+t) • proj 0
  let B : BForm := σ • (p t • X.smulRight X +
    (deriv p t / 2) • (X.smulRight Y + Y.smulRight X) + K (t,u) • Y.smulRight Y)
  have hBeval (x y : Coord3) :
      B x y = σ*(p t*(X x*X y)+(deriv p t/2)*(X x*Y y+Y x*X y)+K (t,u)*(Y x*Y y)) := by
    simp only [B,smul_apply,add_apply,smulRight_apply,smul_eq_mul]
  have hBsym (x y : Coord3) : B x y = B y x := by
    rw [hBeval,hBeval]
    ring
  have hB (w : ℝ × ℝ) : B (lift shift w) (lift shift w) =
      σ * contactQuadratic p t (K (t,u)) w := by
    rw [hBeval]
    simp only [contactQuadratic,X,Y,sub_apply,smul_apply,smul_eq_mul,proj_apply,
      lift,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have hPl (w : ℝ × ℝ) : P (lift shift w) = σ*F w := by
    rw [hF]
    simp only [P,signedProfile,horizontalSprayProfile,lift,smul_apply,smul_eq_mul]
    ring
  have hmajor (x : Coord3) (hx : hor x) : P x ≤ B x x := by
    have H := hmaj (x 0,x 1-shift*x 0)
    rw [← hB,← hPl,lift_surj shift hx] at H
    exact H
  have heq (x : Coord3) (hx : hor x) : P x = B x x ↔
      minor (old shift t) x = 0 ∨ minor (partner shift u) x = 0 := by
    have H (w : ℝ × ℝ) : P (lift shift w) = B (lift shift w) (lift shift w) ↔
        minor (old shift t) (lift shift w) = 0 ∨ minor (partner shift u) (lift shift w) = 0 := by
      rw [hB,hPl,mul_right_inj' hσ,he,lift_minor,lift_minor]
      simp only [sub_eq_zero,one_mul,mul_one]
      exact or_congr Iff.rfl eq_comm
    simpa only [lift_surj shift hx] using H (x 0,x 1-shift*x 0)
  let Q := fun x => B x x-P x
  have hQh (w : ℝ × ℝ) : Q (lift shift w) =
      σ * (contactQuadratic p t (K (t,u)) w - F w) := by
    rw [show Q (lift shift w) = B (lift shift w) (lift shift w)-P (lift shift w) from rfl,
      hB,hPl,mul_sub]
  have hP₂ (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 P v :=
    (profile_smooth hsm σ hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hQ₂ (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 Q v :=
    (B.contDiff.contDiffAt.clm_apply contDiffAt_id).sub (hP₂ v hv)
  have hFn (w : ℝ × ℝ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ F w := by
    rw [hF]
    have H := (profile_smooth hsm 1 (lift_ne shift hw)).comp w (lift_smooth shift).contDiffAt
    simpa only [one_smul,Function.comp_def,lift_profile] using H
  have hp₃ : ContDiff ℝ 3 p := by
    rw [hp,contDiff_iff_contDiffAt]
    intro τ
    exact ((hFn (1,τ) (by simp)).comp τ (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hq₂ : ContDiff ℝ 2 q := by
    rw [hq,contDiff_iff_contDiffAt]
    intro τ
    exact ((hFn (τ,1) (by simp)).comp τ (contDiffAt_id.prodMk contDiffAt_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  let e₂ := lift shift (0,1)
  let e₁ := lift shift (1,0)
  have hBase (s : ℝ) : old shift t+s • e₂ = old shift (t+s) := by
    funext i
    fin_cases i <;> simp [old,e₂,lift,Pi.smul_apply,smul_eq_mul]; ring
  have hPartner (s : ℝ) : partner shift u+s • e₁ = partner shift (u+s) := by
    funext i
    fin_cases i <;> simp [partner,e₁,lift,Pi.smul_apply,smul_eq_mul]; ring
  have hU₀ : old shift t ≠ 0 := lift_ne shift (by simp)
  have hV₀ : partner shift u ≠ 0 := lift_ne shift (by simp)
  have hU : hor (old shift t) := lift_hor shift _
  have hV : hor (partner shift u) := lift_hor shift _
  have heU : P (old shift t) = B (old shift t) (old shift t) :=
    (heq _ hU).mpr (Or.inl (by simp [minor,mul_comm]))
  have heV : P (partner shift u) = B (partner shift u) (partner shift u) :=
    (heq _ hV).mpr (Or.inr (by simp [minor,mul_comm]))
  have hpos (x y : Coord3) (s d : ℝ) (g : ℝ → ℝ)
      (hQx : ContDiffAt ℝ 2 Q x) (hG : Differentiable ℝ g)
      (hEq : ∀ r, g (s+r) = Q (x+r • y)) (hm : ∀ r, g s ≤ g r)
      (hD : HasDerivAt (deriv g) d s) (hn : d ≠ 0) :
      0 < fderiv ℝ (fderiv ℝ Q) x y y := by
    rw [shifted_second hQx hEq hD]
    exact positive_second_of_min hG hm hD hn
  have hbase (s : ℝ) :
      Q (old shift s) = σ * (contactQuadratic p t (K (t,u)) (1,s) - p s) := by
    rw [hQh,show p s = F (1,s) by rw [hp]]
  have hpart (s : ℝ) :
      Q (partner shift s) = σ * (contactQuadratic p t (K (t,u)) (s,1) - q s) := by
    rw [hQh,show q s = F (s,1) by rw [hq]]
  have hstationary : partialU K (t,u) = 0 := by
    let g (s : ℝ) := contactQuadratic p t (K (t,u)) (s,1) - q s
    have hg : g u = 0 := by
      have H := (he (u,1)).mpr (Or.inr (by simp))
      dsimp [g]
      rw [show q u = F (u,1) by rw [hq],H,sub_self]
    have hgEq : g =ᶠ[𝓝 u] fun s => (1-t*s)^2*(K (t,u)-K (t,s)) := by
      have hnear : ∀ᶠ s in 𝓝 u, 1-t*s ≠ 0 :=
        (show Continuous (fun s => 1-t*s) by fun_prop).continuousAt.tendsto.eventually
          (isOpen_ne.mem_nhds hd)
      filter_upwards [hnear] with s hs
      simp only [g,contactQuadratic,hK]
      unfold reciprocalKernel PlanarContactSelection.reciprocalKernel
      field_simp [hs]
      ring
    have hmin : IsLocalMin (fun s => σ*g s) u := Eventually.of_forall fun s => by
      change σ*g u ≤ σ*g s
      rw [hg,mul_zero]
      have H := hmaj (s,1)
      rw [show F (s,1) = q s by rw [hq]] at H
      dsimp [g]
      linarith only [H]
    have hKS : ∀ᶠ s in 𝓝 u, HasDerivAt (fun s => K (t,s)) (partialU K (t,s)) s := by
      have hnear : ∀ᶠ s in 𝓝 u, 1-t*s ≠ 0 :=
        (show Continuous (fun s => 1-t*s) by fun_prop).continuousAt.tendsto.eventually
          (isOpen_ne.mem_nhds hd)
      filter_upwards [hnear] with s hs
      rw [hK]
      exact hasDerivAt_slice_u ((reciprocalKernel_smooth hp₃ hq₂ t s hs).differentiableAt (by norm_num))
    have H := (((((hasDerivAt_id u).const_mul t).const_sub 1).pow 2).mul
      ((hKS.self_of_nhds).const_sub (K (t,u)))).const_mul σ
    have hE : (fun s => σ * ((1-t*s)^2*(K (t,u)-K (t,s)))) =ᶠ[𝓝 u] fun s => σ*g s :=
      hgEq.symm.mono (fun s hs => congrArg (fun z => σ*z) hs)
    have H' := H.congr_of_eventuallyEq hE.symm
    have H₀ := hmin.hasDerivAt_eq_zero H'
    simp only [id_eq,sub_self,mul_zero,zero_add] at H₀
    have H₁ := (mul_eq_zero.mp H₀).resolve_left hσ
    exact neg_eq_zero.mp ((mul_eq_zero.mp H₁).resolve_left (pow_ne_zero _ hd))
  have hbD := (contact_base_second_derivative hp₃ t (K (t,u))).const_mul σ
  have hpD := (contact_partner_second_derivative (P := F) (by simpa only [hp] using hp₃)
     (by simpa only [hq] using hq₂) hd)
  have hpD' : HasDerivAt (deriv (fun s => contactQuadratic p t (K (t,u)) (s,1)-q s))
      (-(1-t*u)^2 * fderiv ℝ (partialU K) (t,u) (0,1)) u := by
    simpa only [hp,hq,hK] using hpD (by simpa only [hp,hq,hK] using hstationary)
  have hDG (g : ℝ → ℝ) (hg : Differentiable ℝ g) :
     deriv (fun s => σ*g s) = fun s => σ*deriv g s :=
    funext fun s => ((hg s).hasDerivAt.const_mul σ).deriv
  have hG₁ : Differentiable ℝ (fun s => contactQuadratic p t (K (t,u)) (1,s)-p s) := by
    have hp' := hp₃.differentiable (by norm_num)
    unfold contactQuadratic
    fun_prop
  have hG₂ : Differentiable ℝ (fun s => contactQuadratic p t (K (t,u)) (s,1)-q s) := by
    have hq' := hq₂.differentiable (by norm_num)
    unfold contactQuadratic
    fun_prop
  have H₁ : 0 < fderiv ℝ (fderiv ℝ Q) (old shift t) e₂ e₂ := by
    apply hpos _ _ t (σ*(2*K (t,u)-deriv (deriv p) t))
      (fun s => σ * (contactQuadratic p t (K (t,u)) (1,s) - p s)) (hQ₂ _ hU₀)
      (hG₁.const_mul σ)
    · intro r
      rw [hBase,hbase]
    · intro r
      rw [← hbase,← hbase]
      change B _ _ - P _ ≤ _
      rw [heU,sub_self]
      exact sub_nonneg.mpr (hmajor _ (lift_hor _ _))
    · rw [hDG _ hG₁]
      exact hbD
    · exact mul_ne_zero hσ hc
  have H₂ : 0 < fderiv ℝ (fderiv ℝ Q) (partner shift u) e₁ e₁ := by
    apply hpos _ _ u (σ*(-(1-t*u)^2 * fderiv ℝ (partialU K) (t,u) (0,1)))
      (fun s => σ * (contactQuadratic p t (K (t,u)) (s,1) - q s)) (hQ₂ _ hV₀)
      (hG₂.const_mul σ)
    · intro r
      rw [hPartner,hpart]
    · intro r
      rw [← hpart,← hpart]
      change B _ _ - P _ ≤ _
      rw [heV,sub_self]
      exact sub_nonneg.mpr (hmajor _ (lift_hor _ _))
    · rw [hDG _ hG₂]
      exact hpD'.const_mul σ
    · exact mul_ne_zero hσ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd)) hk)
  exact ⟨B,hBsym,hmajor,heq,
    fun w hw hn => strict_transverse B hBsym (profile_hom hhom σ) (hP₂ _ hU₀) hU
      (lift_hor _ _) (by rw [lift_minor]; norm_num) heU hmajor H₁ hw hn,
    fun w hw hn => strict_transverse B hBsym (profile_hom hhom σ) (hP₂ _ hV₀) hV
      (lift_hor _ _) (by rw [lift_minor]; norm_num) heV hmajor H₂ hw hn⟩


private theorem FlatPair.diagonal {A : Coord3 × Coord3 → Coord3} {v z w : Coord3} {k : ℝ}
    (h : FlatPair (signedProfile A 0 (k • vertical) 1) v z)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsm : SmoothOffRest A) (hv : hor v) (hz : hor z) (hw : hor w)
    (hv₀ : v ≠ 0) (hd : minor v w ≠ 0) (he : minor v z ≠ 0) :
    DiagonalGap A (k • vertical) v w := by
  obtain ⟨R,hR,hA⟩ := hsm
  have hC : ContDiffAt ℝ 2 A (0,v) :=
    (hA 0 v (by simpa using hR) hv₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hP : ContDiffAt ℝ 2 (signedProfile A 0 (k • vertical) 1) v :=
    (profile_smooth ⟨R,hR,hA⟩ k hv₀).of_le (WithTop.coe_le_coe.mpr le_top)
  apply signed_diagonalGap_of_quadratic (k • vertical) h.form h.symm hhom hC
    (a := minor z w / minor v w) (b := minor v z / minor v w)
    (h.value hv) (fun r => h.majorant _ (by simp [hor,hv,hw]))
  · have H := h.strictU w hw hd
    rw [h.neg_hessian hP] at H
    linarith only [H]
  · exact div_ne_zero he hd
  · rw [← hor_decomp hv hw hz hd]
    exact h.swap.value hz
  · rw [← hor_decomp hv hw hz hd]
    exact profile_continuous hhom ⟨R,hR,hA⟩ k z

private theorem flatProfile_eq (A : Coord3 × Coord3 → Coord3)
    {x y z : Coord3} (hx : hor x) (hy : hor y) (hz : hor z) (k : ℝ) :
    flatProfile A x y z k =
      fun v => minor (y-x) (z-x) * signedProfile A 0 (k • vertical) 1 v := by
  rw [flatProfile_horizontal_normalization (by simp [hor,hx,hy]) (by simp [hor,hx,hz])]
  funext w
  simp only [signedProfile,smul_apply,smul_eq_mul]
  ring

private theorem touch_of_positive_mul {P : Coord3 → ℝ} {u v : Coord3}
    (hu : DifferentiableAt ℝ P u) (hv : DifferentiableAt ℝ P v) {c : ℝ} (hc : 0 < c)
    (h : TouchingPair (fun w => c*P w) u v) : TouchingPair P u v := by
  have H := h.mul (hu.const_mul c) (hv.const_mul c) (inv_pos.mpr hc).le
  have he : (fun w => c⁻¹ * (c * P w)) = P := by
    funext w
    rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  rwa [he] at H

private theorem minor_ne_nonzero_left {u v : Coord3} (hd : minor u v ≠ 0) : u ≠ 0 := by
  intro he
  apply hd
  simp [he,minor]

private theorem minor_ne_nonzero_right {u v : Coord3} (hd : minor u v ≠ 0) : v ≠ 0 :=
  minor_ne_nonzero_left (by rw [minor_swap]; exact neg_ne_zero.mpr hd)

private theorem minor_common_line {x y z : Coord3} (hx : hor x) (hy : hor y) (hz : hor z)
    (hn : z ≠ 0) (h₁ : minor x z = 0) (h₂ : minor y z = 0) : minor x y = 0 := by
  obtain ⟨a,ha⟩ := hor_smul_of_minor_zero hz hx hn (by rw [minor_swap,h₁,neg_zero])
  obtain ⟨b,hb⟩ := hor_smul_of_minor_zero hz hy hn (by rw [minor_swap,h₂,neg_zero])
  rw [ha,hb,minor_smul_left,minor_smul_right]
  simp [minor,mul_comm]

private theorem old_ne (shift t : ℝ) : old shift t ≠ 0 := lift_ne shift (by simp)
private theorem partner_ne (shift u : ℝ) : partner shift u ≠ 0 := lift_ne shift (by simp)
private theorem old_minor (shift s t : ℝ) : minor (old shift s) (old shift t) = t-s := by
  rw [lift_minor]
  simp
private theorem partner_minor (shift s t : ℝ) :
    minor (partner shift s) (partner shift t) = s-t := by
  rw [lift_minor]
  simp
private theorem old_partner_minor (shift s u : ℝ) :
    minor (old shift s) (partner shift u) = 1-s*u := by
  rw [lift_minor]
  simp

private def foot (b t u : ℝ) := 1/2-b*u/(1-t*u)

private def thinA : Coord3 := 0
private def thinB (m t : ℝ) : Coord3 := old m t
private def thinC (m t b : ℝ) : Coord3 := lift m (1/2,t/2+b)

private theorem apex_displacement (m t b s : ℝ) :
    thinC m t b - (thinA+s • (thinB m t-thinA)) =
      lift m (1/2-s,t*(1/2-s)+b) := by
  funext i
  fin_cases i <;> simp [thinA,thinB,thinC,lift,Pi.smul_apply,smul_eq_mul]; ring

private theorem apex_foot (m t b u : ℝ) (hu : 1-t*u ≠ 0) :
    thinC m t b - (thinA+foot b t u • (thinB m t-thinA)) =
      (b/(1-t*u)) • partner m u := by
  rw [apex_displacement]
  funext i
  fin_cases i <;> simp [foot,lift,Pi.smul_apply,smul_eq_mul] <;> field_simp; ring

private theorem apex_minor (m t b s : ℝ) :
    minor (old m t) (thinC m t b - (thinA+s • (thinB m t-thinA))) = b := by
  rw [apex_displacement,lift_minor]
  simp

private theorem foot_minor (m t b s u : ℝ) (hu : 1-t*u ≠ 0) :
    minor (partner m u) (thinC m t b - (thinA+s • (thinB m t-thinA))) =
      (1-t*u)*(s-foot b t u) := by
  rw [apex_displacement,lift_minor]
  simp only [foot]
  field_simp
  ring

private abbrev J := Icc (0 : ℝ) 1

private theorem opposite_pencils (m t b : ℝ) (d : Fin 2) {s : ℝ} (hs : s ∈ J) :
    let a := thinA
    let B := thinB m t
    let c := thinC m t b
    let v := (![a,B] : Fin 2 → Coord3) d
    let e₀ := (![B,a] : Fin 2 → Coord3) d
    let ρ := (![s/2-1,1-s/2] : Fin 2 → ℝ) d
    let τ := (![t+s*b/(1-s/2),t+s*b/(-1+s/2)] : Fin 2 → ℝ) d
    ρ ≠ 0 ∧
    v-(e₀+s • (c-e₀)) = ρ • old m τ ∧
    minor (c-e₀) (v-e₀) = (![b,-b] : Fin 2 → ℝ) d := by
  have hp : 0 < 1-s/2 := by linarith [hs.2]
  have hn : -1+s/2 ≠ 0 := by linarith
  have hp' : 2-s ≠ 0 := by linarith [hs.2]
  have hn' : -2+s ≠ 0 := by linarith [hs.2]
  fin_cases d <;> dsimp <;> refine ⟨by linarith,?_,?_⟩
  · funext i
    fin_cases i <;> simp [thinA,thinB,thinC,lift,Pi.smul_apply,smul_eq_mul] <;>
      field_simp [hp',hn'] <;> ring
  · simp [minor,thinA,thinB,thinC,lift]
    ring
  · funext i
    fin_cases i <;> simp [thinA,thinB,thinC,lift,Pi.smul_apply,smul_eq_mul] <;>
      field_simp [hp',hn']; ring
  · simp [minor,thinA,thinB,thinC,lift]
    ring

private theorem moving_pencil_minor (v f W : Coord3) (r : ℝ) :
    minor W (v-(f+r • W)) = minor W (v-f) := by
  simp only [minor,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem reverse_pencil (m t b f : ℝ) (d : Fin 2) (s : ℝ) :
    let a := thinA
    let B := thinB m t
    let c := thinC m t b
    let e := a+f • (B-a)
    let v := (![a,B] : Fin 2 → Coord3) d
    minor (c-e) (v-e) = b * (f - (![0,1] : Fin 2 → ℝ) d) ∧
      minor (old m t) (v-(e+s • (c-e))) = -s*b := by
  fin_cases d <;> (constructor <;>
    simp only [thinA,thinB,thinC,old,minor,lift,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,Fin.reduceFinMk,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,
      smul_eq_mul] <;> ring)

private theorem arc_formula (m t b u₁ u₂ : ℝ) (h₁ : 1-t*u₁ ≠ 0) (h₂ : 1-t*u₂ ≠ 0) :
    ∀ i : Fin 5,
      let e := fiveFlatEndpoints thinA (thinB m t) (thinC m t b) (foot b t u₁) (foot b t u₂) i
      e.2-e.1 = (![old m t,(1/2 : ℝ) • old m (t+2*b),(-1/2 : ℝ) • old m (t-2*b),
        (b/(1-t*u₁)) • partner m u₁,(b/(1-t*u₂)) • partner m u₂] : Fin 5 → Coord3) i := by
  intro i
  fin_cases i
  · simp [fiveFlatEndpoints,thinA,thinB]
  · funext j
    fin_cases j <;> simp [fiveFlatEndpoints,thinA,thinB,thinC,lift,Pi.smul_apply,smul_eq_mul]; ring
  · funext j
    fin_cases j <;> simp [fiveFlatEndpoints,thinA,thinB,thinC,lift,Pi.smul_apply,smul_eq_mul] <;> ring
  · exact apex_foot m t b u₁ h₁
  · exact apex_foot m t b u₂ h₂

private theorem arc_endpoints_horizontal (m t b f₁ f₂ : ℝ) (i : Fin 5) :
    let e := fiveFlatEndpoints thinA (thinB m t) (thinC m t b) f₁ f₂ i
    hor e.1 ∧ hor e.2 := by
  fin_cases i <;> simp [fiveFlatEndpoints,thinA,thinB,thinC,hor,lift]

private theorem old_arc_data (m t b u₁ u₂ : ℝ) (h₁ : 1-t*u₁ ≠ 0) (h₂ : 1-t*u₂ ≠ 0)
    (i : Fin 5) (hi : i.val < 3) :
    let T := (![t,t+2*b,t-2*b,0,0] : Fin 5 → ℝ) i
    let R := (![1,1/2,-1/2,0,0] : Fin 5 → ℝ) i
    let e := fiveFlatEndpoints thinA (thinB m t) (thinC m t b) (foot b t u₁) (foot b t u₂) i
    e.2-e.1 = R • old m T ∧ R ≠ 0 := by
  have H := arc_formula m t b u₁ u₂ h₁ h₂ i
  fin_cases i <;> norm_num at hi ⊢
  · simpa using H
  · simpa using H
  · simpa [neg_div,neg_smul] using H

private theorem old_slope_inj (t b : ℝ) (hb : 0 < b) {i j : Fin 5}
    (hi : i.val < 3) (hj : j.val < 3) (hn : i ≠ j) :
    (![t,t+2*b,t-2*b,0,0] : Fin 5 → ℝ) i ≠ (![t,t+2*b,t-2*b,0,0] : Fin 5 → ℝ) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num at hi hj hn ⊢ <;> linarith

private theorem old_slope_mem {S : Set ℝ} (t b : ℝ) (hb : 0 < b)
    (hsmall : Icc (-(2*b)) (2*b) ⊆ (fun z : ℝ => t+z) ⁻¹' S)
    {i : Fin 5} (hi : i.val < 3) :
    (![t,t+2*b,t-2*b,0,0] : Fin 5 → ℝ) i ∈ S := by
  have h₀ := hsmall (show 0 ∈ Icc (-(2*b)) (2*b) from ⟨by linarith,by linarith⟩)
  have h₁ := hsmall (show 2*b ∈ Icc (-(2*b)) (2*b) from ⟨by linarith,le_rfl⟩)
  have h₂ := hsmall (show -(2*b) ∈ Icc (-(2*b)) (2*b) from ⟨le_rfl,by linarith⟩)
  simp only [mem_preimage,add_zero,← sub_eq_add_neg] at h₀ h₁ h₂
  fin_cases i <;> norm_num at hi ⊢
  · exact h₀
  · exact h₁
  · exact h₂


/-- A nonquadratic transverse profile gives one anchored triangle shape
whose actual ordinary short-spray hull is nonclosed at every sufficiently
small positive scale. -/
theorem nonquadratic_profile_supported_five_arc_hull {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsm : SmoothOffRest A)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ,
      horizontalSprayProfile A w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    ∃ b c : Coord3, b 2 = 0 ∧ c 2 = 0 ∧ minor b c ≠ 0 ∧
      ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ s ≠ t ∧
      ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ),
        Tendsto f₁ (𝓝[>] 0) (𝓝 s) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 t) ∧
        ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
          f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
          SupportedFiveArcHull g (hull (interpolation g) (fiveVertices 0 b c r))
            (arcUnion g r (fiveArcEndpoints g 0 b c f₁ f₂ r)) := by
  obtain ⟨m,S,lo,hi,hSo,⟨t,ht⟩,hlo,hhi,hloC,hhiC,hbranches⟩ :=
    arbitrary_spray_has_strict_flat_contacts hhom hsm hnq
  let F : ℝ × ℝ → ℝ := fun w => horizontalSprayProfile A (w.1,w.2+m*w.1)
  let p : ℝ → ℝ := fun s => F (1,s)
  let q : ℝ → ℝ := fun s => F (s,1)
  let K : ℝ × ℝ → ℝ := fun w => reciprocalKernel p q w.1 w.2
  have hbranches' (x : ℝ) (hx : x ∈ S) :
      1-x*lo x ≠ 0 ∧ 1-x*hi x ≠ 0 ∧
      K (x,lo x) < deriv (deriv p) x/2 ∧ deriv (deriv p) x/2 < K (x,hi x) ∧
      fderiv ℝ (partialU K) (x,lo x) (0,1) ≠ 0 ∧
      fderiv ℝ (partialU K) (x,hi x) (0,1) ≠ 0 ∧
      (∀ w, contactQuadratic p x (K (x,lo x)) w ≤ F w ∧
        F w ≤ contactQuadratic p x (K (x,hi x)) w ∧
        (contactQuadratic p x (K (x,lo x)) w = F w ↔ w.2 = x*w.1 ∨ w.1 = lo x*w.2) ∧
        (contactQuadratic p x (K (x,hi x)) w = F w ↔ w.2 = x*w.1 ∨ w.1 = hi x*w.2)) :=
    hbranches x hx
  obtain ⟨hl,hh,hl',hh',_,_,_⟩ := hbranches' t ht
  have hne : lo t ≠ hi t := by
    intro he
    rw [he] at hl'
    exact (not_lt_of_ge hh'.le) hl'
  obtain ⟨δ,hδ,hsub,hsep⟩ := disjoint_partner_neighborhood hSo ht hloC hhiC hne hl hh
  let I : Set ℝ := ball t δ
  have htI : t ∈ I := mem_ball_self hδ
  let u₁ := hi t
  let u₂ := lo t
  have h₁ : 1-t*u₁ ≠ 0 := hh
  have h₂ : 1-t*u₂ ≠ 0 := hl
  have hdu : u₁-u₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hD : u₁*(1-t*u₂)-u₂*(1-t*u₁) ≠ 0 := by
    convert hdu using 1
    ring
  have hpull : (fun z : ℝ => t+z) ⁻¹' I ∈ 𝓝 (0 : ℝ) := by
    apply (isOpen_ball.preimage (continuous_const.add continuous_id)).mem_nhds
    simpa [I] using htI
  obtain ⟨b,hb,hsmall,hf₁,hf₂,hfne,hpencil⟩ :=
    select_thin_triangle_parameters hpull h₁ h₂ hD
  let a := thinA
  let B := thinB m t
  let c := thinC m t b
  let f₁ := foot b t u₁
  let f₂ := foot b t u₂
  have hf₁' : f₁ ∈ Ioo 0 1 := hf₁
  have hf₂' : f₂ ∈ Ioo 0 1 := hf₂
  have ha : hor a := rfl
  have hB : hor B := lift_hor _ _
  have hc : hor c := lift_hor _ _
  have hArea : minor (B-a) (c-a) = b := by
    change minor (old m t - 0) (thinC m t b - 0) = b
    simp only [sub_zero,thinC,lift_minor]
    ring
  have hBase : B-a = old m t := sub_zero _
  have hBase₀ : B-a ≠ 0 := hBase ▸ old_ne _ _
  have hc₁ : c ≠ a+f₁ • (B-a) := by
    intro he
    have H := apex_minor m t b f₁
    change minor (old m t) (c-(a+f₁ • (B-a))) = b at H
    simp [he,minor] at H
    exact hb.ne' H.symm
  have hc₂ : c ≠ a+f₂ • (B-a) := by
    intro he
    have H := apex_minor m t b f₂
    change minor (old m t) (c-(a+f₂ • (B-a))) = b at H
    simp [he,minor] at H
    exact hb.ne' H.symm
  let branch (k x : ℝ) := if 0 < k then hi x else lo x
  let P (k : ℝ) := signedProfile A 0 (k • vertical) 1
  have hP (k : ℝ) (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 (P k) v :=
    (profile_smooth hsm k hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hPD (k : ℝ) (v : Coord3) (hv : v ≠ 0) : DifferentiableAt ℝ (P k) v :=
    (hP k v hv).differentiableAt (by norm_num)
  have signed_pair (k : ℝ) (hk : k ≠ 0) (x : ℝ) (hx : x ∈ I) :
      Nonempty (FlatPair (P k) (old m x) (partner m (branch k x))) := by
    obtain ⟨h₀,h₁',h₂',h₃',h₄',h₅',h₆'⟩ := hbranches' x (hsub hx)
    by_cases hs : 0 < k
    · have H := pair_of_branch hhom hsm m x (hi x) 1 one_ne_zero h₁'
        F rfl p rfl q rfl K rfl h₅' (by linarith)
        (fun w => by simpa using (h₆' w).2.1)
        (fun w => (eq_comm.trans (h₆' w).2.2.2))
      have H' := H.mul (hP 1 _ (old_ne m x)) (hP 1 _ (partner_ne m (hi x))) hs
      have he : (fun v => k * P 1 v) = P k := by
        simpa only [mul_one] using (profile_factor A k 1).symm
      rw [he] at H'
      simpa only [branch,if_pos hs] using Nonempty.intro H'
    · have H := pair_of_branch hhom hsm m x (lo x) (-1) (by norm_num) h₀
        F rfl p rfl q rfl K rfl h₄' (by linarith)
        (fun w => by linarith [(h₆' w).1])
        (fun w => (eq_comm.trans (h₆' w).2.2.1))
      have H' := H.mul (hP (-1) _ (old_ne m x)) (hP (-1) _ (partner_ne m (lo x)))
        (k := -k) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hs) hk))
      have he : (fun v => -k * P (-1) v) = P k := by
        simpa only [neg_mul_neg, mul_one] using (profile_factor A (-k) (-1)).symm
      rw [he] at H'
      simpa only [branch,if_neg hs] using Nonempty.intro H'
  have old_sep (k : ℝ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
      minor (old m x) (partner m (branch k y)) ≠ 0 := by
    rw [old_partner_minor]
    by_cases hk : 0 < k
    · simpa only [branch,if_pos hk] using (hsep x hx y hy).2.2
    · simpa only [branch,if_neg hk] using (hsep x hx y hy).2.1
  have branch_inj (k : ℝ) : InjOn (branch k) I := by
    intro x hx y hy he
    by_cases hk : 0 < k
    · exact hhi (hsub hx) (hsub hy) (by simpa only [branch,if_pos hk] using he)
    · exact hlo (hsub hx) (hsub hy) (by simpa only [branch,if_neg hk] using he)
  have branch₁ : branch 1 t = u₁ := by norm_num [branch,u₁]
  have branch₂ : branch (-1) t = u₂ := by norm_num [branch,u₂]
  have old_branch₁ {x : ℝ} (hx : x ∈ I) : minor (old m x) (partner m u₁) ≠ 0 :=
    branch₁ ▸ old_sep 1 hx htI
  have old_branch₂ {x : ℝ} (hx : x ∈ I) : minor (old m x) (partner m u₂) ≠ 0 :=
    branch₂ ▸ old_sep (-1) hx htI
  have hFwd (k : ℝ) (hk : k ≠ 0) {s : ℝ}
      (hTouch : TouchingPair (P k) (B-a) (c-(a+s • (B-a)))) :
      s = foot b t (branch k t) := by
    obtain ⟨H⟩ := signed_pair k hk t htI
    have htrans := old_sep k htI htI
    rw [old_partner_minor] at htrans
    let Z := c-(a+s • (B-a))
    have hZ : hor Z := by simp [Z,hor,ha,hB,hc]
    have hbase : hor (old m t) := lift_hor _ _
    have hpartner : hor (partner m (branch k t)) := lift_hor _ _
    have hA : minor (old m t) Z ≠ 0 := (apex_minor m t b s) ▸ hb.ne'
    have hz := H.unique hbase hpartner hZ (old_sep k htI htI) hA
      (hPD k _ (old_ne _ _)) (hBase ▸ hTouch)
    rw [foot_minor m t b s _ htrans] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left htrans)
  have hForwardTest (k : ℝ) (hk : k ≠ 0) {s : ℝ}
      (hTouch : TouchingPair (flatProfile A a B c k) (c-(a+s • (B-a))) (B-a)) :
      s = foot b t (branch k t) := by
    let Z := c-(a+s • (B-a))
    have hZ : Z ≠ 0 := minor_ne_nonzero_right ((apex_minor m t b s) ▸ hb.ne')
    rw [flatProfile_eq A ha hB hc k,hArea] at hTouch
    exact hFwd k hk (touchingPair_swap (touch_of_positive_mul
      (hPD k _ hZ) (hPD k _ hBase₀) hb hTouch))
  let e := fiveFlatEndpoints a B c f₁ f₂
  let V (i : Fin 5) := (e i).2-(e i).1
  let T (i : Fin 5) := (![t,t+2*b,t-2*b,0,0] : Fin 5 → ℝ) i
  let R (i : Fin 5) := (![1,1/2,-1/2,0,0] : Fin 5 → ℝ) i
  have hE (i : Fin 5) : hor (e i).1 ∧ hor (e i).2 := arc_endpoints_horizontal m t b f₁ f₂ i
  have hV (i : Fin 5) : hor (V i) := by simp [V,hor,(hE i).1,(hE i).2]
  have hOld {i : Fin 5} (hi : i.val < 3) :
      T i ∈ I ∧ V i = R i • old m (T i) ∧ R i ≠ 0 :=
    ⟨old_slope_mem t b hb hsmall hi,old_arc_data m t b u₁ u₂ h₁ h₂ i hi⟩
  have hV₁ : V 3 = (b/(1-t*u₁)) • partner m u₁ := arc_formula m t b u₁ u₂ h₁ h₂ 3
  have hV₂ : V 4 = (b/(1-t*u₂)) • partner m u₂ := arc_formula m t b u₁ u₂ h₁ h₂ 4
  have hVnz (i : Fin 5) : V i ≠ 0 := by
    by_cases hi : i.val < 3
    · obtain ⟨_,h,r⟩ := hOld hi
      rw [h]
      exact smul_ne_zero r (old_ne _ _)
    · have H : i = 3 ∨ i = 4 := by omega
      rcases H with rfl|rfl
      · rw [hV₁]
        exact smul_ne_zero (div_ne_zero hb.ne' h₁) (partner_ne _ _)
      · rw [hV₂]
        exact smul_ne_zero (div_ne_zero hb.ne' h₂) (partner_ne _ _)
  have hInd (i j : Fin 5) (hne : i ≠ j) : minor (V i) (V j) ≠ 0 := by
    have hOldNew {i : Fin 5} (hi : i.val < 3) :
        minor (V i) (V 3) ≠ 0 ∧ minor (V i) (V 4) ≠ 0 := by
      obtain ⟨hT,he,hr⟩ := hOld hi
      rw [he,hV₁,hV₂,minor_smul_left,minor_smul_left,minor_smul_right,minor_smul_right]
      exact ⟨mul_ne_zero hr (mul_ne_zero (div_ne_zero hb.ne' h₁) (old_branch₁ hT)),
        mul_ne_zero hr (mul_ne_zero (div_ne_zero hb.ne' h₂) (old_branch₂ hT))⟩
    have hPN : minor (V 3) (V 4) ≠ 0 := by
      rw [hV₁,hV₂,minor_smul_left,minor_smul_right,partner_minor]
      exact mul_ne_zero (div_ne_zero hb.ne' h₁) (mul_ne_zero (div_ne_zero hb.ne' h₂) hdu)
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · obtain ⟨_,he,hr⟩ := hOld hi
      obtain ⟨_,hf,hs⟩ := hOld hj
      rw [he,hf,minor_smul_left,minor_smul_right,old_minor]
      exact mul_ne_zero hr (mul_ne_zero hs (sub_ne_zero.mpr (old_slope_inj t b hb hi hj hne).symm))
    · have H : j = 3 ∨ j = 4 := by omega
      rcases H with rfl|rfl
      · exact (hOldNew hi).1
      · exact (hOldNew hi).2
    · have H : i = 3 ∨ i = 4 := by omega
      rw [minor_swap]
      apply neg_ne_zero.mpr
      rcases H with rfl|rfl
      · exact (hOldNew hj).1
      · exact (hOldNew hj).2
    · have H : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by omega
      rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hPN
      · rw [minor_swap]
        exact neg_ne_zero.mpr hPN


  let Tested (k : ℝ) (i : Fin 5) := fiveLimitTest A a B c f₁ f₂ i (k • vertical)
  have candidate₁_sign (k : ℝ) (hk : k ≠ 0) (h : Tested k 3) : 0 < k := by
    by_cases hs : 0 < k
    · exact hs
    · have H := hFwd k hk (s := f₁) h
      have H' : f₁ = f₂ := by simpa only [branch,if_neg hs,u₂] using H
      exact (hfne H').elim
  have candidate₂_sign (k : ℝ) (hk : k ≠ 0) (h : Tested k 4) : ¬ 0 < k := by
    intro hs
    have H := hFwd k hk (s := f₂) h
    have H' : f₂ = f₁ := by simpa only [branch,if_pos hs,u₁] using H
    exact hfne H'.symm
  let mate (k : ℝ) (i : Fin 5) :=
    if i.val < 3 then partner m (branch k (T i)) else old m t
  have hMateH (k : ℝ) (i : Fin 5) : hor (mate k i) := by
    by_cases hi : i.val < 3
    · simpa [mate,hi] using lift_hor m (branch k (T i),1)
    · simpa [mate,hi] using lift_hor m (1,t)
  have hMate (k : ℝ) (hk : k ≠ 0) (i : Fin 5) (htest : Tested k i) :
      minor (V i) (mate k i) ≠ 0 ∧ Nonempty (FlatPair (P k) (V i) (mate k i)) := by
    by_cases hi : i.val < 3
    · obtain ⟨hT,he,hr⟩ := hOld hi
      obtain ⟨H⟩ := signed_pair k hk (T i) hT
      rw [he,show mate k i = partner m (branch k (T i)) by simp [mate,hi]]
      refine ⟨by rw [minor_smul_left]; exact mul_ne_zero hr (old_sep k hT hT),?_⟩
      refine ⟨?_⟩
      simpa only [one_smul] using
        H.rescale (profile_hom hhom k) (hP k _ (old_ne _ _))
          (hP k _ (partner_ne _ _)) hr (s := (1 : ℝ)) one_ne_zero
    · have H : i = 3 ∨ i = 4 := by omega
      obtain ⟨G⟩ := signed_pair k hk t htI
      rcases H with rfl|rfl
      · have hk' := candidate₁_sign k hk htest
        have hEq : branch k t = u₁ := if_pos hk'
        have hM : mate k 3 = old m t := if_neg (by decide)
        rw [hEq] at G
        rw [hV₁,hM,minor_smul_left,minor_swap (partner m u₁)]
        refine ⟨mul_ne_zero (div_ne_zero hb.ne' h₁) (neg_ne_zero.mpr (old_branch₁ htI)),?_⟩
        refine ⟨?_⟩
        simpa only [one_smul] using
          G.swap.rescale (profile_hom hhom k) (hP k _ (partner_ne _ _))
            (hP k _ (old_ne _ _)) (div_ne_zero hb.ne' h₁) (s := (1 : ℝ)) one_ne_zero
      · have hk' := candidate₂_sign k hk htest
        have hEq : branch k t = u₂ := if_neg hk'
        have hM : mate k 4 = old m t := if_neg (by decide)
        rw [hEq] at G
        rw [hV₂,hM,minor_smul_left,minor_swap (partner m u₂)]
        refine ⟨mul_ne_zero (div_ne_zero hb.ne' h₂) (neg_ne_zero.mpr (old_branch₂ htI)),?_⟩
        refine ⟨?_⟩
        simpa only [one_smul] using
          G.swap.rescale (profile_hom hhom k) (hP k _ (partner_ne _ _))
            (hP k _ (old_ne _ _)) (div_ne_zero hb.ne' h₂) (s := (1 : ℝ)) one_ne_zero
  have mate_distinct (k : ℝ) (hk : k ≠ 0) (i j : Fin 5) (hne : i ≠ j)
      (hTi : Tested k i) (hTj : Tested k j) : minor (mate k i) (mate k j) ≠ 0 := by
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · have hT := old_slope_inj t b hb hi hj hne
      have he : branch k (T i) ≠ branch k (T j) :=
        fun he => hT (branch_inj k (hOld hi).1 (hOld hj).1 he)
      simpa only [mate,if_pos hi,if_pos hj,partner_minor,sub_ne_zero] using he
    · simpa only [mate,if_pos hi,if_neg hj,minor_swap (partner m (branch k (T i))),neg_ne_zero]
        using old_sep k htI (hOld hi).1
    · simpa only [mate,if_neg hi,if_pos hj] using old_sep k htI (hOld hj).1
    · have H : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by omega
      rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (candidate₂_sign k hk hTj (candidate₁_sign k hk hTi)).elim
      · exact (candidate₂_sign k hk hTi (candidate₁_sign k hk hTj)).elim
  have hGap (i j : Fin 5) (hn : i ≠ j) (k : ℝ) (hk : k ≠ 0)
      (hTi : Tested k i) (_ : Tested k j) : DiagonalGap A (k • vertical) (V i) (V j) := by
    obtain ⟨hd,⟨G⟩⟩ := hMate k hk i hTi
    exact G.diagonal hhom hsm (hV i) (hMateH k i) (hV j) (hVnz i) (hInd i j hn) hd
  have hInt (i j : Fin 5) (hn : i ≠ j) (k : ℝ) (hk : k ≠ 0)
      (hTi : Tested k i) (hTj : Tested k j) (U : Coord3) (hU : U ≠ 0) (hUH : hor U)
      (hi : ∀ r : ℝ, U ≠ r • V i) (hj : ∀ r : ℝ, U ≠ r • V j)
      (hUi : TouchingPair (P k) (V i) U) (hUj : TouchingPair (P k) (V j) U) : False := by
    have hni : minor (V i) U ≠ 0 := fun hz => by
      obtain ⟨r,hr⟩ := hor_smul_of_minor_zero (hV i) hUH (hVnz i) hz
      exact hi r hr
    have hnj : minor (V j) U ≠ 0 := fun hz => by
      obtain ⟨r,hr⟩ := hor_smul_of_minor_zero (hV j) hUH (hVnz j) hz
      exact hj r hr
    obtain ⟨hDi,⟨G⟩⟩ := hMate k hk i hTi
    obtain ⟨hDj,⟨H⟩⟩ := hMate k hk j hTj
    have hMi := G.unique (hV i) (hMateH k i) hUH hDi hni (hPD k _ (hVnz i)) hUi
    have hMj := H.unique (hV j) (hMateH k j) hUH hDj hnj (hPD k _ (hVnz j)) hUj
    exact mate_distinct k hk i j hn hTi hTj
      (minor_common_line (hMateH k i) (hMateH k j) hUH hU hMi hMj)
  have hContact (k u : ℝ) (hk : k ≠ 0) (hu : branch k t = u) :
      Nonempty (FlatPair (P k)
        (c-(a+foot b t u • (B-a))) (B-a)) := by
    obtain ⟨G⟩ := signed_pair k hk t htI
    have hd := old_sep k htI htI
    rw [hu] at G hd
    rw [old_partner_minor] at hd
    rw [apex_foot m t b u hd,hBase]
    refine ⟨?_⟩
    simpa only [one_smul] using
      G.swap.rescale (profile_hom hhom k) (hP k _ (partner_ne _ _)) (hP k _ (old_ne _ _))
        (div_ne_zero hb.ne' hd) (s := (1 : ℝ)) one_ne_zero
  have hSimpleForward (k u : ℝ) (hk : k ≠ 0) (hu : branch k t = u) :
      SimpleFlatFoot (flatProfile A a B c k) (c-(a+foot b t u • (B-a))) (B-a) := by
    obtain ⟨G⟩ := hContact k u hk hu
    let W := c-(a+foot b t u • (B-a))
    have hD : minor W (B-a) ≠ 0 := by
      rw [minor_swap W,hBase,apex_minor]
      exact neg_ne_zero.mpr hb.ne'
    have hw := hP k W (minor_ne_nonzero_left hD)
    have hv := hPD k (B-a) hBase₀
    have H := G.simple (by simp [W,hor,ha,hB,hc]) (by simp [hor,ha,hB]) hBase₀ hD hw hv
    rw [flatProfile_eq A ha hB hc k,hArea]
    exact simpleFlatFoot_mul hw hv H hb.ne'
  let Vtx (d : Fin 2) := (![a,B] : Fin 2 → Coord3) d
  let opp (d : Fin 2) : Fin 5 := if d = 0 then 2 else 1
  have hX (d : Fin 2) : hor (Vtx d) := by fin_cases d <;> assumption
  have opposite_data (d : Fin 2) (s : ℝ) (hs : s ∈ J) :
      let ρ := (![s/2-1,1-s/2] : Fin 2 → ℝ) d
      let τ := (![t+s*b/(1-s/2),t+s*b/(-1+s/2)] : Fin 2 → ℝ) d
      ρ ≠ 0 ∧ τ ∈ I ∧ (opp d).val < 3 ∧
      Vtx d-((e (opp d)).1+s • V (opp d)) = ρ • old m τ ∧
      minor (V (opp d)) (Vtx d-(e (opp d)).1) ≠ 0 := by
    have H := opposite_pencils m t b d hs
    have hp := hpencil s hs
    fin_cases d
    · exact ⟨H.1,hp.1,by decide,H.2.1,by
        change minor (c-B) (a-B) ≠ 0
        have he : minor (c-B) (a-B) = b := H.2.2
        rw [he]
        exact hb.ne'⟩
    · exact ⟨H.1,hp.2,by decide,H.2.1,by
        change minor (c-a) (B-a) ≠ 0
        have he : minor (c-a) (B-a) = -b := H.2.2
        rw [he]
        exact neg_ne_zero.mpr hb.ne'⟩
  have reversed_data (d : Fin 2) (s : ℝ) {i : Fin 5} (hi : i = 3 ∨ i = 4) :
      minor (V i) (Vtx d-(e i).1) ≠ 0 ∧
        minor (old m t) (Vtx d-((e i).1+s • V i)) = -s*b := by
    have H (f : ℝ) (hf : f ∈ Ioo 0 1) : b * (f - (![0,1] : Fin 2 → ℝ) d) ≠ 0 := by
      apply mul_ne_zero hb.ne'
      fin_cases d
      · exact sub_ne_zero.mpr hf.1.ne'
      · exact sub_ne_zero.mpr hf.2.ne
    rcases hi with rfl|rfl
    · have h := reverse_pencil m t b f₁ d s
      have he : minor (V 3) (Vtx d-(e 3).1) = b*(f₁-(![0,1] : Fin 2 → ℝ) d) := h.1
      exact ⟨by rw [he]; exact H f₁ hf₁',h.2⟩
    · have h := reverse_pencil m t b f₂ d s
      have he : minor (V 4) (Vtx d-(e 4).1) = b*(f₂-(![0,1] : Fin 2 → ℝ) d) := h.1
      exact ⟨by rw [he]; exact H f₂ hf₂',h.2⟩
  have hVertexDet (d : Fin 2) (i : Fin 5) (hi : i = opp d ∨ i = 3 ∨ i = 4) :
      minor (V i) (Vtx d-(e i).1) ≠ 0 := by
    rcases hi with rfl|hi
    · exact (opposite_data d 0 (by norm_num)).2.2.2.2
    · exact (reversed_data d 0 hi).1
  have hVertexSimple (d : Fin 2) (i : Fin 5) (hi : i = 3 ∨ i = 4) :
      SimpleFlatFoot (flatProfile A (e i).1 (e i).2 (Vtx d) 1) (Vtx d-(e i).1) (V i) := by
    have hD := hVertexDet d i (Or.inr hi)
    let U := Vtx d-(e i).1
    have hUh : hor U := by simp [U,hor,hX d,(hE i).1]
    have hU₀ : U ≠ 0 := minor_ne_nonzero_right hD
    have hUV : minor U (V i) ≠ 0 := by rw [minor_swap]; exact neg_ne_zero.mpr hD
    have hScale {k : ℝ} (hk : k ≠ 0) (G : FlatPair (P k) U (V i)) :
        SimpleFlatFoot (flatProfile A (e i).1 (e i).2 (Vtx d) 1) U (V i) := by
      have hS := G.simple hUh (hV i) (hVnz i) hUV (hP k U hU₀) (hPD k _ (hVnz i))
      have he : flatProfile A (e i).1 (e i).2 (Vtx d) 1 =
          fun z => (minor (V i) U / k) * P k z := by
        rw [flatProfile_eq A (hE i).1 (hE i).2 (hX d) 1]
        funext z
        simp only [P,signedProfile,smul_apply,smul_eq_mul]
        field_simp
        ring
      rw [he]
      exact simpleFlatFoot_mul (hP k U hU₀) (hPD k _ (hVnz i)) hS (div_ne_zero hD hk)
    have hR {k : ℝ} (hk : k ≠ 0) (hT : Tested k i) : SimpleFlatFoot
        (flatProfile A (e i).1 (e i).2 (Vtx d) 1) U (V i) := by
      obtain ⟨_,⟨G⟩⟩ := hMate k hk i hT
      have hdet : minor (old m t) U = 0 := by
        simpa only [zero_smul,add_zero,neg_zero,zero_mul] using (reversed_data d 0 hi).2
      obtain ⟨r,hr⟩ := hor_smul_of_minor_zero (lift_hor _ _) hUh (old_ne m t) hdet
      have hr₀ : r ≠ 0 := fun he => hU₀ (by rw [hr,he,zero_smul])
      have hM : mate k i = old m t := by
        rcases hi with rfl|rfl <;> rfl
      rw [hM] at G
      have H := G.swap.rescale (profile_hom hhom k) (hP k _ (old_ne _ _))
        (hP k _ (hVnz i)) hr₀ (s := (1 : ℝ)) one_ne_zero
      rw [← hr,one_smul] at H
      exact hScale hk H
    rcases hi with rfl|rfl
    · apply hR (k := 1) one_ne_zero
      obtain ⟨G⟩ := hContact 1 u₁ one_ne_zero branch₁
      exact touchingPair_swap (G.toTouch (by simp [hor,ha,hB,hc]) (by simp [hor,ha,hB])
        (hPD 1 _ (sub_ne_zero.mpr hc₁)) (hPD 1 _ hBase₀))
    · apply hR (k := -1) (by norm_num)
      obtain ⟨G⟩ := hContact (-1) u₂ (by norm_num) branch₂
      exact touchingPair_swap (G.toTouch (by simp [hor,ha,hB,hc]) (by simp [hor,ha,hB])
        (hPD (-1) _ (sub_ne_zero.mpr hc₂)) (hPD (-1) _ hBase₀))
  have hVertexFlat (d : Fin 2) (i : Fin 5) (hi : i = opp d ∨ i = 3 ∨ i = 4)
      (s : ℝ) (hs : s ∈ J) (k : ℝ) (hk : k ≠ 0) (hT : Tested k i)
      (hTouch : TouchingPair (P k) (V i) (Vtx d-((e i).1+s • V i))) :
      if i = 3 ∨ i = 4 then s = 0 else False := by
    let U := Vtx d-((e i).1+s • V i)
    have hUh : hor U := by simp [U,hor,hX d,(hE i).1,hV i]
    have hD : minor (V i) U ≠ 0 := by
      rw [show minor (V i) U = minor (V i) (Vtx d-(e i).1) from
        moving_pencil_minor (Vtx d) (e i).1 (V i) s]
      exact hVertexDet d i hi
    obtain ⟨hVM,⟨G⟩⟩ := hMate k hk i hT
    have huni := G.unique (hV i) (hMateH k i) hUh hVM hD (hPD k _ (hVnz i)) hTouch
    rcases hi with rfl|hr
    · have hn : ¬ (opp d = 3 ∨ opp d = 4) := by fin_cases d <;> decide
      rw [if_neg hn]
      obtain ⟨hρ,hτ,hI,hEq,_⟩ := opposite_data d s hs
      have hm : mate k (opp d) = partner m (branch k (T (opp d))) := if_pos hI
      rw [hm,show U = _ from hEq,minor_smul_right,minor_swap (partner m _)] at huni
      exact (mul_ne_zero hρ (neg_ne_zero.mpr (old_sep k hτ (hOld hI).1))) huni
    · rw [if_pos hr]
      have hm : mate k i = old m t := by rcases hr with rfl|rfl <;> rfl
      have he : minor (old m t) U = -s*b := (reversed_data d s hr).2
      rw [hm,he,neg_mul,neg_eq_zero,mul_eq_zero] at huni
      exact huni.resolve_right hb.ne'
  have hArea₀ : minor (B-a) (c-a) ≠ 0 := by rw [hArea]; exact hb.ne'
  refine ⟨B,c,hB,hc,?_,f₁,f₂,hf₁',hf₂',hfne,?_⟩
  · simpa [a,thinA] using hArea₀
  · exact selected_flat_contacts_give_supported_hulls hhom hsm a B c ha hB hc
      hArea₀ hf₁' hf₂' hfne hc₁ hc₂
      (hSimpleForward 1 u₁ one_ne_zero branch₁)
      (hSimpleForward (-1) u₂ (by norm_num) branch₂)
      (fun s _ H => by simpa only [branch₁] using hForwardTest 1 one_ne_zero H)
      (fun s _ H => by simpa only [branch₂] using hForwardTest (-1) (by norm_num) H)
      hInd hGap hInt hVertexDet hVertexSimple hVertexFlat

/-- A nonquadratic transverse profile gives one anchored triangle shape
whose actual ordinary short-spray hull is nonclosed at every sufficiently
small positive scale. -/
theorem nonquadratic_profile_five_arc_hull {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsm : SmoothOffRest A)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ,
      horizontalSprayProfile A w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    ∃ b c : Coord3, b 2 = 0 ∧ c 2 = 0 ∧ minor b c ≠ 0 ∧
      ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ), ∃ r₀ > 0,
        ∀ r ∈ Ioo (0 : ℝ) r₀,
          let H := hull (interpolation g) (fiveVertices 0 b c r)
          let K := arcUnion g r (fiveArcEndpoints g 0 b c f₁ f₂ r)
          IsCompact (closure H) ∧ ¬ IsClosed H ∧
            ∃ q ∈ closure H, HasSupport (closure H) q ∧ q ∉ K ∧ q ∉ H := by
  obtain ⟨b,c,hb,hc,hd,_,_,_,_,_,g,f₁,f₂,_,_,r₀,hr₀,h⟩ :=
    nonquadratic_profile_supported_five_arc_hull hhom hsm hnq
  refine ⟨b,c,hb,hc,hd,g,f₁,f₂,r₀,hr₀,fun r hr => ?_⟩
  have hH := (h r hr).2.2.2
  exact ⟨hH.compact,hH.nonclosed,hH.omitted⟩

#print axioms nonquadratic_profile_supported_five_arc_hull
#print axioms nonquadratic_profile_five_arc_hull

end
end KKM.SprayFiveArcTriangle

