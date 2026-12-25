import FinslerAbsolutelyContinuous
import CoupledQuarticRegularity

/-! Energy estimates for a smooth strongly convex reversible Finsler metric. -/

open Filter Set Metric ContinuousLinearMap MeasureTheory
open scoped Topology ContDiff NNReal

namespace KKM.FinslerEnergyComparison

open KKM.FinslerAction
open KKM.QuarticFinslerThickness (Time t₀ t₁ time time_eq)
open KKM.CoupledQuarticSpray (homogeneous_fderiv_velocity homogeneous_fderiv₂_velocity
  velocityDilation)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Energy (E : Type*) := E → E → ℝ

def onPhase (L : Energy E) (z : E × E) : ℝ := L z.1 z.2

def D (L : Energy E) (x v : E) : (E × E) →L[ℝ] ℝ := fderiv ℝ (onPhase L) (x,v)

def H (L : Energy E) (x v : E) : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (onPhase L)) (x,v)

/-- Coordinate data for the half squared Finsler norm. Smoothness and
positive definiteness of the fundamental tensor are required on the slit domain. -/
structure FinslerEnergy (L : Energy E) (U : Set E) : Prop where
  continuous : Continuous (onPhase L)
  homogeneous : ∀ x v (s : ℝ), L x (s • v) = s^2 * L x v
  smooth : ∀ x ∈ U, ∀ v ≠ (0 : E), ContDiffAt ℝ ∞ (onPhase L) (x,v)
  strong : ∀ x ∈ U, ∀ v ≠ (0 : E), ∀ w ≠ (0 : E), 0 < H L x v (0,w) (0,w)

theorem FinslerEnergy.at_rest {L : Energy E} {U : Set E} (hL : FinslerEnergy L U) (x : E) :
    L x 0 = 0 := by simpa using hL.homogeneous x 0 0

theorem H_smooth {L : Energy E} {U : Set E} (hL : FinslerEnergy L U)
    {x v : E} (hx : x ∈ U) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : E × E => H L z.1 z.2) (x,v) :=
  ((hL.smooth x hx v hv).fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).fderiv_right
    (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))

theorem H_scale {L : Energy E} {U : Set E} (hL : FinslerEnergy L U)
    {x v : E} (hx : x ∈ U) (hv : v ≠ 0) {s : ℝ} (hs : s ≠ 0)
    (j k : E × E) :
    H L x (s • v) j k = s^2 * H L x v (velocityDilation s⁻¹ j) (velocityDilation s⁻¹ k) := by
  have he := homogeneous_fderiv₂_velocity
    (f := onPhase L) (fun x v s => hL.homogeneous x v s) hs
    ((hL.smooth x hx v hv).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  exact congrArg (fun B : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ => B j k) he

theorem D_scale {L : Energy E} {U : Set E} (hL : FinslerEnergy L U)
    {x v : E} (hx : x ∈ U) (hv : v ≠ 0) {s : ℝ} (hs : s ≠ 0) (j : E × E) :
    D L x (s • v) j = s^2 * D L x v (velocityDilation s⁻¹ j) := by
  have he := homogeneous_fderiv_velocity
    (f := onPhase L) (fun x v s => hL.homogeneous x v s) hs
    (hL.smooth x hx v hv |>.differentiableAt (by simp))
  exact congrArg (fun B : (E × E) →L[ℝ] ℝ => B j) he

private def unitVelocity (v : E) : E := ‖v‖⁻¹ • v

private theorem unitVelocity_mem {v : E} (hv : v ≠ 0) : unitVelocity v ∈ sphere (0 : E) 1 := by
  have h := norm_pos_iff.mpr hv
  rw [mem_sphere, dist_zero_right, unitVelocity, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

private theorem unitVelocity_scale {v : E} (hv : v ≠ 0) : ‖v‖ • unitVelocity v = v := by
  simp [unitVelocity, smul_smul, norm_ne_zero_iff.mpr hv]

omit [NormedSpace ℝ E] in
private theorem nonzero_of_sphere {v : E} (hv : v ∈ sphere (0 : E) 1) : v ≠ 0 := by
  rintro rfl
  simp at hv

section Compact

variable [ProperSpace E] {L : Energy E} {U : Set E}

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem compact_lower {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {p : E} {f : E × Y → ℝ}
    (hc : ∀ y ∈ K, ContinuousAt f (p,y)) (hp : ∀ y ∈ K, 0 < f (p,y)) :
    ∃ m > 0, ∀ᶠ x in 𝓝 p, ∀ y ∈ K, m ≤ f (x,y) := by
  have hcont : ContinuousOn (fun y => f (p,y)) K := fun y hy =>
    ((hc y hy).comp (x := y) (f := fun z => (p,z)) (by fun_prop)).continuousWithinAt
  obtain ⟨m,hm,hmin⟩ := hK.exists_forall_le' hcont hp
  refine ⟨m/2,half_pos hm,?_⟩
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have H : ∀ᶠ z in 𝓝 (p,y), m/2 < f z := (hc y hy).tendsto (Ioi_mem_nhds ((half_lt_self hm).trans_le (hmin y hy)))
  exact H.mono fun _ h => h.le

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem compact_upper {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {p : E} {f : E × Y → ℝ}
    (hc : ∀ y ∈ K, ContinuousAt f (p,y)) :
    ∃ C > 0, ∀ᶠ x in 𝓝 p, ∀ y ∈ K, f (x,y) ≤ C := by
  have hcont : ContinuousOn (fun y => f (p,y)) K := fun y hy =>
    ((hc y hy).comp (x := y) (f := fun z => (p,z)) (by fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
  let C := max 1 M + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_left 1 M]
  refine ⟨C,hC,?_⟩
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have he : f (p,y) < C := (hM (mem_image_of_mem _ hy)).trans_lt
    (by dsimp [C]; linarith [le_max_right 1 M])
  have H : ∀ᶠ z in 𝓝 (p,y), f z < C := (hc y hy).tendsto (Iio_mem_nhds he)
  exact H.mono fun _ h => h.le

set_option maxHeartbeats 1500000 in
private theorem unit_bounds (hL : FinslerEnergy L U) {p : E} (hp : p ∈ U) :
    ∃ m > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0 : E) 1,
        ‖H L x v‖ ≤ C ∧ ‖D L x v‖ ≤ C ∧ |L x v| ≤ C ∧
        ∀ w ∈ sphere (0 : E) 1, m ≤ H L x v (0,w) (0,w) := by
  let S := sphere (0 : E) 1
  have hs : IsCompact S := isCompact_sphere _ _
  let f (z : E × (E × E)) := H L z.1 z.2.1 (0,z.2.2) (0,z.2.2)
  let b (z : E × E) := ‖H L z.1 z.2‖ + ‖D L z.1 z.2‖ + |L z.1 z.2|
  have hf₀ (v : E) (hv : v ∈ S) : ContinuousAt (fun z : E × E => H L z.1 z.2) (p,v) :=
    (H_smooth hL hp (nonzero_of_sphere hv)).continuousAt
  have hf (z : E × E) (hz : z ∈ S ×ˢ S) : ContinuousAt f (p,z) := by
    have h := (hf₀ z.1 hz.1).comp (x := (p,z)) (f := fun y : E × (E × E) => (y.1,y.2.1))
      (by fun_prop)
    have hj : ContinuousAt (fun y : E × (E × E) => ((0 : E),y.2.2)) (p,z) := by fun_prop
    have H₁ : ContinuousAt (fun y : E × (E × E) => H L y.1 y.2.1 (0,y.2.2)) (p,z) :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (x := (p,z)) (h.prodMk hj)
    exact isBoundedBilinearMap_apply.continuous.continuousAt.comp (x := (p,z)) (H₁.prodMk hj)
  have hb (v : E) (hv : v ∈ S) : ContinuousAt b (p,v) := by
    have hD : ContinuousAt (fun z : E × E => D L z.1 z.2) (p,v) :=
      ((hL.smooth p hp v (nonzero_of_sphere hv)).fderiv_right
        (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
    have hl : ContinuousAt (fun z : E × E => |L z.1 z.2|) (p,v) :=
      (hL.continuous.continuousAt (x := (p,v))).abs
    have h₁ : ContinuousAt (fun z : E × E => ‖H L z.1 z.2‖) (p,v) :=
      (@continuous_norm ((E × E) →L[ℝ] (E × E) →L[ℝ] ℝ) inferInstance).continuousAt.comp
        (x := (p,v)) (hf₀ v hv)
    have h₂ : ContinuousAt (fun z : E × E => ‖D L z.1 z.2‖) (p,v) :=
      (@continuous_norm ((E × E) →L[ℝ] ℝ) inferInstance).continuousAt.comp
        (x := (p,v)) hD
    exact (h₁.add h₂).add hl
  obtain ⟨m,hm,hmin⟩ := compact_lower (hs.prod hs) hf (fun z hz =>
    hL.strong p hp z.1 (nonzero_of_sphere hz.1) z.2 (nonzero_of_sphere hz.2))
  obtain ⟨C,hC,hmax⟩ := compact_upper hs hb
  refine ⟨m,hm,C,hC,?_⟩
  filter_upwards [hmin,hmax] with x hx hx'
  intro v hv
  have h := hx' v hv
  dsimp [b] at h
  exact ⟨by linarith [norm_nonneg (D L x v),abs_nonneg (L x v)],
    by linarith [norm_nonneg (H L x v),abs_nonneg (L x v)],
    by linarith [norm_nonneg (H L x v),norm_nonneg (D L x v)],
    fun w hw => hx (v,w) ⟨hv,hw⟩⟩

end Compact

/-- Bounds extracted from the fundamental tensor on the unit spheres. -/
structure EnergyBounds (L : Energy E) (B : Set E) (m C : ℝ) : Prop where
  value : ∀ x ∈ B, ∀ v, |L x v| ≤ C * ‖v‖^2
  momentum : ∀ x ∈ B, ∀ v ≠ (0 : E), ∀ k, |D L x v (0,k)| ≤ C * ‖v‖ * ‖k‖
  vv : ∀ x ∈ B, ∀ v ≠ (0 : E), ∀ k, m * ‖k‖^2 ≤ H L x v (0,k) (0,k)
  xv : ∀ x ∈ B, ∀ v ≠ (0 : E), ∀ j k,
    |H L x v (j,0) (0,k)| ≤ C * ‖v‖ * ‖j‖ * ‖k‖
  xx : ∀ x ∈ B, ∀ v ≠ (0 : E), ∀ j,
    |H L x v (j,0) (j,0)| ≤ C * ‖v‖^2 * ‖j‖^2

section Bounds

variable [ProperSpace E] {L : Energy E} {U : Set E}

theorem exists_energyBounds (hU : IsOpen U) (hL : FinslerEnergy L U) {p : E} (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ∃ m > (0 : ℝ), ∃ C > (0 : ℝ), ball p r ⊆ U ∧
      EnergyBounds L (ball p r) m C := by
  obtain ⟨m,hm,C,hC,hB⟩ := unit_bounds hL hp
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ x in 𝓝 p, x ∈ U from hU.mem_nhds hp).and hB)
  have normPairX (j : E) : ‖(j,(0 : E))‖ = ‖j‖ := by simp [Prod.norm_def]
  have normPairV (k : E) : ‖((0 : E),k)‖ = ‖k‖ := by simp [Prod.norm_def]
  refine ⟨r,hr,m,hm,C,hC,fun x hx => (hrB hx).1,?_⟩
  have scaleX (s : ℝ) (j : E) : velocityDilation s (j,(0 : E)) = (j,0) := by simp
  have scaleV (s : ℝ) (k : E) : velocityDilation s ((0 : E),k) = s • ((0 : E),k) := by simp
  have hn (v : E) (hv : v ≠ 0) : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hN (x : E) (hx : x ∈ ball p r) (v : E) (hv : v ≠ 0) :=
    (hrB hx).2 (unitVelocity v) (unitVelocity_mem hv)
  have hV (x : E) (hx : x ∈ ball p r) (v : E) (hv : v ≠ 0) (k : E) :
      H L x v (0,k) (0,k) = H L x (unitVelocity v) (0,k) (0,k) := by
    have h := H_scale hL (hrB hx).1 (nonzero_of_sphere (unitVelocity_mem hv)) (hn v hv)
      ((0 : E),k) (0,k)
    rw [unitVelocity_scale hv] at h
    simp only [scaleV, map_smul, smul_apply, smul_eq_mul] at h
    have he : ‖v‖^2 * (‖v‖⁻¹ * (‖v‖⁻¹ * H L x (unitVelocity v) (0,k) (0,k))) =
        H L x (unitVelocity v) (0,k) (0,k) := by field_simp; ring
    exact h.trans he
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx v
    by_cases hv : v = 0
    · simp [hv,hL.at_rest]
    have he := hL.homogeneous x (unitVelocity v) ‖v‖
    rw [unitVelocity_scale hv] at he
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hN x hx v hv).2.2.1 (sq_nonneg _)
  · intro x hx v hv k
    have h := D_scale hL (hrB hx).1 (nonzero_of_sphere (unitVelocity_mem hv)) (hn v hv)
      ((0 : E),k)
    rw [unitVelocity_scale hv,scaleV,map_smul,smul_eq_mul] at h
    have he : D L x v (0,k) = ‖v‖ * D L x (unitVelocity v) (0,k) := by
      rw [h]
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (norm_nonneg v),mul_assoc,mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
    simpa only [← Real.norm_eq_abs,normPairV] using
      ((D L x (unitVelocity v)).le_opNorm (0,k)).trans
        (mul_le_mul_of_nonneg_right (hN x hx v hv).2.1 (norm_nonneg _))
  · intro x hx v hv k
    rw [hV x hx v hv k]
    by_cases hk : k = 0
    · simp [hk]
    have he : (0,k) = ‖k‖ • ((0 : E),unitVelocity k) := by simp [unitVelocity_scale hk]
    rw [he]
    simp only [map_smul,smul_apply,smul_eq_mul]
    have hb := mul_le_mul_of_nonneg_right
      ((hN x hx v hv).2.2.2 (unitVelocity k) (unitVelocity_mem hk)) (sq_nonneg ‖k‖)
    convert hb using 1
    ring
  · intro x hx v hv j k
    have h := H_scale hL (hrB hx).1 (nonzero_of_sphere (unitVelocity_mem hv)) (hn v hv) (j,0) (0,k)
    rw [unitVelocity_scale hv,scaleX,scaleV,map_smul,smul_eq_mul] at h
    have he : H L x v (j,0) (0,k) = ‖v‖ * H L x (unitVelocity v) (j,0) (0,k) := by
      rw [h]
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (norm_nonneg v)]
    have H₀ := ((H L x (unitVelocity v) (j,0)).le_opNorm (0,k)).trans
      (mul_le_mul_of_nonneg_right (((H L x (unitVelocity v)).le_opNorm (j,0)).trans
        (mul_le_mul_of_nonneg_right (hN x hx v hv).1 (norm_nonneg _))) (norm_nonneg _))
    rw [normPairX,normPairV,Real.norm_eq_abs] at H₀
    convert mul_le_mul_of_nonneg_left H₀ (norm_nonneg v) using 1; ring
  · intro x hx v hv j
    have h := H_scale hL (hrB hx).1 (nonzero_of_sphere (unitVelocity_mem hv)) (hn v hv) (j,0) (j,0)
    rw [unitVelocity_scale hv] at h
    simp only [scaleX] at h
    rw [h]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have H₀ := ((H L x (unitVelocity v) (j,0)).le_opNorm (j,0)).trans
      (mul_le_mul_of_nonneg_right (((H L x (unitVelocity v)).le_opNorm (j,0)).trans
        (mul_le_mul_of_nonneg_right (hN x hx v hv).1 (norm_nonneg _))) (norm_nonneg _))
    rw [normPairX,Real.norm_eq_abs] at H₀
    convert mul_le_mul_of_nonneg_left H₀ (sq_nonneg ‖v‖) using 1; ring

end Bounds

private abbrev I := Icc (0 : ℝ) 1

private theorem qderiv (a t : ℝ) :
    HasDerivAt (fun s : ℝ => a*s^2/2) (a*t) t := by
  convert (((hasDerivAt_id t).pow 2).const_mul a).div_const 2 using 1
  simp
  ring

/-- Integration of a lower Hessian bound works across one exceptional parameter
as long as the first derivative is continuous there. -/
private theorem taylor_lower {f g h : ℝ → ℝ} (a : ℝ) {bad : ℝ → Prop}
    (hg : ContinuousOn g I) (hf : ∀ t ∈ I, HasDerivWithinAt f (g t) I t)
    (h₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ bad t → HasDerivAt g (h t) t)
    (hlo : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ bad t → a ≤ h t)
    (huniq : ∀ s t, bad s → bad t → s = t) :
    a/2 ≤ f 1-f 0-g 0 := by
  let G (t : ℝ) := g t-a*t
  have hG : ContinuousOn G I := hg.sub (by fun_prop)
  have hstep {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
      (hno : ∀ t ∈ Ioo l r, ¬ bad t) : MonotoneOn G (Icc l r) := by
    have hsub : Icc l r ⊆ I := fun t ht => ⟨hl.trans ht.1,ht.2.trans hr⟩
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) (hG.mono hsub)
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_lt ht.1,ht.2.trans_le hr⟩
      exact ((h₂ t ht' (hno t ht)).sub ((hasDerivAt_id t).const_mul a)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_lt ht.1,ht.2.trans_le hr⟩
      have H := (h₂ t ht' (hno t ht)).sub ((hasDerivAt_id t).const_mul a)
      change 0 ≤ deriv G t
      have H' : HasDerivAt G (h t - a) t := by simpa only [id_eq, mul_one] using H
      rw [H'.deriv]
      exact sub_nonneg.mpr (hlo t ht' (hno t ht))
  have hg' (t : ℝ) (ht : t ∈ I) : G 0 ≤ G t := by
    by_cases hex : ∃ u ∈ Ioo (0 : ℝ) 1, bad u
    · obtain ⟨u,hu,hu'⟩ := hex
      have hL := hstep (l := 0) (r := u) le_rfl hu.2.le
        (fun s hs h => hs.2.ne (huniq s u h hu'))
      by_cases htu : t ≤ u
      · exact hL ⟨le_rfl,hu.1.le⟩ ⟨ht.1,htu⟩ ht.1
      have hR := hstep (l := u) (r := 1) hu.1.le le_rfl
        (fun s hs h => hs.1.ne (huniq u s hu' h))
      exact (hL ⟨le_rfl,hu.1.le⟩ ⟨hu.1.le,le_rfl⟩ hu.1.le).trans
        (hR ⟨le_rfl,hu.2.le⟩ ⟨le_of_not_ge htu,ht.2⟩ (le_of_not_ge htu))
    · exact hstep le_rfl le_rfl (fun s hs hn => hex ⟨s,hs,hn⟩) (by norm_num) ht ht.1
  let F (t : ℝ) := f t-g 0*t-a*t^2/2
  have hF (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt F (g t-g 0-a*t) I t :=
    by simpa only [F,id_eq,mul_one] using
      ((hf t ht).sub ((hasDerivAt_id t).const_mul (g 0)).hasDerivWithinAt).sub
        (qderiv a t).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hF t ht).continuousWithinAt)
    (fun t ht => (hF t (interior_subset ht)).mono interior_subset) (fun t ht => by
      have H := hg' t (interior_subset ht)
      dsimp [G] at H
      linarith)
  have H := hmono (show (0 : ℝ) ∈ I by norm_num) (show (1 : ℝ) ∈ I by norm_num) zero_le_one
  dsimp [F] at H
  linarith

section Taylor

variable {L : Energy E} {U : Set E} {p : E} {r m C : ℝ}
  (hL : FinslerEnergy L U) (hU : ball p r ⊆ U) (B : EnergyBounds L (ball p r) m C)

include hL B in
theorem rest_deriv {x : E} (hx : x ∈ ball p r) (hC : 0 ≤ C) :
    HasFDerivAt (onPhase L) (0 : (E × E) →L[ℝ] ℝ) (x,0) := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [onPhase,zero_apply,sub_zero,hL.at_rest]
  apply squeeze_zero_norm' (a := fun z : E × E => C * ‖z - (x,0)‖)
  · filter_upwards [continuous_fst.continuousAt (x := (x,(0 : E))).tendsto (isOpen_ball.mem_nhds hx)] with z hz
    have hz' : z.1 ∈ ball p r := hz
    have hv : ‖z.2‖ ≤ ‖z - (x,0)‖ := by rw [Prod.norm_def]; simp
    simp only [norm_mul, norm_inv, Real.norm_eq_abs, abs_norm, abs_abs]
    have H := mul_le_mul_of_nonneg_left ((B.value z.1 hz' z.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hC)) (by positivity : 0 ≤ ‖z-(x,0)‖⁻¹)
    apply H.trans
    by_cases hn : ‖z-(x,0)‖ = 0
    · simp [hn]
    · apply le_of_eq
      field_simp
      ring
  · have H : ContinuousAt (fun z : E × E => C * ‖z-(x,0)‖) (x,0) := by fun_prop
    simpa using H.tendsto


include hL hU B

private theorem velocity_taylor {x v w : E} (hx : x ∈ ball p r) (hC : 0 ≤ C) :
    m * ‖w-v‖^2/2 ≤ L x w-L x v-D L x v (0,w-v) := by
  by_cases hvw : w = v
  · simp [hvw]
  let k := w-v
  let V (t : ℝ) := v+t • k
  let f (t : ℝ) := L x (V t)
  let g (t : ℝ) := D L x (V t) (0,k)
  have hk : k ≠ 0 := sub_ne_zero.mpr hvw
  have hV (t : ℝ) : HasDerivAt (fun s : ℝ => (x,V s)) (0,k) t := by
    simpa only [one_smul] using (hasDerivAt_const t x).prodMk (((hasDerivAt_id t).smul_const k).const_add v)
  have hD (t : ℝ) : HasFDerivAt (onPhase L) (D L x (V t)) (x,V t) := by
    by_cases ht : V t = 0
    · rw [ht]
      have H := rest_deriv hL B hx hC
      rw [show D L x 0 = 0 from H.fderiv]
      exact H
    · exact ((hL.smooth x (hU hx) _ ht).differentiableAt (by simp)).hasFDerivAt
  have hg (t : ℝ) (ht : V t ≠ 0) :
      HasDerivAt g (H L x (V t) (0,k) (0,k)) t := by
    have hd := ((hL.smooth x (hU hx) _ ht).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by norm_cast)).differentiableAt le_rfl
    exact (apply ℝ ℝ (0,k)).hasFDerivAt.comp_hasDerivAt t
      (hd.hasFDerivAt.comp_hasDerivAt t (hV t))
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => by
    by_cases ht : V t = 0
    · have hg₀ : g t = 0 := by
        have H := (rest_deriv hL B hx hC).fderiv
        simp only [g,ht,D,H,zero_apply]
      rw [ContinuousAt,hg₀]
      apply squeeze_zero_norm' (a := fun s : ℝ => C * ‖V s‖ * ‖k‖)
      · apply Eventually.of_forall
        intro s
        rw [Real.norm_eq_abs]
        by_cases hs : V s = 0
        · have H := (rest_deriv hL B hx hC).fderiv
          simp [g,hs,D,H]
        · exact B.momentum x hx _ hs k
      · have hh : ContinuousAt (fun s : ℝ => C * ‖V s‖ * ‖k‖) t := by dsimp [V]; fun_prop
        simpa [ht] using hh.tendsto
    · exact (hg t ht).continuousAt
  have he := taylor_lower (f := f) (g := g) (bad := fun t => V t = 0) (m * ‖k‖^2) hgc.continuousOn
    (fun t _ => show HasDerivWithinAt (onPhase L ∘ fun s => (x,V s)) _ _ _ from
      ((hD t).comp_hasDerivAt t (hV t)).hasDerivWithinAt)
    (fun t _ ht => hg t ht) (fun t _ ht => B.vv x hx _ ht k) (fun s t hs ht => by
      have he : s • k = t • k := add_left_cancel (hs.trans ht.symm)
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,he,sub_self] : (s-t) • k = 0)).resolve_right hk))
  simpa only [f,g,V,k,zero_smul,add_zero,one_smul,add_sub_cancel] using he

theorem energy_coercive {x : E} (hx : x ∈ ball p r) (hC : 0 ≤ C) (v : E) :
    m * ‖v‖^2/2 ≤ L x v := by
  have h := velocity_taylor hL hU B (v := 0) (w := v) hx hC
  simpa [hL.at_rest, D, (rest_deriv hL B hx hC).fderiv] using h

private theorem position_taylor {x y v : E} (hx : x ∈ ball p r) (hy : y ∈ ball p r)
    (hv : v ≠ 0) :
    -(C * ‖v‖^2 * ‖y-x‖^2)/2 ≤ L y v-L x v-D L x v (y-x,0) := by
  let j := y-x
  let X (t : ℝ) := x+t • j
  have hX (t : ℝ) (ht : t ∈ I) : X t ∈ ball p r := by
    have he := (convex_ball p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    convert he using 1
    dsimp [X,j]
    module
  have hXd (t : ℝ) : HasDerivAt (fun s : ℝ => (X s,v)) (j,0) t :=
    by simpa only [one_smul] using (((hasDerivAt_id t).smul_const j).const_add x).prodMk (hasDerivAt_const t v)
  have hDx (t : ℝ) (ht : t ∈ I) := hL.smooth _ (hU (hX t ht)) v hv
  let f (t : ℝ) := L (X t) v
  let g (t : ℝ) := D L (X t) v (j,0)
  have hg (t : ℝ) (ht : t ∈ I) : HasDerivAt g (H L (X t) v (j,0) (j,0)) t := by
    have hd := ((hDx t ht).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by norm_cast)).differentiableAt le_rfl
    exact (apply ℝ ℝ (j,0)).hasFDerivAt.comp_hasDerivAt t
      (hd.hasFDerivAt.comp_hasDerivAt t (hXd t))
  have he := taylor_lower (f := f) (g := g) (bad := fun _ => False) (-(C * ‖v‖^2 * ‖j‖^2))
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => show HasDerivWithinAt (onPhase L ∘ fun s => (X s,v)) _ _ _ from
      ((((hDx t ht).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
      (hXd t)).hasDerivWithinAt)
    (fun t ht _ => hg t (Ioo_subset_Icc_self ht))
    (fun t ht _ => (abs_le.mp (B.xx _ (hX t (Ioo_subset_Icc_self ht)) _ hv j)).1)
    (fun _ _ h _ => h.elim)
  simpa only [f,g,X,j,zero_smul,add_zero,one_smul,add_sub_cancel] using he

private theorem momentum_change {x y v : E} (hx : x ∈ ball p r) (hy : y ∈ ball p r)
    (hv : v ≠ 0) (k : E) :
    -(C * ‖v‖ * ‖y-x‖ * ‖k‖) ≤ D L y v (0,k)-D L x v (0,k) := by
  let j := y-x
  let X (t : ℝ) := x+t • j
  let g (t : ℝ) := D L (X t) v (0,k)
  have hX (t : ℝ) (ht : t ∈ I) : X t ∈ ball p r := by
    have he := (convex_ball p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    convert he using 1
    dsimp [X,j]
    module
  have hg (t : ℝ) (ht : t ∈ I) : HasDerivAt g (H L (X t) v (j,0) (0,k)) t := by
    have hXd : HasDerivAt (fun s : ℝ => (X s,v)) (j,0) t :=
      by simpa only [one_smul] using (((hasDerivAt_id t).smul_const j).const_add x).prodMk (hasDerivAt_const t v)
    have hd := ((hL.smooth _ (hU (hX t ht)) v hv).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by norm_cast)).differentiableAt le_rfl
    exact (apply ℝ ℝ (0,k)).hasFDerivAt.comp_hasDerivAt t
      (hd.hasFDerivAt.comp_hasDerivAt t hXd)
  let c := C * ‖v‖ * ‖j‖ * ‖k‖
  have hm (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => g s+c*s) (H L (X t) v (j,0) (0,k)+c) I t :=
    by simpa only [mul_one,id_eq] using ((hg t ht).add ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hm t ht).continuousWithinAt)
    (fun t ht => (hm t (interior_subset ht)).mono interior_subset) (fun t ht => by
      have H := (abs_le.mp (B.xv _ (hX t (interior_subset ht)) _ hv j k)).1
      dsimp [c]
      linarith)
  have H := hmono (show (0 : ℝ) ∈ I by norm_num) (show (1 : ℝ) ∈ I by norm_num) zero_le_one
  simp only [g,c,X,j,zero_smul,add_zero,one_smul,add_sub_cancel,mul_one,mul_zero] at H
  linarith

/-- The mixed and position errors are measured at the velocity of the
reference path. The competitor velocity can be arbitrary, including zero. -/
theorem phase_taylor {x y v w : E} (hx : x ∈ ball p r) (hy : y ∈ ball p r)
    (hC : 0 ≤ C) :
    m * ‖w-v‖^2/2 - C * ‖v‖ * ‖y-x‖ * ‖w-v‖ - C * ‖v‖^2 * ‖y-x‖^2/2
      ≤ L y w-L x v-D L x v (y-x,w-v) := by
  by_cases hv : v = 0
  · subst v
    simpa [hL.at_rest,D,(rest_deriv hL B hx hC).fderiv] using energy_coercive hL hU B hy hC w
  have h₁ := velocity_taylor hL hU B (v := v) (w := w) hy hC
  have h₂ := position_taylor hL hU B hx hy hv
  have h₃ := momentum_change hL hU B hx hy hv (w-v)
  have he : D L x v (y-x,w-v) = D L x v (y-x,0)+D L x v (0,w-v) := by
    rw [← map_add]
    simp
  rw [he]
  linarith

end Taylor

/-- A continuous extension of the energy after shrinking the base domain.
Radial projection leaves the chosen ball fixed and keeps every base point
in its closure. Smoothness is used only in the open ball. -/
theorem localize_energy {L : Energy E} {U : Set E} {p : E} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall p r ⊆ U)
    (hcont : ContinuousOn (onPhase L) (U ×ˢ (univ : Set E)))
    (hHom : ∀ x ∈ U, ∀ v (s : ℝ), L x (s • v) = s^2 * L x v)
    (hS : ∀ x ∈ U, ∀ v ≠ (0 : E), ContDiffAt ℝ ∞ (onPhase L) (x,v))
    (hP : ∀ x ∈ U, ∀ v ≠ (0 : E), ∀ w ≠ (0 : E), 0 < H L x v (0,w) (0,w)) :
    ∃ K : Energy E, FinslerEnergy K (ball p r) ∧ ∀ x ∈ ball p r, ∀ v, K x v = L x v := by
  let q (x : E) := p + (r/max r ‖x-p‖) • (x-p)
  have hq : Continuous q := by
    have hden : Continuous (fun x : E => max r ‖x-p‖) :=
      continuous_const.max (continuous_id.sub continuous_const).norm
    have hd (x : E) : max r ‖x-p‖ ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
    exact continuous_const.add ((continuous_const.div hden hd).smul (continuous_id.sub continuous_const))
  have hqr (x : E) : q x ∈ closedBall p r := by
    rw [mem_closedBall,dist_eq_norm]
    dsimp [q]
    rw [add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (r/max r ‖x-p‖)*max r ‖x-p‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = r := div_mul_cancel₀ _ ((hr.trans_le (le_max_left _ _)).ne')
  have hqi (x : E) (hx : x ∈ ball p r) : q x = x := by
    have H : ‖x-p‖ ≤ r := by simpa only [dist_eq_norm] using (mem_ball.mp hx).le
    simp [q,max_eq_left H,hr.ne',add_sub_cancel]
  let K : Energy E := fun x v => L (q x) v
  have hEq (x : E) (hx : x ∈ ball p r) (v : E) : K x v = L x v := by rw [show K x v = L (q x) v from rfl,hqi x hx]
  have hMap : MapsTo (fun z : E × E => (q z.1,z.2)) univ (U ×ˢ (univ : Set E)) :=
    fun z _ => ⟨hsub (hqr z.1),mem_univ _⟩
  have hc : Continuous (onPhase K) := continuous_iff_continuousOn_univ.mpr
    (hcont.comp ((hq.comp continuous_fst).prodMk continuous_snd).continuousOn hMap)
  have hh (x v : E) (s : ℝ) : K x (s • v) = s^2 * K x v := hHom _ (hsub (hqr x)) v s
  have he (x : E) (hx : x ∈ ball p r) (v : E) :
      onPhase K =ᶠ[𝓝 (x,v)] onPhase L := by
    have H : ∀ᶠ z : E × E in 𝓝 (x,v), z.1 ∈ ball p r :=
      continuous_fst.continuousAt.tendsto (isOpen_ball.mem_nhds hx)
    exact H.mono fun z hz => hEq z.1 hz z.2
  refine ⟨K,⟨hc,hh,fun x hx v hv => (hS _ (hsub (ball_subset_closedBall hx)) _ hv).congr_of_eventuallyEq
    (he x hx v),?_⟩,hEq⟩
  intro x hx v hv w hw
  have HH : H K x v = H L x v := by
    exact ((he x hx v).fderiv).fderiv_eq
  rw [HH]
  exact hP _ (hsub (ball_subset_closedBall hx)) _ hv _ hw


#print axioms exists_energyBounds
#print axioms phase_taylor
#print axioms localize_energy

end
end KKM.FinslerEnergyComparison
