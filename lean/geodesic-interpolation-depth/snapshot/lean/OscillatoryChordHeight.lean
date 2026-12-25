import OscillatoryKleinFan
import InterpolationShallowHeight

/-! The height defect along affine geodesics of the oscillatory metric. -/

open Filter Metric Set
open scoped Topology unitInterval

namespace KKM.OscillatoryChordHeight

open OscillatoryMetric OscillatoryCollarSplit OscillatorySplitMinimization
open CoordinateMetricJet ShortGeodesicChart GaussLemma NormalChartLength AmbientChartDistance
open InterpolationTreeClipping ClippedChordHeight HullStageDescent

noncomputable section

private abbrev J := Icc (0 : ℝ) 1
private abbrev conn (a δ : ℝ) := connection 1 a δ one_ne_zero

open private unitMetric metric_height_invariant metric_vertical form from OscillatoryCollarSplit
open private eq_at_zero_of_deriv_zero from GaussLemma
open private affine_speed sumSq speed_eq verticalSum from OscillatorySplitMinimization

private theorem affine_pair_deriv (m : MetricConnection X) {q v : ℝ → X} {t : ℝ}
    (hmem : q t ∈ m.domain) (hq : HasDerivWithinAt q (v t) J t)
    (hv : HasDerivWithinAt v (-(m.Γ (q t) (v t) (v t))) J t) (e : X) :
    HasDerivWithinAt (fun s => m.g (q s) (v s) e)
      (m.dg (q t) e (v t) (v t)/2) J t := by
  have H := m.pairing_deriv (v := fun _ => e) hq hmem hv
    (hasDerivWithinAt_const t J e)
  rw [m.compatible _ hmem, m.torsion_free _ hmem e (v t),
    m.symmetric _ hmem (m.Γ (q t) (v t) e) (v t)]
  convert H using 1
  simp only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, zero_add]
  ring

private theorem deriv_along_axis (m : MetricConnection X) {z : X} (hz : z ∈ m.domain)
    (e u : X) :
    HasDerivAt (fun s : ℝ => m.g (z+s • e) u u) (m.dg z e u u) 0 := by
  have hline : HasDerivAt (fun s : ℝ => z+s • e) e 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hm : z+(0 : ℝ) • e ∈ m.domain := by simpa using hz
  have hc : HasDerivWithinAt (fun _ : ℝ => u) (0 : X) univ 0 :=
    (hasDerivAt_const (0 : ℝ) u).hasDerivWithinAt
  have H := (m.pairing_deriv hline.hasDerivWithinAt hm hc hc).hasDerivAt univ_mem
  simp only [zero_smul,add_zero,zero_add] at H
  rw [m.compatible z hz]
  exact H

private theorem height_dg (a δ : ℝ) {z u : X} (hz : 0 < z 1) :
    (conn a δ).dg z (axis 2) u u = 0 := by
  apply (deriv_along_axis (conn a δ) hz (axis 2) u).unique
  simpa only [show conn a δ = unitMetric a δ from rfl,metric_height_invariant] using
    (hasDerivAt_const (0 : ℝ) ((conn a δ).g z u u))

private theorem scale_dg (a δ : ℝ) {z u : X} (hz : 0 < z 1)
    (hplateau : radiusSq z < 1/16) :
    (conn a δ).dg z (axis 1) u u = -2*(conn a δ).g z u u/z 1 := by
  have he : ∀ᶠ s : ℝ in 𝓝 0, radiusSq (z+s • axis 1) < 1/16 := by
    have hc : Continuous (fun s : ℝ => radiusSq (z+s • axis 1)) := by
      unfold radiusSq
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hplateau)
  let E := sumSq a δ z u
  have hline : HasDerivAt (fun s : ℝ => (1/(z 1+s)^2)*E) (-2*(conn a δ).g z u u/z 1) 0 := by
    have H := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div
      (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).pow 2) (by simpa using pow_ne_zero 2 hz.ne')).mul_const E
    convert H using 1
    change -2*metricPairing (metric 1 a δ) z u u/z 1 = _
    rw [metric_bilinear]
    unfold E sumSq verticalSum
    simp only [id_eq,add_zero,zero_mul,one_mul]
    field_simp [hz.ne']
    ring
  apply (deriv_along_axis (conn a δ) hz (axis 1) u).unique
  apply hline.congr_of_eventuallyEq
  filter_upwards [he] with s hs
  change metricPairing (metric 1 a δ) (z+s • axis 1) u u = _
  rw [metric_bilinear]
  have hx : (z+s • axis (1 : Fin 3)) 0 = z 0 := by simp [axis,Pi.single_apply]
  have hy : (z+s • axis (1 : Fin 3)) 1 = z 1+s := by simp [axis,Pi.single_apply]
  simp [E,sumSq,verticalSum,potential,oscillation,cutoff_one _ hs.le,
    cutoff_one _ hplateau.le,hx,hy,pow_two]

private theorem scale_pair (a δ : ℝ) (z u : X) :
    (conn a δ).g z u (axis 1) =
      u 1/(z 1)^2+(conn a δ).g z u (axis 2)*potential a δ 1 z := by
  change metricPairing (metric 1 a δ) z u (axis 1) =
    u 1/(z 1)^2+metricPairing (metric 1 a δ) z u (axis 2)*potential a δ 1 z
  rw [metric_bilinear,metric_bilinear]
  simp only [axis,Pi.single_apply, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide,if_false,if_true,mul_zero,zero_mul,zero_add,add_zero,mul_one,one_pow]
  ring

/-- The vertical momentum, horizontal speed, and height coefficient
for an affine chord in the cutoff plateau. -/
theorem affine_height_data {a δ ell : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hell : 0 ≤ ell) {q v : ℝ → X}
    (hy : ∀ t ∈ J, 0 < q t 1) (hplateau : ∀ t ∈ J, radiusSq (q t) < 1/16)
    (hsmall : ∀ t ∈ J, q t 1*a*δ ≤ 1)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (v t) J t)
    (hv : ∀ t ∈ J, HasDerivWithinAt v (-(conn a δ).Γ (q t) (v t) (v t)) J t)
    (hs : ∀ t ∈ J, (conn a δ).g (q t) (v t) (v t) = ell^2) :
    let ω (r : ℝ) := a*δ^2*form (q r 0) δ (v r 0) (v r 1)
    let dd (r : ℝ) := -(conn a δ).Γ (q r) (v r) (v r)
    ∃ p : ℝ,
      (∀ r ∈ J, v r 2 = p*(q r 1)^2-ω r) ∧
      (∀ r ∈ J, |v r 0| ≤ q r 1*ell ∧ |v r 1| ≤ q r 1*ell) ∧
      (∀ r ∈ J, |v r 1/q r 1| ≤ ell) ∧
      (∀ r ∈ J, |ω r/q r 1| ≤ (3/2)*a*δ^2*ell) ∧
      (∀ r ∈ J, 0 ≤ 2*(v r 1)^2-q r 1*dd r 1) := by
  let m := conn a δ
  let ω (r : ℝ) := a*δ^2*form (q r 0) δ (v r 0) (v r 1)
  let p := m.g (q 0) (v 0) (axis 2)
  let dd (r : ℝ) := -(m.Γ (q r) (v r) (v r))
  have hq' (i : Fin 3) (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun s => q s i) (v r i) J r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (hq r hr)
  have hv' (i : Fin 3) (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun s => v s i) (dd r i) J r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (hv r hr)
  have hp (r) (hr : r ∈ J) : m.g (q r) (v r) (axis 2) = p := by
    apply eq_at_zero_of_deriv_zero _ hr
    intro s hs
    have H := affine_pair_deriv m (hy s hs) (hq s hs) (hv s hs) (axis 2)
    rw [show m.dg (q s) (axis 2) (v s) (v s) = 0 from height_dg a δ (hy s hs),zero_div] at H
    exact H
  have hk (r) (hr : r ∈ J) : v r 2+ω r = p*(q r 1)^2 := by
    have H := hp r hr
    change (unitMetric a δ).g (q r) (v r) (axis 2) = p at H
    rw [metric_vertical a δ _ _ (hplateau r hr).le] at H
    exact (div_eq_iff (pow_ne_zero _ (hy r hr).ne')).1 H
  have hE (r) (hr : r ∈ J) :
      (v r 0)^2+(v r 1)^2+(v r 2+ω r)^2 = (q r 1*ell)^2 := by
    have H := hs r hr
    change metricPairing (metric 1 a δ) (q r) (v r) (v r) = _ at H
    rw [metric_bilinear] at H
    dsimp only [ω,form] at *
    simp [potential,oscillation,cutoff_one _ (hplateau r hr).le] at H
    field_simp [(hy r hr).ne'] at H ⊢
    convert H using 1 <;> ring
  have hcoord (i : Fin 3) (hi : i ≠ 2) (r) (hr : r ∈ J) : |v r i| ≤ q r 1*ell := by
    have H := hE r hr
    fin_cases i
    · apply le_of_sq_le_sq _ (mul_nonneg (hy r hr).le hell)
      rw [sq_abs]
      change v r 0 ^ 2 ≤ _
      linarith only [H,sq_nonneg (v r 1),sq_nonneg (v r 2+ω r)]
    · apply le_of_sq_le_sq _ (mul_nonneg (hy r hr).le hell)
      rw [sq_abs]
      change v r 1 ^ 2 ≤ _
      linarith only [H,sq_nonneg (v r 0),sq_nonneg (v r 2+ω r)]
    · exact (hi rfl).elim
  have hAy (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun s => a*δ^2*Real.sin (q s 0/δ))
        (a*δ*Real.cos (q r 0/δ)*v r 0) J r := by
    have H := ((Real.hasDerivAt_sin _).comp_hasDerivWithinAt r ((hq' 0 r hr).div_const δ)).const_mul (a*δ^2)
    convert H using 1
    field_simp [hδ.ne']
    ring
  have hsign (r) (hr : r ∈ J) : 0 ≤ 2*(v r 1)^2-q r 1*dd r 1 := by
    have hEL := affine_pair_deriv m (hy r hr) (hq r hr) (hv r hr) (axis 1)
    rw [show m.dg (q r) (axis 1) (v r) (v r) = _ from scale_dg a δ (hy r hr) (hplateau r hr)] at hEL
    have hpair (s) (hs : s ∈ J) :
        m.g (q s) (v s) (axis 1) =
          v s 1/(q s 1)^2+p*(a*δ^2*Real.sin (q s 0/δ)) := by
      rw [show m.g (q s) (v s) (axis 1) = _ from scale_pair a δ (q s) (v s),hp s hs]
      simp [potential,oscillation,cutoff_one _ (hplateau s hs).le,mul_assoc]
    have hEL' := hEL.congr_of_mem (fun s hs => (hpair s hs).symm) hr
    change HasDerivWithinAt _ (-2*m.g (q r) (v r) (v r)/q r 1/2) J r at hEL'
    rw [show m.g (q r) (v r) (v r) = ell^2 from hs r hr] at hEL'
    have hdiff := ((hv' 1 r hr).div ((hq' 1 r hr).pow 2) (pow_ne_zero _ (hy r hr).ne')).add
      ((hAy r hr).const_mul p)
    have hu := uniqueDiffOn_Icc zero_lt_one r hr
    have H := (hdiff.derivWithin hu).symm.trans (hEL'.derivWithin hu)
    have hy' := (hy r hr).ne'
    have hEL'' : (dd r 1*q r 1-2*(v r 1)^2)/(q r 1)^3 +
        p*(a*δ*Real.cos (q r 0/δ)*v r 0) = -ell^2/q r 1 := by
      convert H using 1
      all_goals norm_num
      all_goals field_simp [hy']
      all_goals ring
    have hacc : 2*(v r 1)^2-q r 1*dd r 1 = (q r 1*ell)^2+
        (q r 1)^3*p*(a*δ*Real.cos (q r 0/δ))*v r 0 := by
      have hh := congrArg (fun x : ℝ => (q r 1)^3*x) hEL''
      change (q r 1)^3 * _ = (q r 1)^3 * _ at hh
      field_simp [hy'] at hh
      apply mul_right_cancel₀ hy'
      linear_combination -hh
    apply oscillatory_height_coefficient_nonneg ha hδ.le (hy r hr).le hell (hsmall r hr) (hE r hr)
    rw [hk r hr]
    exact hacc.trans (by ring)

  have hnorm (i : Fin 3) (hi : i ≠ 2) (r) (hr : r ∈ J) : |v r i/q r 1| ≤ ell := by
    rw [abs_div,abs_of_pos (hy r hr)]
    exact (div_le_iff₀ (hy r hr)).2 (by simpa [mul_comm] using hcoord i hi r hr)
  have hamp (r) (hr : r ∈ J) : |ω r/q r 1| ≤ (3/2)*a*δ^2*ell := by
    let u := v r 0/q r 1
    let w := v r 1/q r 1
    have H : |form (q r 0) δ u w| ≤ (3/2)*ell := by
      unfold form
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_neg,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h₁ := hnorm 0 (by decide) r hr
      have h₂ := hnorm 1 (by decide) r hr
      change |u| ≤ _ at h₁
      change |w| ≤ _ at h₂
      calc
        _ ≤ (1/2)*ell+1*ell := by
          gcongr <;> exact Real.abs_sin_le_one _
        _ = _ := by ring
    rw [show ω r/q r 1 = a*δ^2*form (q r 0) δ u w by
      unfold ω form u w; ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a*δ^2)]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)
  exact ⟨p,fun r hr => eq_sub_of_add_eq (hk r hr),
    fun r hr => ⟨hcoord 0 (by decide) r hr,hcoord 1 (by decide) r hr⟩,
    hnorm 1 (by decide),hamp,hsign⟩

/-- The height defect for every unit-interval affine geodesic in the cutoff plateau. -/
theorem affine_height_defect {a δ ell : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hell : 0 ≤ ell) (hell₁ : ell ≤ 1) {q v : ℝ → X}
    (hy : ∀ t ∈ J, 0 < q t 1) (hplateau : ∀ t ∈ J, radiusSq (q t) < 1/16)
    (hsmall : ∀ t ∈ J, q t 1*a*δ ≤ 1)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (v t) J t)
    (hv : ∀ t ∈ J, HasDerivWithinAt v (-(conn a δ).Γ (q t) (v t) (v t)) J t)
    (hs : ∀ t ∈ J, (conn a δ).g (q t) (v t) (v t) = ell^2)
    {t : ℝ} (ht : t ∈ J) :
    max (q t 2/q t 1) 0 ≤ (1-t)*max (q 0 2/q 0 1) 0+t*max (q 1 2/q 1 1) 0+
      (15/4)*a*δ^2*t*(1-t)*ell := by
  let m := conn a δ
  let ω (r : ℝ) := a*δ^2*form (q r 0) δ (v r 0) (v r 1)
  let dd (r : ℝ) := -(m.Γ (q r) (v r) (v r))
  obtain ⟨p,hp,_,hnorm,hamp,hsign⟩ :=
    affine_height_data ha hδ hell hy hplateau hsmall hq hv hs
  have hq' (i : Fin 3) (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun s => q s i) (v r i) J r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (hq r hr)
  have hv' (i : Fin 3) (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun s => v s i) (dd r i) J r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (hv r hr)

  have hωdiff (r) (hr : r ∈ J) : DifferentiableWithinAt ℝ ω J r := by
    unfold ω form
    have d₀ := hq' 0 r hr
    have d₁ := hv' 0 r hr
    have d₂ := hv' 1 r hr
    have h₁ := (Real.hasDerivAt_sin _).comp_hasDerivWithinAt r ((d₀.const_mul 2).div_const δ)
    have h₂ := (Real.hasDerivAt_sin _).comp_hasDerivWithinAt r (d₀.div_const δ)
    exact ((((h₁.div_const 2).neg.mul d₁).add (h₂.mul d₂)).const_mul _).differentiableWithinAt
  have hω (r) (hr : r ∈ J) : HasDerivWithinAt ω (derivWithin ω J r) J r :=
    (hωdiff r hr).hasDerivWithinAt
  have H := height_chord_defect_of_momentum_within (by positivity : 0 ≤ (3/2)*a*δ^2*ell)
    hy (hq' 2) (hq' 1) (hv' 1) hω
    hp hamp
    (fun r hr => (hnorm r hr).trans hell₁) hsign ht
  exact H.trans_eq (by ring)

open OscillatoryKleinFan (Domain)
open private coordinate_cap_change_le from AmbientChartDistance
open private metric_continuous height_displacement coord_norm_sq from OscillatorySplitMinimization

/-- The center of the trapping ball in the original coordinates. -/
def center : Domain :=
  ⟨toCoordinates.symm ![0,1,0], by rw [toCoordinates.apply_symm_apply]; norm_num⟩

private theorem center_y : toCoordinates (center : XE) 1 = 1 := by
  simp [center]

private theorem center_x : toCoordinates (center : XE) 0 = 0 := by
  simp [center]

/-- The length distance controls coordinate displacement up to the
radius on which the coordinate metric has a uniform lower speed bound. -/
theorem coordinate_distance_lower {a δ r : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (c z : Domain) (hr : 0 ≤ r)
    (hy : toCoordinates c 1+r ≤ 2)
    (hne : Nonempty (PiecewiseCurve (lengthConnection a δ).domain c z)) :
    (1/8 : ℝ)*min r (dist (z : XE) c) ≤ piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain c z := by
  let m := lengthConnection a δ
  apply le_csInf
  · obtain ⟨P⟩ := hne
    exact ⟨_,P,rfl⟩
  · rintro _ ⟨P,rfl⟩
    have H := coordinate_cap_change_le (c := (c : XE)) (R := r) P
      (metric_continuous a δ) (show 0 ≤ (1/8 : ℝ) by norm_num)
      (fun w hw u => metric_speed_lower a δ ha ha₁ hδ hδ₁ hw.1 (by
        have hdist : dist w c ≤ r := hw.2
        have hheight := (abs_le.mp (height_displacement w c)).2
        linarith only [hy,hdist,hheight]) u)
    simpa only [dist_self,min_eq_right hr,sub_zero] using H

/-- Length comparison in the half-space forces a small metric ball into
the cutoff plateau, even when competitors can leave the coordinate ball. -/
theorem metric_ball_coordinates {a δ : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Domain)
    (hne : Nonempty (PiecewiseCurve (lengthConnection a δ).domain center z))
    (hd : piecewiseLengthDistance (lengthConnection a δ).g
      (lengthConnection a δ).domain center z < 1/64) :
    dist (z : XE) center < 1/8 ∧
      radiusSq (toCoordinates z) < 1/16 ∧ toCoordinates z 1 ≤ 9/8 := by
  have cap := coordinate_distance_lower ha ha₁ hδ hδ₁ center z
    (r := 1/8) (by norm_num) (by rw [center_y]; norm_num) hne
  have hrad : dist (z : XE) center < 1/8 := by
    by_cases h : dist (z : XE) center < 1/8
    · exact h
    · rw [min_eq_left (le_of_not_gt h)] at cap
      linarith only [cap,hd]
  have hsq : (dist (z : XE) center)^2 =
      (toCoordinates z 0)^2+(toCoordinates z 1-1)^2+(toCoordinates (↑z-(↑center : XE)) 2)^2 := by
    rw [dist_eq_norm,coord_norm_sq,map_sub,Pi.sub_apply,Pi.sub_apply,center_x,center_y,sub_zero]
  have hY := (abs_le.mp (height_displacement (z : XE) center)).2
  rw [center_y] at hY
  refine ⟨hrad,?_,by linarith only [hY,hrad]⟩
  unfold radiusSq
  nlinarith only [hsq,sq_nonneg (toCoordinates (↑z-(↑center : XE)) 2),
    pow_le_pow_left₀ dist_nonneg hrad.le 2]

/-- Length comparison in the half-space forces a small metric ball into
the cutoff plateau, even when competitors can leave the coordinate ball. -/
theorem metric_ball_in_plateau {a δ : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Domain)
    (hne : Nonempty (PiecewiseCurve (lengthConnection a δ).domain center z))
    (hd : piecewiseLengthDistance (lengthConnection a δ).g
      (lengthConnection a δ).domain center z < 1/64) :
    radiusSq (toCoordinates z) < 1/16 ∧ toCoordinates z 1 ≤ 9/8 :=
  (metric_ball_coordinates ha ha₁ hδ hδ₁ z hne hd).2

/-- The positive part of height divided by the half-space scale. -/
def height (z : Domain) : ℝ := max (toCoordinates z 2/toCoordinates z 1) 0

/-- Apply the plateau calculation to a path written in the length chart. -/
theorem chart_height_defect {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    {x y : Domain}
    (γ : ChartCurve (lengthConnection a δ).domain x y)
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ.vel
      (-(lengthConnection a δ).Γ (γ.pos t) (γ.vel t) (γ.vel t)) J t)
    (hplateau : ∀ t ∈ J, radiusSq (toCoordinates (γ.pos t)) < 1/16)
    (hsmall : ∀ t ∈ J, toCoordinates (γ.pos t) 1*a*δ ≤ 1)
    (hlen : γ.length (lengthConnection a δ).g ≤ 1)
    {t : ℝ} (ht : t ∈ J) :
    height ⟨γ.pos t,γ.mem ht⟩ ≤ (1-t)*height x+t*height y+
      (15/4)*a*δ^2*t*(1-t)*γ.length (lengthConnection a δ).g := by
  let γq := toCoordinates ∘ γ.pos
  let γv := toCoordinates ∘ γ.vel
  let m := lengthConnection a δ
  have hq (s) (hs : s ∈ J) : HasDerivWithinAt γq (γv s) J s :=
    toCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (γ.deriv s hs)
  have hv (s) (hs : s ∈ J) :
      HasDerivWithinAt γv (-(conn a δ).Γ (γq s) (γv s) (γv s)) J s := by
    have H := toCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs)
    change HasDerivWithinAt γv (toCoordinates (-(toCoordinates.symm
      ((conn a δ).Γ (γq s) (γv s) (γv s))))) J s at H
    simpa only [map_neg,toCoordinates.apply_symm_apply] using H
  have hspeed (s) (hs : s ∈ J) : (conn a δ).g (γq s) (γv s) (γv s) = (γ.length m.g)^2 := by
    have H := affine_speed γ hγ hs
    change √((conn a δ).g (γq s) (γv s) (γv s)) = γ.length m.g at H
    rw [← H,Real.sq_sqrt]
    rw [show (conn a δ).g (γq s) (γv s) (γv s) =
      metricPairing (metric 1 a δ) (γq s) (γv s) (γv s) from rfl,metric_bilinear]
    simp only [← pow_two]
    positivity
  have hn : 0 ≤ γ.length m.g := by
    rw [← affine_speed γ hγ ht]
    exact Real.sqrt_nonneg _
  have H := affine_height_defect ha hδ hn hlen γ.mem hplateau hsmall hq hv hspeed ht
  change height ⟨γ.pos t,γ.mem ht⟩ ≤ (1-t)*max (toCoordinates (γ.pos 0) 2/toCoordinates (γ.pos 0) 1) 0+
    t*max (toCoordinates (γ.pos 1) 2/toCoordinates (γ.pos 1) 1) 0+_ at H
  rw [γ.start,γ.finish] at H
  exact H

variable {M : Type*} [MetricSpace M]

/-- Coordinate realization of the minimizing ambient segments, with their
affine parameters. The length chart covers the half-space. -/
def HasMinimizingChartChords (a δ : ℝ) (e : Domain ≃ M) (g : Interpolation M) : Prop :=
  ∀ x y : Domain, ∃ γ : ChartCurve (lengthConnection a δ).domain x y,
    (∀ t ∈ J, HasDerivWithinAt γ.vel
      (-(lengthConnection a δ).Γ (γ.pos t) (γ.vel t) (γ.vel t)) J t) ∧
    γ.length (lengthConnection a δ).g = dist (e x) (e y) ∧
    ∀ t : I, e ⟨γ.pos t,γ.mem t.2⟩ = g.interp (e x) (e y) t

/-- Section 17, equation (11), for the oscillatory metric in a small
ambient ball. The coordinate bounds follow from the length distance. -/
theorem linear_chord_defect {a δ D : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hD : D < 1/64)
    (e : Domain ≃ M) (g : Interpolation M)
    (hdist : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (hchord : HasMinimizingChartChords a δ e g) :
    LinearChordDefect g (closedBall (e center) D) (height ∘ e.symm) ((15/4)*a*δ^2) := by
  have htrap (w : Domain) (hw : e w ∈ closedBall (e center) D) :
      radiusSq (toCoordinates w) < 1/16 ∧ toCoordinates w 1 ≤ 9/8 := by
    obtain ⟨γ,_,_,_⟩ := hchord center w
    obtain ⟨P,_⟩ := PiecewiseCurve.exists_one_piece γ (lengthConnection a δ).g
    apply metric_ball_in_plateau ha ha₁ hδ.le (by linarith) w ⟨P⟩
    rw [← hdist,dist_comm]
    exact (mem_closedBall.mp hw).trans_lt hD
  intro u hu v hv t
  let x := e.symm u
  let y := e.symm v
  have hx : e x = u := e.apply_symm_apply u
  have hy : e y = v := e.apply_symm_apply v
  obtain ⟨γ,hγ,hlen,hpoints⟩ := hchord x y
  have hbound (r : ℝ) (hr : r ∈ J) :=
    htrap ⟨γ.pos r,γ.mem hr⟩ (by rw [hpoints ⟨r,hr⟩,hx,hy]; exact g.mem_closedBall hu hv ⟨r,hr⟩)
  have hsmall (r : ℝ) (hr : r ∈ J) : toCoordinates (γ.pos r) 1*a*δ ≤ 1 := by
    have hy' : 0 < toCoordinates (γ.pos r) 1 := γ.mem hr
    have hh := mul_le_mul (hbound r hr).2 ha₁ ha (by norm_num : (0 : ℝ) ≤ 9/8)
    have H := mul_le_mul hh hδ₁ hδ.le (by norm_num : (0 : ℝ) ≤ (9/8)*1)
    linarith only [H]
  have hlen₁ : γ.length (lengthConnection a δ).g ≤ 1 := by
    rw [hlen,hx,hy]
    have H := dist_triangle u (e center) v
    rw [dist_comm (e center) v] at H
    linarith only [H, mem_closedBall.mp hu, mem_closedBall.mp hv,hD]
  have H := chart_height_defect ha hδ γ hγ (fun r hr => (hbound r hr).1) hsmall hlen₁ t.2
  have he : (⟨γ.pos t,γ.mem t.2⟩ : Domain) = e.symm (g.interp u v t) := by
    apply e.injective
    rw [e.apply_symm_apply,hpoints,hx,hy]
  rw [he,hlen,hx,hy] at H
  exact H.trans_eq (by simp only [x,y,Function.comp_apply]; ring)

/-- Section 17, equation (12), for zero-height generators in the small
metric ball. The bound includes stage zero. -/
theorem stage_height_le {a δ D : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hD : D < 1/64) (hD₀ : 0 ≤ D)
    (e : Domain ≃ M) (g : Interpolation M) {K : ℝ} (hc : SquareComparison g K)
    (hdist : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (hchord : HasMinimizingChartChords a δ e g)
    {S : Set M} (hS : S ⊆ closedBall (e center) D)
    (hzero : ∀ x ∈ S, toCoordinates (e.symm x) 2 = 0)
    {m : ℕ} {z : M} (hz : z ∈ stage g.interp S m) :
    height (e.symm z) ≤ (15/8)*a*δ^2*D*Real.sqrt m := by
  have H := stage_shallow_height_le hc (by positivity) hD₀
    (linear_chord_defect ha ha₁ hδ hδ₁ hD e g hdist hchord) hS
    (fun _ hx _ hy t => g.mem_closedBall hx hy t) hz
    (fun x hx => mem_closedBall.mp (hS hx))
    (fun x hx => by simp [height,hzero x hx])
  exact H.trans_eq (by ring)

open OscillatoryKleinFan (Base flatLift triangle)
open private halfPoint κ κ_eq lift baseChordFor liftedCurve lifted_speed
  speed speed_cont curve_dist_upper triangle_diameter exists_triple_for_stopped_leaves_in_triangle
  from OscillatoryKleinFan

private theorem flatLift_height (z : Base) : toCoordinates (flatLift z : XE) 2 = 0 := by
  change toCoordinates (toCoordinates.symm ![z.re,z.im,0]) 2 = 0
  rw [toCoordinates.apply_symm_apply]
  rfl

private theorem flatLift_distance_le {a δ : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1/2) (e : Domain → M)
    (hdist : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q) (x y : Base) :
    dist (e (flatLift x)) (e (flatLift y)) ≤ 2*dist x y := by
  let P := liftedCurve a δ (baseChordFor x y)
  have he : (3/2)*a*δ^2 ≤ 1 := by
    have H := mul_le_mul ha₁ (pow_le_pow_left₀ hδ hδ₁ 2) (sq_nonneg δ)
      (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [H]
  have he₀ : 0 ≤ (3/2)*a*δ^2 := by positivity
  have he₁ : 1+((3/2)*a*δ^2)^2 ≤ 4 := by
    linarith only [pow_le_pow_left₀ he₀ he 2]
  have hP (t : ℝ) : speed P t ≤ 2*dist x y := by
    apply le_of_sq_le_sq _ (by positivity)
    have H := lifted_speed (δ := δ) ha (baseChordFor x y) t
    have H' := H.trans (mul_le_mul_of_nonneg_right he₁ (sq_nonneg (dist x y)))
    exact H'.trans_eq (by ring)
  apply (curve_dist_upper hdist (p := flatLift x) (q := flatLift y) P).trans
  change (∫ t in (0:ℝ)..1, speed P t) ≤ _
  have H := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((speed_cont P).intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (c := 2*dist x y)) (fun t _ => hP t)
  simpa using H

/-- The triple for the stopped-leaf fan also satisfies the stage height
bound. A radius of (600 R) works for all three lifted generators. -/
theorem named_bounded_triple {a δ R : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hR : 0 < R) (hR₁ : R ≤ 1/100000)
    (e : Domain ≃ M) (g : Interpolation M) {K : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    (hdist : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (hchord : HasMinimizingChartChords a δ e g) :
    ∃ x y z : Base, OscillatoryKleinFan.seeds R = {flatLift x,flatLift y,flatLift z} ∧
      let S : Set M := {e (flatLift x),e (flatLift y),e (flatLift z)}
      S.ncard = 3 ∧ S ⊆ closedBall (e center) (600*R) ∧
      (∀ p : Domain, radiusSq (toCoordinates p) ≤ (2*R)^2 →
        -(110*a*δ^2*R) ≤ toCoordinates p 2 → toCoordinates p 2 ≤ 0 →
        ∃ w ∈ stage g.interp S 2, dist (e p) w ≤ 670*a*δ^2*R) ∧
      (∀ m : ℕ, ∀ w ∈ stage g.interp S m,
        height (e.symm w) ≤ (15/8)*a*δ^2*(600*R)*Real.sqrt m) := by
  have hR' : R ≤ 1/1000 := by linarith only [hR₁]
  obtain ⟨x,y,z,named,hx,hy,hz,⟨hxy,hxz,hyz⟩,hleaf⟩ :=
    exists_triple_for_stopped_leaves_in_triangle ha hR hR' e hdist g hc hs hcat
  let o := halfPoint 0 1 zero_lt_one
  have ho : κ o ∈ triangle R := by
    rw [κ_eq]
    change (-6*R ≤ (0^2+1^2-1)/(0^2+1^2+1) ∧
      -6*R ≤ 2*0/(0^2+1^2+1) ∧
      (0^2+1^2-1)/(0^2+1^2+1)+2*0/(0^2+1^2+1) ≤ 12*R)
    norm_num
    exact hR.le
  have hgen (u : Base) (hu : κ u ∈ triangle R) : e (flatLift u) ∈ closedBall (e center) (600*R) := by
    have H := flatLift_distance_le ha ha₁ hδ.le hδ₁ e hdist u o
    have hd := triangle_diameter hR hR' hu ho
    change dist (e (flatLift u)) (e center) ≤ 2*dist u o at H
    exact mem_closedBall.mpr (by linarith only [H,hd])
  let S : Set M := {e (flatLift x),e (flatLift y),e (flatLift z)}
  have hinj : Function.Injective (fun w : Base => e (flatLift w)) := by
    intro w u h
    have H := congrArg (fun w : Domain => toCoordinates (w : XE)) (e.injective h)
    change toCoordinates (toCoordinates.symm ![w.re,w.im,0]) =
      toCoordinates (toCoordinates.symm ![u.re,u.im,0]) at H
    rw [toCoordinates.apply_symm_apply,toCoordinates.apply_symm_apply] at H
    apply Subtype.ext
    apply Complex.ext
    · exact congrFun H 0
    · exact congrFun H 1
  have hcard : S.ncard = 3 := by
    have hd : e (flatLift x) ∉ ({e (flatLift y),e (flatLift z)} : Set M) := by
      simp only [mem_insert_iff, mem_singleton_iff,not_or]
      exact ⟨fun h => hxy (hinj h), fun h => hxz (hinj h)⟩
    exact (ncard_insert_of_not_mem hd).trans
      (congrArg (· + 1) (ncard_pair (fun h => hyz (hinj h))))
  have hball : S ⊆ closedBall (e center) (600*R) := by
    intro s hs
    simp only [S,mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact hgen x hx
    · exact hgen y hy
    · exact hgen z hz
  refine ⟨x,y,z,named,hcard,hball,hleaf,fun m w hw => ?_⟩
  apply stage_height_le ha ha₁ hδ hδ₁ (by linarith only [hR₁]) (by positivity)
    e g hc hdist hchord hball _ hw
  intro s hs
  simp only [S,mem_insert_iff,mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> rw [e.symm_apply_apply] <;> exact flatLift_height _

theorem exists_bounded_triple_with_leaf_and_stage_bounds {a δ R : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hR : 0 < R) (hR₁ : R ≤ 1/100000)
    (e : Domain ≃ M) (g : Interpolation M) {K : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    (hdist : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (hchord : HasMinimizingChartChords a δ e g) :
    ∃ x y z : Base,
      let S : Set M := {e (flatLift x),e (flatLift y),e (flatLift z)}
      S.ncard = 3 ∧ S ⊆ closedBall (e center) (600*R) ∧
      (∀ p : Domain, radiusSq (toCoordinates p) ≤ (2*R)^2 →
        -(110*a*δ^2*R) ≤ toCoordinates p 2 → toCoordinates p 2 ≤ 0 →
        ∃ w ∈ stage g.interp S 2, dist (e p) w ≤ 670*a*δ^2*R) ∧
      (∀ m : ℕ, ∀ w ∈ stage g.interp S m,
        height (e.symm w) ≤ (15/8)*a*δ^2*(600*R)*Real.sqrt m) := by
  obtain ⟨x,y,z,_,h⟩ := named_bounded_triple ha ha₁ hδ hδ₁ hR hR₁ e g hc hs hcat hdist hchord
  exact ⟨x,y,z,h⟩

/-- The triple for the stopped-leaf fan also satisfies the stage height
bound. A radius of (600 R) works for all three lifted generators. -/
theorem exists_triple_with_leaf_and_stage_bounds {a δ R : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hR : 0 < R) (hR₁ : R ≤ 1/100000)
    (e : Domain ≃ M) (g : Interpolation M) {K : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    (hdist : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (hchord : HasMinimizingChartChords a δ e g) :
    ∃ x y z : Base,
      let S : Set M := {e (flatLift x),e (flatLift y),e (flatLift z)}
      (∀ p : Domain, radiusSq (toCoordinates p) ≤ (2*R)^2 →
        -(110*a*δ^2*R) ≤ toCoordinates p 2 → toCoordinates p 2 ≤ 0 →
        ∃ w ∈ stage g.interp S 2, dist (e p) w ≤ 670*a*δ^2*R) ∧
      (∀ m : ℕ, ∀ w ∈ stage g.interp S m,
        height (e.symm w) ≤ (15/8)*a*δ^2*(600*R)*Real.sqrt m) := by
  obtain ⟨x,y,z,_,_,hleaf,hstage⟩ :=
    exists_bounded_triple_with_leaf_and_stage_bounds ha ha₁ hδ hδ₁ hR hR₁
      e g hc hs hcat hdist hchord
  exact ⟨x,y,z,hleaf,hstage⟩

end
end KKM.OscillatoryChordHeight
