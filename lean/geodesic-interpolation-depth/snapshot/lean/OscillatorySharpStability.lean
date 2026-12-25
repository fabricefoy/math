import OscillatoryGlobalFlow
import InterpolationPowerStability

/-! The sharp almost-convexity examples in the oscillatory length metric. -/

open Filter Metric MeasureTheory ContinuousLinearMap
open Set hiding center
open scoped Topology unitInterval InnerProductSpace

namespace KKM.OscillatorySharpStability

open OscillatoryMetric OscillatoryCollarSplit OscillatoryChordHeight OscillatoryHadamard
open OscillatoryDepthLowerBound InterpolationPowerStability InterpolationSetStability
open InterpolationTreeClipping HullStageDescent ClippedChordHeight OscillatoryHullSplit
open NormalChartLength GaussLemma AmbientChartDistance ShortGeodesicChart CoordinateMetricJet
open OscillatoryKleinFan (Domain)
open private conn from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private affine_speed coord_norm_sq metric_continuous speed_eq sumSq verticalSum from OscillatorySplitMinimization
open private coord_abs ycoord speed_lower_global speed_upper_global
  straight near_straight_length le_curveLength lengthDist_nonneg from OscillatoryHadamard
open private center_y center_x flatLift_height from OscillatoryChordHeight
open private coord_abs_sub apex apex_coordinates apex_distance_le center_height
  HasBarrierSplit exists_barrier_split replay_from_apex from OscillatoryDepthLowerBound
open private hor from OscillatoryKleinFan

noncomputable section

set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

private abbrev J := Icc (0 : ℝ) 1
private abbrev V (z : Domain) : ℝ := ‖(z : XE)-(center : XE)‖^2

private theorem collar_acceleration_homogeneous {B a δ : ℝ}
    (hB : 0 ≤ B) (hΓ : ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
      ‖(conn a δ).Γ p v v‖ ≤ B)
    {p : XE} (hx : |toCoordinates p 0| ≤ 1/4) (hy : |toCoordinates p 1-1| ≤ 1/4)
    (v : XE) :
    ‖(lengthConnection a δ).Γ p v v‖ ≤ (2*B)*‖v‖^2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := (‖v‖)⁻¹ • toCoordinates v
  have hu : ‖u‖ ≤ 4 := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr fun i => by
    change |(‖v‖)⁻¹ * toCoordinates v i| ≤ 4
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact ((mul_le_mul_of_nonneg_left (coord_abs v i) (inv_nonneg.mpr hn.le)).trans_eq
      (inv_mul_cancel₀ hn.ne')).trans (by norm_num)
  have h := hΓ (toCoordinates p) u hx hy hu
  have he (i : Fin 3) : |toCoordinates ((lengthConnection a δ).Γ p v v) i| ≤ B*‖v‖^2 := by
    have hvu : toCoordinates v = ‖v‖ • u := by simp [u,smul_smul,hn.ne']
    change |(conn a δ).Γ (toCoordinates p) (toCoordinates v) (toCoordinates v) i| ≤ _
    rw [hvu]
    simp only [map_smul,smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hn.le]
    rw [← mul_assoc,← sq]
    have hh := norm_le_pi_norm ((conn a δ).Γ (toCoordinates p) u u) i
    rw [Real.norm_eq_abs] at hh
    exact (mul_le_mul_of_nonneg_left (hh.trans h)
      (sq_nonneg _)).trans_eq (mul_comm _ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [coord_norm_sq]
  have hh (i : Fin 3) : toCoordinates ((lengthConnection a δ).Γ p v v) i^2 ≤ (B*‖v‖^2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  change (toCoordinates ((lengthConnection a δ).Γ p v v) 0)^2+
    (toCoordinates ((lengthConnection a δ).Γ p v v) 1)^2+
    (toCoordinates ((lengthConnection a δ).Γ p v v) 2)^2 ≤ _
  nlinarith only [hh 0,hh 1,hh 2,sq_nonneg (B*‖v‖^2)]

/-- Metric speed controls the Euclidean speed, and the affine equation
gives a uniform acceleration bound quadratic in the metric speed. -/
theorem minimizing_chord_coordinate_bounds {a δ B : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hB : 0 ≤ B) (hΓ : ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
      ‖(conn a δ).Γ p v v‖ ≤ B) {x y : Domain}
    (P : ChartCurve (lengthConnection a δ).domain x y)
    (hP : ∀ t ∈ J, HasDerivWithinAt P.vel
      (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t)
    (hL : P.length (lengthConnection a δ).g = lengthDist a δ x y)
    (hnear : ∀ t ∈ J, dist (P.pos t) center ≤ 1/8) :
    ∀ t ∈ J, let ell := lengthDist a δ x y
      let acc := -(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)
      ell/8 ≤ ‖P.vel t‖ ∧ ‖P.vel t‖ ≤ 8*ell ∧
      ‖acc‖ ≤ 2*B*‖P.vel t‖^2 ∧ ‖acc‖ ≤ 128*B*ell^2 := by
  intro t ht
  let ell := lengthDist a δ x y
  have hspeed := (affine_speed P hP ht).trans hL
  have hell : 0 ≤ ell := by dsimp [ell]; rw [← hspeed]; positivity
  have hpos : 0 < ycoord (P.pos t) := P.mem ht
  have hx := (coord_abs_sub (P.pos t) center 0).trans (hnear t ht)
  have hy := (coord_abs_sub (P.pos t) center 1).trans (hnear t ht)
  rw [center_x,sub_zero] at hx
  rw [center_y] at hy
  have hlo : 1/2 ≤ ycoord (P.pos t) := by linarith only [(abs_le.mp hy).1]
  have hup : ycoord (P.pos t) ≤ 2 := by linarith only [(abs_le.mp hy).2]
  have hz₁ := speed_lower_global ha hδ hpos (P.vel t)
  have hz₂ := speed_upper_global ha hδ hpos (P.vel t)
  change _ ≤ √((lengthConnection a δ).g (P.pos t) (P.vel t) (P.vel t)) at hz₁
  change √((lengthConnection a δ).g (P.pos t) (P.vel t) (P.vel t)) ≤ _ at hz₂
  rw [hspeed] at hz₁ hz₂
  have h₁ : ell/8 ≤ ‖P.vel t‖ := by
    have H := (le_div_iff₀ hpos).mp hz₂
    nlinarith only [H,mul_le_mul_of_nonneg_left hlo hell]
  have h₂ : ‖P.vel t‖ ≤ 8*ell := by
    have H := (div_le_iff₀ (mul_pos (by norm_num) hpos)).mp hz₁
    nlinarith only [H,mul_le_mul_of_nonneg_right hup hell]
  have h₃ := collar_acceleration_homogeneous hB hΓ
    (hx.trans (by norm_num)) (hy.trans (by norm_num)) (P.vel t)
  rw [← norm_neg] at h₃
  exact ⟨h₁,h₂,h₃,h₃.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by positivity)).trans_eq (by ring))⟩

private theorem small_ball_coordinates {a δ D : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (hD : D < 1/64)
    {z : Domain} (hz : lengthDist a δ center z ≤ D) :
    ‖(z : XE)-(center : XE)‖ ≤ 8*D ∧ radiusSq (toCoordinates z) < 1/16 ∧ ycoord z ≤ 9/8 := by
  obtain ⟨P,_⟩ := PiecewiseCurve.exists_one_piece (straight a δ center z) (lengthConnection a δ).g
  have h := metric_ball_coordinates ha.1 ha.2 hδ.1 hδ.2 z ⟨P⟩ (hz.trans_lt hD)
  have H := coordinate_distance_lower ha.1 ha.2 hδ.1 hδ.2 center z
    (r := 1/8) (by norm_num) (by rw [center_y]; norm_num) ⟨P⟩
  rw [min_eq_right h.1.le,dist_eq_norm] at H
  change (1/8 : ℝ)*‖(z : XE)-(center : XE)‖ ≤ lengthDist a δ center z at H
  exact ⟨by linarith only [H,hz],h.2⟩

private theorem chart_quadratic_defect {a δ B : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hδ₀ : 0 < δ) (hB : 0 ≤ B)
    (hΓ : ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
      ‖(conn a δ).Γ p v v‖ ≤ B) {x y : Domain}
    (P : ChartCurve (lengthConnection a δ).domain x y)
    (hP : ∀ t ∈ J, HasDerivWithinAt P.vel
      (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t)
    (hL : P.length (lengthConnection a δ).g = lengthDist a δ x y)
    (hnear : ∀ t ∈ J, dist (P.pos t) center ≤ 1/8)
    (hplateau : ∀ t ∈ J, radiusSq (toCoordinates (P.pos t)) < 1/16)
    (hsmall : ∀ t ∈ J, ycoord (P.pos t)*a*δ ≤ 1)
    {t : ℝ} (ht : t ∈ J) :
    height ⟨P.pos t,P.mem ht⟩ ≤ (1-t)*height x+t*height y+
      ((19+3*(128*B))/2)*a*δ*t*(1-t)*(lengthDist a δ x y)^2 := by
  let ell := lengthDist a δ x y
  let L := 128*B
  let q := toCoordinates ∘ P.pos
  let v := toCoordinates ∘ P.vel
  let dd (r : ℝ) := -(conn a δ).Γ (q r) (v r) (v r)
  have hq (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt q (v r) J r :=
    toCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt r (P.deriv r hr)
  have hv (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt v (dd r) J r := by
    have H := toCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt r (hP r hr)
    change HasDerivWithinAt v (toCoordinates (-(toCoordinates.symm
      ((conn a δ).Γ (q r) (v r) (v r))))) J r at H
    simpa only [map_neg,toCoordinates.apply_symm_apply] using H
  have hspeed (r : ℝ) (hr : r ∈ J) : (conn a δ).g (q r) (v r) (v r) = ell^2 := by
    have H := (affine_speed P hP hr).trans hL
    change √((conn a δ).g (q r) (v r) (v r)) = ell at H
    rw [← H,Real.sq_sqrt]
    rw [show (conn a δ).g (q r) (v r) (v r) =
      metricPairing (metric 1 a δ) (q r) (v r) (v r) from rfl,metric_bilinear]
    simp only [← pow_two]
    positivity
  have hell : 0 ≤ ell := by dsimp [ell]; rw [← (affine_speed P hP ht).trans hL]; positivity
  have ha₀ := ha.1
  have hL₀ : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨p,hmo,hbase,hylog,hamp,hsign⟩ := affine_height_data ha.1 hδ₀ hell
    (fun r hr => P.mem hr) hplateau hsmall hq hv hspeed
  let ω (r : ℝ) := a*δ^2*form (q r 0) δ (v r 0) (v r 1)
  let dω (r : ℝ) := a*δ*directional (Real.cos (q r 0/δ)) (v r 0) (v r 1)+
    a*δ^2*(-(Real.sin (2*q r 0/δ)/2)*dd r 0+Real.sin (q r 0/δ)*dd r 1)
  have hq' (i : Fin 3) (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt (fun s => q s i) (v r i) J r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (hq r hr)
  have hv' (i : Fin 3) (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt (fun s => v s i) (dd r i) J r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (hv r hr)
  have hω (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt ω (dω r) J r := by
    have H := ((((hq' 0 r hr).const_mul 2).div_const δ).sin.div_const 2).neg.mul (hv' 0 r hr)
    have H' := (((hq' 0 r hr).div_const δ).sin).mul (hv' 1 r hr)
    convert (H.add H').const_mul (a*δ^2) using 1
    dsimp [dω]
    rw [show 2*q r 0/δ = 2*(q r 0/δ) by ring,Real.cos_two_mul]
    unfold directional
    field_simp [hδ₀.ne']
    ring
  obtain ⟨dF,hF,hDD,_⟩ := normalized_height_jet_within (p := p)
    (fun r hr => P.mem hr) (hq' 2) (hq' 1) (hv' 1) hω hmo
  let DD (r : ℝ) := ((2*(v r 1)^2-q r 1*dd r 1)/(q r 1)^2)*(q r 2/q r 1)
    -(dω r*q r 1-ω r*v r 1)/(q r 1)^2+(ω r/q r 1)*(v r 1/q r 1)
  have hB' : 0 ≤ (19+3*L)*a*δ*ell^2 := by
    have ha₀ := ha.1
    have hδ' := hδ.1
    positivity
  have hlow (r : ℝ) (hr : r ∈ J) (hFpos : 0 < q r 2/q r 1) :
      -((19+3*L)*a*δ*ell^2) ≤ DD r + 0 := by
    have hy : 0 < q r 1 := P.mem hr
    have hyc := (abs_le.mp ((coord_abs_sub (P.pos r) center 1).trans (hnear r hr)))
    rw [center_y] at hyc
    have hylo : 1/2 ≤ q r 1 := by change 1/2 ≤ ycoord (P.pos r); linarith only [hyc.1]
    have hyhi : q r 1 ≤ 2 := by change ycoord (P.pos r) ≤ 2; linarith only [hyc.2]
    have hxy (i : Fin 3) (hi : i = 0 ∨ i = 1) : |v r i| ≤ 2*ell := by
      rcases hi with rfl | rfl
      · exact (hbase r hr).1.trans (mul_le_mul_of_nonneg_right hyhi hell)
      · exact (hbase r hr).2.trans (mul_le_mul_of_nonneg_right hyhi hell)
    have hacc (i : Fin 3) : |dd r i| ≤ L*ell^2 := by
      have H := (minimizing_chord_coordinate_bounds ha hδ hB hΓ P hP hL hnear r hr).2.2.2
      have H' := coord_abs (-(lengthConnection a δ).Γ (P.pos r) (P.vel r) (P.vel r)) i
      simpa only [dd,q,v,Function.comp_apply,map_neg,toCoordinates.apply_symm_apply] using H'.trans H
    have hωb := oscillatory_derivative_bound (θ := q r 0/δ) ha.1 hδ₀ hδ.2 hell hL₀
      (Real.abs_cos_le_one (q r 0/δ)) (hxy 0 (Or.inl rfl)) (hxy 1 (Or.inr rfl)) (hacc 0) (hacc 1)
    have hdd : |dω r| ≤ (8+3*L/2)*a*δ*ell^2 := by
      rw [show 2*(q r 0/δ) = 2*q r 0/δ by ring] at hωb
      exact hωb
    have hdiv : |dω r/q r 1| ≤ 2*((8+3*L/2)*a*δ*ell^2) := by
      have hu : 1/q r 1 ≤ 2 := (div_le_iff₀ hy).mpr (by linarith only [hylo])
      rw [abs_div,abs_of_pos hy,div_eq_mul_inv,← one_div]
      exact (mul_le_mul hdd hu (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    have hrem : |2*(ω r/q r 1)*(v r 1/q r 1)| ≤ 3*a*δ*ell^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hh : |ω r/q r 1| ≤ (3/2)*a*δ^2*ell := hamp r hr
      have H := mul_le_mul (mul_le_mul_of_nonneg_left hh
        (show (0 : ℝ) ≤ 2 by norm_num)) (hylog r hr) (abs_nonneg _) (by positivity)
      change 2 * |ω r/q r 1| * |v r 1/q r 1| ≤ _ at H
      have H' := mul_le_mul_of_nonneg_left hδ.2 (show 0 ≤ 3*a*δ*ell^2 by positivity)
      linarith only [H,H']
    have hcoef : 0 ≤ ((2*(v r 1)^2-q r 1*dd r 1)/(q r 1)^2)*(q r 2/q r 1) :=
      mul_nonneg (div_nonneg (hsign r hr) (sq_nonneg _)) hFpos.le
    have he : DD r = ((2*(v r 1)^2-q r 1*dd r 1)/(q r 1)^2)*(q r 2/q r 1)
        -dω r/q r 1+2*(ω r/q r 1)*(v r 1/q r 1) := by
      dsimp only [DD]
      field_simp [hy.ne']
      ring
    rw [he]
    linarith only [hcoef,(abs_le.mp hdiv).2,(abs_le.mp hrem).1]
  have H := positive_part_chord_defect_within (M := 0) (Q := fun _ => 0) (dQ := fun _ => 0)
    le_rfl hB' hF hDD (fun r _ => hasDerivWithinAt_const r J 0) (fun _ _ => by simp) hlow ht
  change height ⟨P.pos t,P.mem ht⟩ ≤ (1-t)*max (toCoordinates (P.pos 0) 2/toCoordinates (P.pos 0) 1) 0+
    t*max (toCoordinates (P.pos 1) 2/toCoordinates (P.pos 1) 1) 0+_ at H
  rw [P.start,P.finish] at H
  exact H.trans_eq (by dsimp [height,L,ell]; ring)


private theorem coordinate_radius_along {q v acc : ℝ → XE} {ell : ℝ}
    (hq : ∀ t ∈ J, HasDerivWithinAt q (v t) J t)
    (hv : ∀ t ∈ J, HasDerivWithinAt v (acc t) J t)
    (hsmall : ∀ t ∈ J, 2*(‖q t-(center : XE)‖*‖acc t‖) ≤ ‖v t‖^2)
    (hspeed : ∀ t ∈ J, ell^2/64 ≤ ‖v t‖^2) (t : I) :
    ‖q t-(center : XE)‖^2 ≤ (1-(t : ℝ))*‖q 0-(center : XE)‖^2+
      (t : ℝ)*‖q 1-(center : XE)‖^2-(1/128 : ℝ)*((t : ℝ)*(1-(t : ℝ))*ell^2) := by
  let c := ell^2/128
  let F (r : ℝ) := ‖q r-(center : XE)‖^2-c*r^2
  let dF (r : ℝ) := 2*⟪q r-(center : XE), v r⟫_ℝ-2*c*r
  let ddF (r : ℝ) := 2*(⟪q r-(center : XE), acc r⟫_ℝ+‖v r‖^2)-2*c
  have hF (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt F (dF r) J r := by
    have hd := (hq r hr).sub_const (center : XE)
    have hpow : HasDerivWithinAt (fun s : ℝ => c*s^2) (2*c*r) J r := by
      convert (((hasDerivAt_id r).pow 2).const_mul c).hasDerivWithinAt using 1
      simp only [id_eq,Nat.cast_ofNat,pow_one,mul_one]
      ring
    simpa only [F,dF,real_inner_self_eq_norm_sq,real_inner_comm (v r) (q r-center),two_mul] using
      (hd.inner ℝ hd).sub hpow
  have hD (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt dF (ddF r) J r := by
    have H := ((((hq r hr).sub_const (center : XE)).inner ℝ (hv r hr)).const_mul 2).sub
      (((hasDerivAt_id r).const_mul (2*c)).hasDerivWithinAt)
    simpa only [dF,ddF,real_inner_self_eq_norm_sq,mul_one] using H
  have hDD (r : ℝ) (hr : r ∈ J) : 0 ≤ ddF r := by
    have h := (abs_le.mp (abs_real_inner_le_norm (q r-(center : XE)) (acc r))).1
    dsimp only [ddF,c]
    linarith only [h,hsmall r hr,hspeed r hr]
  have H := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (fun r hr => (hF r hr).continuousWithinAt)
    (fun r hr => (hF r (interior_subset hr)).mono interior_subset)
    (fun r hr => (hD r (interior_subset hr)).mono interior_subset)
    (fun r hr => hDD r (interior_subset hr))
  have H' := H.2 (show (0 : ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩)
    (show (1 : ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at H'
  dsimp [F,c] at H'
  linarith only [H']

set_option maxHeartbeats 7000000 in
/-- Both estimates apply to the ambient minimizing interpolation on the
shrunk metric ball. The coordinate radius has a quantitative convexity gain. -/
theorem ball_quadratic_bounds {a δ B D : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hB : 0 ≤ B)
    (hΓ : ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
      ‖(conn a δ).Γ p v v‖ ≤ B)
    (hD : D < 1/64) (hDB : 32*B*D ≤ 1) :
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    letI : Dist Domain := (lengthMetric ha hδ).toDist
    ∀ g : Interpolation Domain, HasMinimizingChartChords a δ (Equiv.refl Domain) g →
      QuadraticChordDefect g (closedBall center D) height (((19+3*(128*B))/2)*a*δ) ∧
      ChordPenalty g (closedBall center D) V (1/128) := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  intro g hch
  have H (x y : Domain) (hx : x ∈ closedBall center D) (hy : y ∈ closedBall center D) (t : I) :
      height (g.interp x y t) ≤ (1-(t : ℝ))*height x+(t : ℝ)*height y+
        ((19+3*(128*B))/2)*a*δ*(t : ℝ)*(1-(t : ℝ))*dist x y^2 ∧
      V (g.interp x y t) ≤ (1-(t : ℝ))*V x+(t : ℝ)*V y-(1/128 : ℝ)*((t : ℝ)*(1-(t : ℝ))*dist x y^2) := by
    obtain ⟨P,hP,hL,hpt⟩ := hch x y
    have hpts (r : I) : (⟨P.pos r,P.mem r.2⟩ : Domain) = g.interp x y r := hpt r
    have hb (r : ℝ) (hr : r ∈ J) : ‖P.pos r-(center : XE)‖ ≤ 8*D ∧
        radiusSq (toCoordinates (P.pos r)) < 1/16 ∧ ycoord (P.pos r) ≤ 9/8 := by
      have ht := g.mem_closedBall hx hy (⟨r,hr⟩ : I)
      have H : dist (g.interp x y ⟨r,hr⟩) center ≤ D := mem_closedBall.mp ht
      rw [dist_comm,← hpts ⟨r,hr⟩] at H
      have H' : lengthDist a δ center ⟨P.pos r,P.mem hr⟩ ≤ D := H
      exact small_ball_coordinates ha hδ hD (z := ⟨P.pos r,P.mem hr⟩) H'
    have hnear (r : ℝ) (hr : r ∈ J) : dist (P.pos r) center ≤ 1/8 := by
      rw [dist_eq_norm]
      exact (hb r hr).1.trans (by linarith only [hD])
    have hsmall (r : ℝ) (hr : r ∈ J) : ycoord (P.pos r)*a*δ ≤ 1 := by
      have hypos : 0 < ycoord (P.pos r) := P.mem hr
      have H := mul_le_mul ((hb r hr).2.2) ha.2 ha.1 (by norm_num : (0 : ℝ) ≤ 9/8)
      have H' := mul_le_mul H hδ₁ hδ.1 (by norm_num : (0 : ℝ) ≤ (9/8)*1)
      linarith only [H']
    have hL' : P.length (lengthConnection a δ).g = lengthDist a δ x y := hL
    have hquad := chart_quadratic_defect ha hδ hδ₀ hB hΓ P hP hL' hnear
      (fun r hr => (hb r hr).2.1) hsmall t.2
    have hkin := minimizing_chord_coordinate_bounds ha hδ hB hΓ P hP hL' hnear
    let acc (r : ℝ) := -(lengthConnection a δ).Γ (P.pos r) (P.vel r) (P.vel r)
    have hsmall' (r : ℝ) (hr : r ∈ J) : 2*(‖P.pos r-(center : XE)‖*‖acc r‖) ≤ ‖P.vel r‖^2 := by
      have H := mul_le_mul (hb r hr).1 (hkin r hr).2.2.1 (norm_nonneg _)
        ((norm_nonneg _).trans (hb r hr).1)
      calc
        _ ≤ 2*((8*D)*(2*B*‖P.vel r‖^2)) := mul_le_mul_of_nonneg_left H (by norm_num)
        _ = (32*B*D)*‖P.vel r‖^2 := by ring
        _ ≤ ‖P.vel r‖^2 := mul_le_of_le_one_left (sq_nonneg _) hDB
    have hspeed (r : ℝ) (hr : r ∈ J) : (lengthDist a δ x y)^2/64 ≤ ‖P.vel r‖^2 := by
      have H := pow_le_pow_left₀ (div_nonneg (lengthDist_nonneg a δ x y)
        (by norm_num)) (hkin r hr).1 2
      simpa only [div_pow,show (8 : ℝ)^2 = 64 by norm_num] using H
    have hpen := coordinate_radius_along P.deriv hP hsmall' hspeed t
    have hpos : P.pos t = (g.interp x y t : XE) := congrArg Subtype.val (hpts t)
    rw [hpts t] at hquad
    rw [hpos,P.start,P.finish] at hpen
    exact ⟨hquad,hpen⟩
  exact ⟨fun x hx y hy t => (H x y hx hy t).1,fun x hx y hy t => (H x y hx hy t).2⟩


private def verticalPoint (b : OscillatoryKleinFan.Base) (h : ℝ) : Domain :=
  ⟨toCoordinates.symm ![b.re,b.im,h],by simpa only [toCoordinates.apply_symm_apply] using b.im_pos⟩

private def baseRadius (b : OscillatoryKleinFan.Base) : ℝ := b.re^2+(b.im-1)^2

private theorem verticalPoint_radius (b : OscillatoryKleinFan.Base) (h : ℝ) :
    V (verticalPoint b h) = baseRadius b+h^2 := by
  unfold V
  rw [coord_norm_sq]
  simp only [baseRadius,verticalPoint,map_sub,toCoordinates.apply_symm_apply,
    Pi.sub_apply,center_x,center_y,center_height]
  simp [Matrix.cons_val_succ]

private theorem verticalPoint_height (b : OscillatoryKleinFan.Base) (h : ℝ) :
    height (verticalPoint b h) = max (h/b.im) 0 := by
  simp only [height,verticalPoint,toCoordinates.apply_symm_apply]
  rfl

private theorem verticalPoint_self (z : Domain) :
    verticalPoint (hor z z.2) (toCoordinates z 2) = z := by
  apply Subtype.ext
  apply toCoordinates.injective
  rw [show toCoordinates (verticalPoint (hor z z.2) (toCoordinates z 2) : XE) =
    ![toCoordinates z 0,toCoordinates z 1,toCoordinates z 2] from
      toCoordinates.apply_symm_apply _]
  funext i
  fin_cases i <;> rfl

private theorem verticalPoint_dist_le (a δ : ℝ) (b : OscillatoryKleinFan.Base) (h e : ℝ)
    (he : 0 ≤ e) : lengthDist a δ (verticalPoint b h) (verticalPoint b (h-b.im*e)) ≤ e := by
  let P := straight a δ (verticalPoint b h) (verticalPoint b (h-b.im*e))
  have H := le_curveLength P
  refine H.trans_eq ?_
  unfold ChartCurve.length
  have hh (r : ℝ) : √((lengthConnection a δ).g (P.pos r) (P.vel r) (P.vel r)) = e := by
    have hq : toCoordinates (P.pos r) = ![b.re,b.im,h-r*(b.im*e)] := by
      change toCoordinates ((verticalPoint b h : XE)+
        r • ((verticalPoint b (h-b.im*e) : XE)-(verticalPoint b h : XE))) = _
      rw [map_add,map_smul,map_sub]
      simp only [verticalPoint,toCoordinates.apply_symm_apply]
      funext i
      fin_cases i <;> simp [Matrix.cons_val_succ]
      all_goals ring
    have hv : toCoordinates (P.vel r) = ![0,0,-(b.im*e)] := by
      change toCoordinates ((verticalPoint b (h-b.im*e) : XE)-(verticalPoint b h : XE)) = _
      rw [map_sub]
      simp only [verticalPoint,toCoordinates.apply_symm_apply]
      funext i
      fin_cases i <;> simp [Matrix.cons_val_succ]
    change √((conn a δ).g (toCoordinates (P.pos r)) (toCoordinates (P.vel r)) (toCoordinates (P.vel r))) = e
    rw [hq,hv,speed_eq a δ (show 0 < (![b.re,b.im,h-r*(b.im*e)] : X) 1 from b.im_pos)]
    simp [sumSq,verticalSum,Matrix.cons_val_succ,Real.sqrt_sq_eq_abs,abs_of_nonneg he,
      abs_mul,abs_of_pos b.im_pos,b.im_pos.ne']
  simp_rw [hh]
  simp

private theorem actual_vertical_correction {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {μ cap : ℝ} (hμ : 0 ≤ μ) :
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    letI : Dist Domain := (lengthMetric ha hδ).toDist
    let U := {x : Domain | V x ≤ cap}
    let G := fun x : Domain => penalizedHeight μ (height x) (V x)
    ∀ x ∈ U, ∃ y ∈ sublevel U G (μ*cap), dist x y ≤ max (G x-μ*cap) 0 := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  apply correction_to_sublevel hμ le_rfl verticalPoint (fun b => b.im) baseRadius
  · intro x hx
    refine ⟨hor x x.2,toCoordinates x 2,(verticalPoint_self x).symm,?_⟩
    rwa [← verticalPoint_radius,verticalPoint_self]
  · intro b h hh
    exact (verticalPoint_radius b h).trans_le hh
  · exact fun b => b.im_pos
  · exact fun b h _ => verticalPoint_height b h
  · exact fun b h _ => verticalPoint_radius b h
  · exact fun b h e he _ => verticalPoint_dist_le a δ b h e he

private theorem coordinate_dist_upper_local {a δ D : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hD : D < 1/64) {x y : Domain} (hx : lengthDist a δ center x ≤ D)
    (hy : lengthDist a δ center y ≤ D) :
    dist (x : XE) y ≤ 8*lengthDist a δ x y := by
  have hx₁ := (small_ball_coordinates ha hδ hD hx).1
  have hy₁ := (small_ball_coordinates ha hδ hD hy).1
  have hcoord : dist (y : XE) x ≤ 1/2 := by
    have H := dist_triangle (y : XE) center x
    have h₁ : dist (y : XE) center ≤ 8*D := by rwa [dist_eq_norm]
    have h₂ : dist (center : XE) x ≤ 8*D := by rwa [dist_comm,dist_eq_norm]
    linarith only [H,h₁,h₂,hD]
  have hxc : ycoord x+1/2 ≤ 2 := by
    have H := (abs_le.mp (coord_abs_sub x center 1)).2
    rw [center_y,dist_eq_norm] at H
    linarith only [H,hD,hx₁]
  obtain ⟨P,_⟩ := PiecewiseCurve.exists_one_piece (straight a δ x y) (lengthConnection a δ).g
  have H := coordinate_distance_lower ha.1 ha.2 hδ.1 hδ.2 x y (r := 1/2) (by norm_num) hxc ⟨P⟩
  rw [min_eq_right hcoord,dist_comm (↑y : XE)] at H
  change (1/8 : ℝ)*dist (x : XE) y ≤ lengthDist a δ x y at H
  linarith only [H]

private theorem radius_lipschitz {a δ D : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hD : D < 1/64) {x y : Domain} (hx : lengthDist a δ center x ≤ D)
    (hy : lengthDist a δ center y ≤ D) :
    |V x - V y| ≤ 2*lengthDist a δ x y := by
  have hx₁ := (small_ball_coordinates ha hδ hD hx).1
  have hy₁ := (small_ball_coordinates ha hδ hD hy).1
  have hx₂ : ‖(x : XE)-(center : XE)‖+‖(y : XE)-(center : XE)‖ ≤ 1/4 := by
    linarith only [hx₁,hy₁,hD]
  have hxy : |‖(x : XE)-(center : XE)‖-‖(y : XE)-(center : XE)‖| ≤ dist (x : XE) y := by
    have H := abs_norm_sub_norm_le ((x : XE)-(center : XE)) ((y : XE)-(center : XE))
    rwa [sub_sub_sub_cancel_right,← dist_eq_norm] at H
  let u := ‖(x : XE)-(center : XE)‖
  let v := ‖(y : XE)-(center : XE)‖
  change |u^2-v^2| ≤ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ u+v by dsimp [u,v]; positivity)]
  have h₁ : |u-v| ≤ 8*lengthDist a δ x y :=
    hxy.trans (coordinate_dist_upper_local ha hδ hD hx hy)
  calc
    _ ≤ (1/4)*(8*lengthDist a δ x y) :=
      mul_le_mul hx₂ h₁ (abs_nonneg _) (by norm_num)
    _ = 2*lengthDist a δ x y := by ring


private theorem normalized_witness {a δ R B b κ C lam R₀ q : ℝ}
    (ha : a ∈ J) (ha₀ : 0 < a) (hδ : δ ∈ J) (hδ₀ : 0 < δ)
    (hδR : δ ≤ R) (hR₀ : R ≤ R₀) (hR₁ : R ≤ 1/100000) (hbR : b*R ≤ 1)
    (hB : 0 ≤ B) (hΓ : ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
      ‖(conn a δ).Γ p v v‖ ≤ B)
    (hD : 38400*R < 1/64) (hDB : 32*B*(38400*R) ≤ 1)
    (hSplit : HasBarrierSplit lam b R₀) (hlam : 0 < lam) (hb : 0 < b)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκb : κ*(4800:ℝ)^2 ≤ b/4)
    (hsmall : 24*670*δ ≤ b*R/4)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hC : 0 ≤ C)
    (hC₁ : 225/(256*κ*(1/128)) ≤ C) (hC₂ : ((19+3*(128*B))/2)/4 ≤ C) :
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    letI : Dist Domain := (lengthMetric ha hδ).toDist
    letI : TopologicalSpace Domain := (lengthMetric ha hδ).toUniformSpace.toTopologicalSpace
    ∀ (g : Interpolation Domain), SquareComparison g 2 → EndpointSpeed g → CatZeroVertexComparison g →
      HasMinimizingChartChords a δ (Equiv.refl Domain) g →
      ∃ A : Set Domain, IsCompact A ∧ A.Nonempty ∧
        (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 76800*R) ∧
        ∃ z ∈ hull g.interp A, b*a*δ*R^2/(2*26) ≤ infDist z A ∧
          ∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (g.interp x y t) A ≤ C*a*δ^(3-q)*(dist x y)^q := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  letI : TopologicalSpace Domain := (lengthMetric ha hδ).toUniformSpace.toTopologicalSpace
  letI : ProperSpace Domain := lengthMetric_proper ha hδ
  intro g hs hend hcat hch
  let D := 38400*R
  let cap := (4800*R)^2
  let μ := κ*a*δ
  let W : Set Domain := closedBall center D
  let U : Set Domain := {x | V x ≤ cap}
  let G (x : Domain) := penalizedHeight μ (height x) (V x)
  let A := sublevel U G (μ*cap)
  have hR : 0 < R := hδ₀.trans_le hδR
  have hδ₁ : δ ≤ 1/2 := by linarith only [hδR,hR₁]
  have hmu0 : 0 ≤ μ := by dsimp [μ]; positivity
  have hmu1 : μ ≤ 1 := by
    exact mul_le_one₀ (mul_le_one₀ hκ₁ ha.1 ha.2) hδ.1 hδ.2
  have hdist := hasLengthDistance ha hδ
  obtain ⟨x,y,w,hcard,hball,hleaf,_⟩ := exists_bounded_triple_with_leaf_and_stage_bounds
    ha.1 ha.2 hδ₀ hδ₁ hR hR₁ (Equiv.refl Domain) g hs hend hcat hdist hch
  let S : Set Domain := {OscillatoryKleinFan.flatLift x,OscillatoryKleinFan.flatLift y,OscillatoryKleinFan.flatLift w}
  have hS : S.Nonempty := ⟨OscillatoryKleinFan.flatLift x,by simp [S]⟩
  have hzero (z : Domain) (hz : z ∈ S) : height z ≤ 0 := by
    simp only [S,mem_insert_iff,mem_singleton_iff] at hz
    have help (u : OscillatoryKleinFan.Base) : height (OscillatoryKleinFan.flatLift u) ≤ 0 := by
      unfold height
      rw [flatLift_height,zero_div,max_self]
    rcases hz with rfl | rfl | rfl
    · exact help x
    · exact help y
    · exact help w
  have hSU : S ⊆ U := by
    intro z hz
    have Hb : dist z center ≤ 600*R := mem_closedBall.mp (hball hz)
    have Hb' : lengthDist a δ center z ≤ 600*R := by rwa [dist_comm] at Hb
    have H := (small_ball_coordinates ha hδ (by linarith only [hR₁] : 600*R < 1/64) Hb').1
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [H]) 2
  have hUW : U ⊆ W := by
    intro z hz
    have H : ‖(z : XE)-(center : XE)‖ ≤ 4800*R :=
      le_of_sq_le_sq hz (by positivity)
    have H' : dist (center : XE) z ≤ 4800*R := by rwa [dist_comm,dist_eq_norm]
    have hy : ycoord center = 1 := center_y
    have hnear := near_straight_length ha hδ center z
      (by rw [hy]; linarith only [H',hR₁] : dist (center : XE) z ≤ ycoord center/2)
    change dist z center ≤ D
    rw [dist_comm z center]
    change lengthDist a δ center z ≤ D
    rw [hy,div_one] at hnear
    change lengthDist a δ center z ≤ 8*dist (center : XE) z at hnear
    exact hnear.trans (by dsimp [D]; linarith only [H'])
  obtain ⟨hquad,hpen⟩ := ball_quadratic_bounds ha hδ hδ₀ hδ₁ hB hΓ hD hDB g hch
  have hClosed : SegmentClosed g.interp U := by
    intro u hu v hv t
    have H := hpen u (hUW hu) v (hUW hv) t
    have hu' : V u ≤ cap := hu
    have hv' : V v ≤ cap := hv
    have hd := mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr t.2.2)
    have he := mul_le_mul_of_nonneg_left hv' t.2.1
    change V (g.interp u v t) ≤ cap
    have hn : 0 ≤ (1/128 : ℝ)*((t : ℝ)*(1-(t : ℝ))*dist u v^2) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) (sq_nonneg _))
    linarith only [H,hd,he,hn]
  have hcU : IsCompact U := by
    have hV : Continuous V := by
      have hcoe : Continuous (fun x : Domain => (x : XE)) := continuous_subtype_val
      exact ((hcoe.sub continuous_const).norm.pow 2)
    exact (isCompact_closedBall center D).of_isClosed_subset
      (isClosed_le hV continuous_const) hUW
  have hLip (u : Domain) (hu : u ∈ U) (v : Domain) (hv : v ∈ U) :
      |height u-height v| ≤ 24*dist u v :=
    height_lipschitz ha.1 ha.2 hδ.1 hδ.2 hD (Equiv.refl Domain) g hdist hch (hUW hu) (hUW hv)
  have hLipG (u : Domain) (hu : u ∈ U) (v : Domain) (hv : v ∈ U) :
      |G u-G v| ≤ 26*dist u v := by
    have hf (z : Domain) (hz : z ∈ U) : lengthDist a δ center z ≤ D := by
      have H : dist z center ≤ D := mem_closedBall.mp (hUW hz)
      rw [dist_comm] at H
      exact H
    have H := radius_lipschitz ha hδ hD (hf u hu) (hf v hv)
    change |V u-V v| ≤ 2*dist u v at H
    rw [show G u-G v = (height u-height v)+μ*(V u-V v) by dsimp [G,penalizedHeight]; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hmu0]
    have hn : 0 ≤ 2*dist u v := by positivity
    have h := (mul_le_mul_of_nonneg_left H hmu0).trans (mul_le_of_le_one_left hn hmu1)
    linarith only [h,hLip u hu v hv]
  have hcG : ContinuousOn G U := by
    have hc (i : Fin 3) : Continuous (fun z : Domain => toCoordinates (z : XE) i) :=
      (continuous_apply i).comp (toCoordinates.continuous.comp continuous_subtype_val)
    have hheight : Continuous height :=
      ((hc 2).div (hc 1) (fun z => z.2.ne')).max continuous_const
    have hcoe : Continuous (fun x : Domain => (x : XE)) := continuous_subtype_val
    have hV : Continuous V := ((hcoe.sub continuous_const).norm.pow 2)
    exact (hheight.add (continuous_const.mul hV)).continuousOn
  obtain ⟨N,z,hz,hreplay⟩ := replay_from_apex hSplit hlam hb ha₀ ha.2 hδ₀ hδR hR₀
    (Equiv.refl Domain) g hs hend hdist hch hleaf
  let p := apex (b*a*δ*R^2)
  have hH : 0 ≤ b*a*δ*R^2 := by positivity
  have hpD : dist p center ≤ R := by
    have H := apex_distance_le (Equiv.refl Domain) hdist (b*a*δ*R^2)
    rw [abs_of_nonneg hH] at H
    have H' := mul_le_one₀ (mul_le_one₀ hbR ha.1 ha.2) hδ.1 hδ.2
    change dist p center ≤ R
    calc
      _ ≤ b*a*δ*R^2 := H
      _ = ((b*R)*a*δ)*R := by ring
      _ ≤ R := mul_le_of_le_one_left hR.le H'
  have hp : p ∈ U := by
    have hp' : lengthDist a δ center p ≤ R := by rwa [dist_comm] at hpD
    have Hp := (small_ball_coordinates ha hδ (by linarith only [hR₁] : R < 1/64) hp').1
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [Hp,hR.le]) 2
  have hHp : b*a*δ*R^2 ≤ height p := by
    unfold height p
    rw [apex_coordinates]
    simp [Matrix.cons_val_succ]
  have hT : κ*cap ≤ b*R^2/4 := by
    dsimp [cap]
    nlinarith only [mul_le_mul_of_nonneg_right hκb (sq_nonneg R)]
  obtain ⟨hSA,hzA,hgap⟩ := deep_witness_gap (g := g) (f := height) (V := V) ha.1 hδ.1
    hR.le (by norm_num : 0 ≤ (24 : ℝ)) (by norm_num : 0 < (26 : ℝ)) hκ.le hS hSU hClosed
    hzero (fun u hu => ⟨sq_nonneg _,hu⟩) hsmall hT hLip hLipG hp hHp hz hreplay
  have hdef := sublevel_power_defect (g := g) (f := height) (V := V) (T := μ*cap)
    ha₀ hδ₀ hκ (by norm_num : 0 < (1/128 : ℝ)) hq hq₂ hC hC₁ hC₂
    (fun u hu v hv t => by
      have H := linear_chord_defect ha.1 ha.2 hδ₀ hδ₁ hD (Equiv.refl Domain) g hdist hch
      exact H u (hUW hu) v (hUW hv) t)
    (fun u hu v hv t => hquad u (hUW hu) v (hUW hv) t)
    (fun u hu v hv t => hpen u (hUW hu) v (hUW hv) t) hClosed
    (actual_vertical_correction ha hδ hmu0)
  refine ⟨A,compact_sublevel hcU hcG,hS.mono hSA,?_,z,hzA,hgap,hdef⟩
  intro u hu v hv
  have H := dist_triangle u center v
  rw [dist_comm center v] at H
  have hu' := mem_closedBall.mp (hUW hu.1)
  have hv' := mem_closedBall.mp (hUW hv.1)
  dsimp only [W,D] at hu' hv'
  linarith only [H,hu',hv']


/-- Compact almost convex sets in the actual pinched oscillatory metric
attain the sharp exponent, with one constant for every power in [0,2]. -/
theorem sharp_power_stability_lower_bound :
    ∃ c > (0 : ℝ), ∀ (q K D ε : ℝ), 0 ≤ q → q ≤ 2 →
      ∀ (hK : 0 < K), 0 < D → K*D^2 ≤ 1 → 0 < ε → ε ≤ K*D^(3-q) →
      let s := Real.sqrt (2/K)
      let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
      ∃ (a δ : ℝ) (ha : a ∈ J) (hδ : δ ∈ J), 0 < a ∧ 0 < δ ∧
        SectionalPinching s a δ K hs ∧
        ∃ g : @Interpolation Domain (lengthMetric ha hδ),
          let d := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
          letI : MetricSpace Domain := d
          letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
          letI : Dist Domain := d.toDist
          letI : TopologicalSpace Domain := d.toUniformSpace.toTopologicalSpace
          let G := @depthRescaledInterpolation Domain (lengthMetric ha hδ) g s hs
          (∀ p z : Domain, dist p z =
            piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p z) ∧
          EndpointSpeed G ∧
          ∃ A : Set Domain, IsCompact A ∧ A.Nonempty ∧ diam A ≤ D ∧
            (∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (G.interp x y t) A ≤ ε*(dist x y)^q) ∧
            ∃ z ∈ hull G.interp A, c*stabilityGapScale q K D ε ≤ infDist z A ∧
              c*stabilityGapScale q K D ε ≤ hausdorffDist A (closure (hull G.interp A)) := by
  obtain ⟨lam,b,R₀,hlam,hb,hR₀,hSplit⟩ := exists_barrier_split
  obtain ⟨B,hB₄,hΓ⟩ := collar_acceleration_bound
  obtain ⟨a₀,ha₀,hpin⟩ := sectional_pinching
  obtain ⟨a₁,ha₁,hcmp⟩ := oscillatory_global_comparisons
  let a := min a₀ (min a₁ 1)
  have ha : 0 < a := lt_min ha₀ (lt_min ha₁ zero_lt_one)
  have ha' : a ∈ J := ⟨ha.le,(min_le_right _ _).trans (min_le_right _ _)⟩
  have hB : 0 < B := (by norm_num : 0 < (4 : ℝ)).trans_le hB₄
  let κ := min 1 (b/(4*4800^2))
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκb : κ*(4800:ℝ)^2 ≤ b/4 := by
    have H : κ ≤ b/(4*4800^2) := min_le_right _ _
    have H' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4*4800^2)).mp H
    linarith only [H']
  let C₁ := 225/(256*κ*(1/128))
  let C₂ := ((19+3*(128*B))/2)/4
  let C := max C₁ C₂
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  let ρ := min R₀ (min (1/100000) (min (1/b) (min (1/4915200) (min (1/(32*B*38400)) (1/76800)))))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρR : ρ ≤ R₀ := min_le_left _ _
  have hρsmall : ρ ≤ 1/100000 := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ 1/b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρD : ρ ≤ 1/4915200 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρDB : ρ ≤ 1/(32*B*38400) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρdiam : ρ ≤ 1/76800 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let θ := min 1 (min (b/(4*24*670)) (1/(C*a)))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθb : θ ≤ b/(4*24*670) := (min_le_right _ _).trans (min_le_left _ _)
  have hθC : θ ≤ 1/(C*a) := (min_le_right _ _).trans (min_le_right _ _)
  let c := b*a*θ*ρ^3/(4*26)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro q K D ε hq hq₂ hK hD hKD hε hεQ
  dsimp only
  let s := Real.sqrt (2/K)
  let R := ρ*D/s
  let r := (ε/(K*D^(3-q)))^(stabilityExponent q)
  let δ := θ*R*r
  obtain ⟨hs,hsq,hR,hRρ⟩ := depth_scale_parameters hK hD hρ (le_rfl : ρ ≤ ρ) hKD
  change 0 < s at hs
  change s^2 = 2/K at hsq
  change 0 < R at hR
  change R ≤ ρ at hRρ
  obtain ⟨hr,hr₁,_,_⟩ := stability_power_parameter hq₂ hK hD hε hεQ
  change 0 < r at hr
  change r ≤ 1 at hr₁
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδθ : δ ≤ θ*R := mul_le_of_le_one_right (mul_nonneg hθ.le hR.le) hr₁
  have hδR : δ ≤ R := hδθ.trans (mul_le_of_le_one_left hR.le hθ₁)
  have hR₁ := hRρ.trans hρsmall
  have hδ' : δ ∈ J := ⟨hδ.le,by linarith only [hδR,hR₁]⟩
  have hbR : b*R ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp (hRρ.trans hρb)
  have hDB : 32*B*(38400*R) ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 32*B*38400)).mp (hRρ.trans hρDB)
    linarith only [H]
  have hsmall : 24*670*δ ≤ b*R/4 := by
    have H := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by norm_num : 0 < (4*24*670 : ℝ))).mp hθb) hR.le
    linarith only [H,mul_le_mul_of_nonneg_left hδθ (by norm_num : 0 ≤ (24*670 : ℝ))]
  have hρdiam' : 76800*ρ ≤ 1 := by linarith only [hρdiam]
  have hθρ : 0 < θ*ρ := mul_pos hθ hρ
  have hρ₁ : ρ ≤ 1 := by linarith only [hρsmall]
  have hθρ₁ : θ*ρ ≤ 1 := mul_le_one₀ hθ₁ hρ.le hρ₁
  have hbudget : C*a*(θ*ρ)^(3-q)/2 ≤ 1 := by
    apply uniform_power_budget hq₂ hθρ hθρ₁ (by positivity)
    have H := (le_div_iff₀ (mul_pos hC ha)).mp hθC
    have H' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hθ.le hρ₁) (mul_nonneg hC.le ha.le)
    linarith only [H,H']
  letI : MetricSpace Domain := lengthMetric ha' hδ'
  letI : PseudoMetricSpace Domain := (lengthMetric ha' hδ').toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha' hδ').toDist
  letI : TopologicalSpace Domain := (lengthMetric ha' hδ').toUniformSpace.toTopologicalSpace
  obtain ⟨g,hch,hend,hcat,_,hcomp⟩ := hcmp a δ ha' hδ'
    ((min_le_right _ _).trans (min_le_left _ _)) hδ
  obtain ⟨A,hAc,hA,hdiam,z,hz,hgap,hdef⟩ := normalized_witness ha' ha hδ' hδ hδR
    (hRρ.trans hρR) hR₁ hbR hB.le (hΓ a δ ha.le ha'.2 hδ hδ'.2)
    (by linarith only [hRρ.trans hρD]) hDB hSplit hlam hb hκ (min_le_left _ _) hκb hsmall
    hq hq₂ hC.le (le_max_left _ _) (le_max_right _ _) g hcomp hend hcat hch
  have hreal := power_stability_rescaled (g := g) (D₁ := 76800) (L := 26)
    (C := C) (ρ := ρ) (θ := θ) (R := R) (ε := ε) (q := q)
    hq₂ hs hK hD hρ hθ hε hεQ hsq rfl hρdiam' rfl hbudget hAc hA hdiam hz hgap hdef
  obtain ⟨hAc',hdiam',hz',hgap',hdef'⟩ := hreal
  have hlength := rescaled_length_distance hs (Equiv.refl Domain) g (hasLengthDistance ha' hδ') hch
  refine ⟨a,δ,ha',hδ',ha,hδ,hpin a δ K ha.le (min_le_left _ _) hδ hδ'.2 hK,g,?_,?_,A,?_,hA,?_,?_,z,?_,?_,?_⟩
  · exact hlength
  · intro x y t
    constructor
    · change s*dist (g.interp x y t) x = (t : ℝ)*(s*dist x y)
      rw [(hend x y t).1]
      ring
    · change s*dist (g.interp x y t) y = (1-(t : ℝ))*(s*dist x y)
      rw [(hend x y t).2]
      ring
  · exact hAc'
  · exact hdiam'
  · exact hdef'
  · exact hz'
  · exact hgap'
  · let d := @depthRescaledMetric Domain (lengthMetric ha' hδ') s hs
    letI : MetricSpace Domain := d
    letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
    letI : Dist Domain := d.toDist
    letI : TopologicalSpace Domain := d.toUniformSpace.toTopologicalSpace
    exact hull_gap_le_hausdorff hA (fun x hx y hy => (dist_le_diam_of_mem hAc'.isBounded hx hy).trans hdiam')
      hz' hgap'

end
end KKM.OscillatorySharpStability
