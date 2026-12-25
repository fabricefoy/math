import InterpolationGainData
import InterpolationSignedMidpoints
import InterpolationPowerStability

open scoped Classical
open Real Filter
open scoped Topology
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open Set MeasureTheory
open scoped Interval
local notation "I₀" => Set.Icc (0:ℝ) 1

open KKM KKM.OscillatoryMetric KKM.OscillatoryCollarSplit KKM.OscillatorySplitMinimization
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.GaussLemma KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.OscillatoryChordHeight KKM.ClippedChordHeight
open private eq_at_zero_of_deriv_zero from GaussLemma
open private conn deriv_along_axis height_dg affine_pair_deriv scale_dg scale_pair from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private sumSq verticalSum from OscillatorySplitMinimization

variable {a δ ell : ℝ} {q v : ℝ → X}
private abbrev J := Set.Icc (0:ℝ) 1

/-- The geometric data on an affinely parametrized minimizing chart chord. -/
structure ArcData (a δ ell : ℝ) (q v : ℝ → X) : Prop where
  amp : 0 < a
  period : 0 < δ
  short : δ ≤ 1
  len : 0 ≤ ell
  small : ell ≤ 1
  plate : ∀ t ∈ J, radiusSq (q t) < 1/16
  tiny : ∀ t ∈ J, q t 1*a*δ ≤ 1
  path : ∀ t ∈ J, HasDerivWithinAt q (v t) J t
  geo : ∀ t ∈ J, HasDerivWithinAt v (-(conn a δ).Γ (q t) (v t) (v t)) J t
  norm : ∀ t ∈ J, (conn a δ).g (q t) (v t) (v t) = ell^2

namespace ArcData
variable (H : ArcData a δ ell q v)
include H

lemma range_y (z) (hz : z ∈ J) : 1/2 ≤ q z 1 ∧ q z 1 ≤ 2 := by
  have h := H.plate z hz
  unfold radiusSq at h
  constructor <;> nlinarith [sq_nonneg (q z 0)]

lemma ypos (z) (hz : z ∈ J) : 0 < q z 1 := by linarith [(H.range_y z hz).1]

abbrev acc (a δ : ℝ) (q v : ℝ → X) (z : ℝ) := -(conn a δ).Γ (q z) (v z) (v z)

lemma dq (i : Fin 3) (r) (hr : r ∈ J) :
    HasDerivWithinAt (fun s => q s i) (v r i) J r :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (H.path r hr)

lemma dv (i : Fin 3) (r) (hr : r ∈ J) :
    HasDerivWithinAt (fun s => v s i) (acc a δ q v r i) J r :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r (H.geo r hr)

def data := affine_height_data H.amp.le H.period H.len H.ypos H.plate H.tiny H.path H.geo H.norm

lemma geodesic_equations (r) (hr : r ∈ J) :
    let p := (conn a δ).g (q 0) (v 0) (axis 2)
    let dd := acc a δ q v
    let k := a*δ*Real.cos (q r 0/δ)
    let y := q r 1
    (v r 0)^2+(v r 1)^2+(p*y^2)^2 = (y*ell)^2 ∧
    2*(v r 1)^2-y*dd r 1 = (y*ell)^2+y^3*p*k*v r 0 ∧
    y*dd r 0-2*v r 0*v r 1 = y^3*p*k*v r 1 := by
  have ha := H.amp.le
  have hδ := H.period
  have hell := H.len
  have hq := H.path
  have hv := H.geo
  have hs := H.norm
  have hy := H.ypos
  have hplateau := H.plate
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
    simp [potential,OscillatoryMetric.oscillation,cutoff_one _ (hplateau r hr).le] at H
    field_simp [(hy r hr).ne'] at H ⊢
    convert H using 1 <;> ring
  have hAy (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun s => a*δ^2*Real.sin (q s 0/δ))
        (a*δ*Real.cos (q r 0/δ)*v r 0) J r := by
    have H := ((Real.hasDerivAt_sin _).comp_hasDerivWithinAt r ((hq' 0 r hr).div_const δ)).const_mul (a*δ^2)
    convert H using 1
    field_simp [hδ.ne']
    ring
  have scale : 2*(v r 1)^2-q r 1*dd r 1 = (q r 1*ell)^2+
      (q r 1)^3*p*(a*δ*Real.cos (q r 0/δ))*v r 0 := by

    have hEL := affine_pair_deriv m (hy r hr) (hq r hr) (hv r hr) (axis 1)
    rw [show m.dg (q r) (axis 1) (v r) (v r) = _ from scale_dg a δ (hy r hr) (hplateau r hr)] at hEL
    have hpair (s) (hs : s ∈ J) :
        m.g (q s) (v s) (axis 1) =
          v s 1/(q s 1)^2+p*(a*δ^2*Real.sin (q s 0/δ)) := by
      rw [show m.g (q s) (v s) (axis 1) = _ from scale_pair a δ (q s) (v s),hp s hs]
      simp [potential,OscillatoryMetric.oscillation,cutoff_one _ (hplateau s hs).le,mul_assoc]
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
    exact hacc
  refine ⟨by rw [← hk r hr]; exact hE r hr,scale,?_⟩
  have hEL := affine_pair_deriv m (hy r hr) (hq r hr) (hv r hr) (axis 0)
  let Xpot (x : ℝ) := a*δ^2*(-(Real.sin (2*x/δ)/2))
  have ax (x) : HasDerivAt Xpot (-(a*δ*Real.cos (2*x/δ))) x := by
    convert (((((hasDerivAt_id' x).const_mul 2).div_const δ).sin.div_const 2).neg.const_mul
      (a*δ^2)) using 1
    field_simp [hδ.ne']
    ring
  have pair (s) (hs' : s ∈ J) :
      m.g (q s) (v s) (axis 0) = v s 0/(q s 1)^2+p*Xpot (q s 0) := by
    rw [← hp s hs']
    change metricPairing (metric 1 a δ) (q s) (v s) (axis 0) =
      v s 0 / _ + metricPairing (metric 1 a δ) (q s) (v s) (axis 2)*_
    rw [metric_bilinear,metric_bilinear]
    simp [axis,Pi.single_apply,potential,OscillatoryMetric.oscillation,cutoff_one _ (hplateau s hs').le,Xpot]
    ring
  have hy' := (hy r hr).ne'
  have dg : m.dg (q r) (axis 0) (v r) (v r) =
      2*p*(-(a*δ*Real.cos (2*q r 0/δ))*v r 0+a*δ*Real.cos (q r 0/δ)*v r 1) := by
    let u := v r
    let z := q r
    let B := fun w => Xpot w * u 0 + a*δ^2*Real.sin (w/δ)*u 1
    have dB := ((ax (z 0)).mul_const (u 0)).add
      ((((hasDerivAt_id' (z 0)).div_const δ).sin.const_mul (a*δ^2)).mul_const (u 1))
    have he : ∀ᶠ t : ℝ in 𝓝 0, radiusSq (z+t • axis 0) < 1/16 := by
      have hc : Continuous (fun t : ℝ => radiusSq (z+t • axis 0)) := by unfold radiusSq; fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa [z] using hplateau r hr)
    have dt : HasDerivAt (fun t => z 0+t) 1 (0:ℝ) := by simpa using (hasDerivAt_id' (0:ℝ)).const_add (z 0)
    have dB' := dB
    conv at dB' => rhs; rw [← add_zero (z 0)]
    have hf := ((((dB'.comp (0:ℝ) dt).const_add (u 2)).pow 2).const_add (u 0^2+u 1^2)).const_mul (1/(z 1)^2)
    apply (deriv_along_axis m (hy r hr) (axis 0) (v r)).unique
    have Hk : u 2+B (z 0) = p*(z 1)^2 := by
      convert hk r hr using 1
      unfold B Xpot u z ω form
      ring
    have hz : z 1 ≠ 0 := hy'
    have hw : HasDerivAt (fun t : ℝ => 1/(z 1)^2 *
        (u 0^2+u 1^2+(u 2+B (z 0+t))^2))
        (2*p*(-(a*δ*Real.cos (2*q r 0/δ))*v r 0+a*δ*Real.cos (q r 0/δ)*v r 1)) 0 := by
      convert hf using 1
      rw [mul_one]
      change _ = 1/(z 1)^2 * ((2:ℕ)*(u 2+B (z 0+0))^(2-1:ℕ) *
          (-(a*δ*Real.cos (2*z 0/δ))*u 0+a*δ^2*(Real.cos (z 0/δ)*(1/δ))*u 1))
      rw [add_zero,Hk]
      norm_num

      dsimp only [z,u] at hz ⊢
      field_simp [hy',hδ.ne']
      ring
    apply hw.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    change metricPairing (metric 1 a δ) (z+t • axis 0) u u = _
    rw [metric_bilinear]
    have hx : (z+t • axis (0:Fin 3)) 0 = z 0+t := by simp [axis,Pi.single_apply]
    have hyt : (z+t • axis (0:Fin 3)) 1 = z 1 := by simp [axis,Pi.single_apply]
    simp [B,Xpot,potential,OscillatoryMetric.oscillation,cutoff_one _ ht.le,hx,hyt]
    ring_nf
    simp
  rw [dg] at hEL
  have hEL' := hEL.congr_of_mem (fun s hs' => (pair s hs').symm) hr
  have hh := ((hv' 0 r hr).div ((hq' 1 r hr).pow 2) (pow_ne_zero _ hy')).add
    (((ax _).comp_hasDerivWithinAt r (hq' 0 r hr)).const_mul p)
  have hu := uniqueDiffOn_Icc zero_lt_one r hr
  have heq := (hh.derivWithin hu).symm.trans (hEL'.derivWithin hu)
  have hc : (dd r 0*(q r 1)-2*v r 0*v r 1)/(q r 1)^3 =
      p*(a*δ*Real.cos (q r 0/δ))*v r 1 := by
    field_simp [hy'] at heq ⊢
    apply mul_left_cancel₀ hy'
    linear_combination heq/2
  rw [div_eq_iff (pow_ne_zero _ hy')] at hc
  change q r 1 * dd r 0 - 2*v r 0*v r 1 = _
  rw [mul_comm (q r 1), hc]; ring

end ArcData
end Witness
end Excursion
