import InterpolationGeoActual
open scoped Classical
open Real Filter
open scoped Topology
noncomputable section
namespace Excursion
set_option maxHeartbeats 1300000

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
open private conn height_dg affine_pair_deriv from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private sumSq verticalSum from OscillatorySplitMinimization

variable {a δ ell : ℝ} {q v : ℝ → X}
private abbrev J := Set.Icc (0:ℝ) 1

namespace ArcData
variable (H : ArcData a δ ell q v)
include H

open KKM.InterpolationPowerStability KKM.OscillatoryHullSplit


open private W D from InterpolationGeoHeight

lemma normal_motion (ha1 : a ≤ 1) (htiny : δ ≤ 1/2) (r) (hr : r ∈ J) :
    |v r 2| ≤ 8*ell ∧ |acc a δ q v r 2| ≤ 16*ell^2 := by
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

  have he (s) (hs' : s ∈ J) : |p*(q s 1)^2| ≤ 2*ell := by
    have eq := (H.geodesic_equations s hs').1
    change (v s 0)^2+(v s 1)^2+(p*(q s 1)^2)^2 = _ at eq
    have hy' := H.ypos s hs'
    apply le_trans _ (mul_le_mul_of_nonneg_right (H.range_y s hs').2 hell)
    exact le_of_sq_le_sq (by rw [sq_abs];linarith only [eq,sq_nonneg (v s 0),sq_nonneg (v s 1)])
      (mul_nonneg hy'.le hell)
  obtain ⟨p',_,_,hn,hw,_⟩ := H.data
  have hrw : |ω r| ≤ 3*ell := by
    have hm := hw r hr
    rw [abs_div,abs_of_pos (hy r hr),div_le_iff₀ (hy r hr)] at hm
    have h₁ := mul_le_one₀ ha1 (sq_nonneg δ) (show δ^2 ≤ 1 by nlinarith [H.short])
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ hell)
      (H.range_y r hr).2 (hy r hr).le (by positivity)
    exact hm.trans (by linarith only [h₂])
  have hd : HasDerivWithinAt (fun t => v t 2+ω t) (D a δ q v r+acc a δ q v r 2) J r := by
    rw [add_comm]; exact (H.dv 2 r hr).add (H.form_jet r hr)
  have ht := (((H.dq 1 r hr).pow 2).const_mul p).congr hk (hk r hr)
  have heq := (uniqueDiffOn_Icc zero_lt_one r hr).eq_deriv _ hd ht
  have hdir := oscillatory_derivative_bound (s := Real.cos (q r 0/δ)) (L := 10) (θ := q r 0/δ)
    ha hδ H.short hell (by norm_num) (Real.abs_cos_le_one _) (H.controls r hr).1
    (H.controls r hr).2.1 (H.controls r hr).2.2.1 (H.controls r hr).2.2.2
  rw [show 2*(q r 0/δ) = 2*q r 0/δ by ring] at hdir
  have hdd : |D a δ q v r| ≤ 12*ell^2 := by
    apply hdir.trans
    have h := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hδ.le ha1).trans htiny) (sq_nonneg ell)
    linarith only [h,sq_nonneg ell]
  have ht' := mul_le_mul (he r hr) (hn r hr) (abs_nonneg _) (by positivity)
  rw [← abs_mul,show p*q r 1^2*(v r 1/q r 1) = p*(q r 1*v r 1) by
    have := hy r hr; field_simp;ring] at ht'
  rw [abs_le] at ht' hdd
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (he r hr),hk r hr,abs_le.mp hrw,hell]
  · apply abs_le.mpr
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at heq
    constructor <;> linarith only [ht',heq,hdd,sq_nonneg ell]

end ArcData
end Witness
end Excursion
