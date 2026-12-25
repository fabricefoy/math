import InterpolationGeoVelocity
import InterpolationGeoFraction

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
open private conn from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private sumSq verticalSum from OscillatorySplitMinimization

variable {a δ ell : ℝ} {q v : ℝ → X}
private abbrev J := Set.Icc (0:ℝ) 1

namespace ArcData
variable (H : ArcData a δ ell q v)
include H

omit H in
lemma slope_error {f d : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ r ∈ J, HasDerivWithinAt f (d r) J r)
    (hd : ∀ z ∈ J, ∀ w ∈ J, |d z-d w| ≤ B*|z-w|)
    (x) (hx : x ∈ J) (y) (hy : y ∈ J) :
    |f x - f y - (x-y)*d y| ≤ B*|x-y| := by
  have hdf (r) (hr : r ∈ J) : HasDerivWithinAt (fun z => f z-z*d y) (d r-d y) J r := by
    simpa using (hf r hr).sub (((hasDerivAt_id' r).mul_const (d y)).hasDerivWithinAt)
  have hcap (r) (hr : r ∈ J) : |d r-d y| ≤ B :=
    (hd r hr y hy).trans (mul_le_of_le_one_right hb (abs_le.mpr
      ⟨by linarith [hr.1,hy.2],by linarith [hr.2,hy.1]⟩))
  convert movement hdf hcap x hx y hy using 2
  ring

lemma accel_interpolation (i : Fin 3) (hi : i=0 ∨ i=1) (z) (hz : z ∈ J) :
    |q z i - Program.mix z (q 0 i) (q 1 i)| ≤ 20*((1-z)*z)*ell^2 ∧
    |v z i - (q 1 i-q 0 i)| ≤ 10*ell^2 := by
  let B := 10*ell^2
  have h₀ : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have h := slope_error (B := B) (by unfold B; positivity) (H.dq i) (H.base_acc i hi)
  have L := h 0 h₀ z hz
  have U := h 1 h₁ z hz
  rw [zero_sub,abs_neg,abs_of_nonneg hz.1] at L
  rw [abs_of_nonneg (sub_nonneg.mpr hz.2)] at U
  have e0 := abs_le.mp L
  have e1 := abs_le.mp U
  have hu := sub_nonneg.mpr hz.2
  have hL := mul_le_mul_of_nonneg_left e0.1 hu
  have hU := mul_le_mul_of_nonneg_left e0.2 hu
  have hL' := mul_le_mul_of_nonneg_left e1.1 hz.1
  have hU' := mul_le_mul_of_nonneg_left e1.2 hz.1
  unfold Program.mix
  unfold B at *
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [hL,hU,hL',hU',e0.1,e0.2,e1.1,e1.2]

lemma endpoint_speed (i : Fin 3) (hi : i=0 ∨ i=1) (z) (hz : z ∈ J) (w) (hw : w ∈ J) :
    |q z i-q w i| ≤ 2*ell*|z-w| := by
  apply movement (H.dq i) _ z hz w hw
  intro r hr
  rcases hi with rfl|rfl
  · exact (H.controls r hr).1
  exact (H.controls r hr).2.1

lemma fraction (t) (ht : t ∈ J) :
    0 < mass (fun z => q z 1^2) 1 ∧
      |mass (fun z => q z 1^2) t / mass (fun z => q z 1^2) 1-t| ≤ 16*((1-t)*t)*ell := by
  apply fraction_shift (fun z hz => ((H.dq 1 z hz).pow 2).continuousWithinAt) ht
  · intro z hz
    nlinarith [(H.range_y z hz).1]
  intro z hz w hw
  have d (r) (hr : r ∈ J) := (H.dq 1 r hr).pow 2
  have h := movement d (B := 4*ell) (by
    intro r hr
    have hp := H.ypos _ hr
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ ↑(2:ℕ)),abs_pow,abs_of_pos hp]
    have hn := H.len
    have hc := H.plate r hr
    unfold radiusSq at hc
    have hy : q r 1 ≤ 5/4 := by nlinarith [sq_nonneg (q r 0)]
    obtain ⟨_,_,hv,_⟩ := H.data
    norm_num
    nlinarith only [mul_le_mul hy ((hv r hr).2.trans
      (mul_le_mul_of_nonneg_right hy hn)) (abs_nonneg _) (by norm_num), hn]) z hz w hw
  exact h.trans (mul_le_of_le_one_right (by have := H.len; positivity)
    (abs_le.mpr ⟨by linarith [hz.1,hw.2],by linarith [hz.2,hw.1]⟩))

omit H in
lemma primitive {f : ℝ → ℝ} (hf : ContinuousOn f J) :
    ∃ Z : ℝ → ℝ, ∀ z ∈ J, HasDerivAt Z (f z) z := by
  let F := f ∘ (fun x => (Set.projIcc 0 1 zero_le_one x).val)
  have hc : Continuous F := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun r => (Set.projIcc _ _ _ r).property)
  refine ⟨mass F,fun z hz => ?_⟩
  have he : F z = f z := by simp [F,Set.projIcc_of_mem zero_le_one (show z ∈ Set.Icc (0:ℝ) 1 from hz)]
  rw [← he]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

def adjusted (a δ : ℝ) (z : X) := z 2/(a*δ^3)+Real.cos (2*(z 0/δ))/4

lemma primitive_eq :
    ∃ (Z : ℝ → ℝ) (P : ℝ),
      (∀ z ∈ J, HasDerivAt Z (Real.sin (q z 0/δ)*(v z 1/δ)) z) ∧
      ∀ z ∈ J, adjusted a δ (q z)+Z z =
        adjusted a δ (q 0)+Z 0+P*mass (fun w => q w 1^2) z := by
  obtain ⟨p,hp,_,_,_,_⟩ := H.data
  obtain ⟨Z,hZ⟩ := primitive (f := fun z => Real.sin (q z 0/δ)*(v z 1/δ))
    (fun r hr => ((((H.dq 0 r hr).div_const δ).sin).mul
      ((H.dv 1 r hr).div_const δ)).continuousWithinAt)
  let P := p/(a*δ^3)
  refine ⟨Z,P,hZ,fun z hz => ?_⟩
  have hF (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun w => adjusted a δ (q w)+Z w) (P*(q r 1)^2) J r := by
    have hc := (((H.dq 0 r hr).div_const δ).const_mul 2).cos.div_const 4
    have hh := (((H.dq 2 r hr).div_const (a*δ^3)).add hc).add (hZ r hr).hasDerivWithinAt
    convert hh using 1
    rw [hp r hr]
    unfold P form
    dsimp only
    rw [show 2*q r 0/δ = 2*(q r 0/δ) by ring]
    have ha := H.amp
    have hd := H.period
    field_simp
    ring
  have hi := (Icc_subset_Icc (le_refl (0:ℝ)) hz.2)
  have hc : ContinuousOn (fun r => q r 1^2) J :=
    fun r hr => ((H.dq 1 r hr).pow 2).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    (fun r hr => (hF _ (hi hr)).continuousWithinAt.mono hi)
    (fun r hr => (hF r (hi (Ioo_subset_Icc_self hr))).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (Ioo_subset_Icc_self.trans hi)))
    ((hc.mono hi).intervalIntegrable_of_Icc hz.1 |>.const_mul P)
  rw [intervalIntegral.integral_const_mul] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

end ArcData
end Witness
end Excursion
