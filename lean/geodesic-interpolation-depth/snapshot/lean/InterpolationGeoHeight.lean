import InterpolationGeoVelocity
import InterpolationGeoFraction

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
open private conn from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private sumSq verticalSum from OscillatorySplitMinimization

variable {a δ ell : ℝ} {q v : ℝ → X}
private abbrev J := Set.Icc (0:ℝ) 1

namespace ArcData
variable (H : ArcData a δ ell q v)
include H

open KKM.InterpolationPowerStability KKM.OscillatoryHullSplit

private def W (a δ : ℝ) (q v : ℝ → X) (r : ℝ) :=
  a*δ^2*form (q r 0) δ (v r 0) (v r 1)
private def D (a δ : ℝ) (q v : ℝ → X) (r : ℝ) :=
  a*δ*directional (Real.cos (q r 0/δ)) (v r 0) (v r 1) +
    a*δ^2*(-(Real.sin (2*q r 0/δ)/2)*acc a δ q v r 0 + Real.sin (q r 0/δ)*acc a δ q v r 1)

lemma form_jet (r) (hr : r ∈ J) :
    HasDerivWithinAt (W a δ q v) (D a δ q v r) J r := by
    have hδ := H.period
    have hx := H.dq 0 r hr
    have hx' := H.dv 0 r hr
    have hy' := H.dv 1 r hr
    have h1 := (((Real.hasDerivAt_sin _).comp_hasDerivWithinAt r
      ((hx.const_mul 2).div_const δ)).div_const 2).neg.mul hx'
    have h2 := ((Real.hasDerivAt_sin _).comp_hasDerivWithinAt r (hx.div_const δ)).mul hy'
    have hh := (h1.add h2).const_mul (a*δ^2)
    refine hh.congr_deriv ?_
    simp only [D,directional,Function.comp_apply]
    rw [show 2*q r 0/δ = 2*(q r 0/δ) by ring,Real.cos_two_mul]
    field_simp [hδ.ne']
    ring


omit H in
private theorem forcing_bound {y d W V : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hl : 0 ≤ ell) (hy : 1/2 ≤ y)
    (hb : |d| ≤ (8+3*10/2)*a*δ*ell^2) (hw : |W/y| ≤ (3/2)*a*δ^2*ell)
    (hn : |V/y| ≤ ell) :
    |d/y - 2*(W/y)*(V/y)| ≤ 49*a*δ*ell^2 := by
  have hp : 0 < y := by linarith
  have he : |d/y| ≤ 2*((8+3*10/2)*a*δ*ell^2) := by
    rw [abs_div,abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hb,mul_le_mul_of_nonneg_right hy
      (show 0 ≤ (8+3*10/2)*a*δ*ell^2 by positivity)]
  have hx : |2*(W/y)*(V/y)| ≤ 3*a*δ*ell^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) hn
      (abs_nonneg _) (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ 3*a*δ*ell^2 by positivity)]
  linarith only [abs_sub (d/y) (2*(W/y)*(V/y)),he,hx]

lemma force (r) (hr : r ∈ J) : ∃ d, HasDerivWithinAt (W a δ q v) d J r ∧
      |d/q r 1 - 2*(W a δ q v r/q r 1)*(v r 1/q r 1)| ≤ 49*a*δ*ell^2 := by
  obtain ⟨p,hp,hv,hn,hw,hs⟩ := H.data
  have hδ := H.period
  have ha := H.amp
  have hl := H.len
  obtain ⟨hx,hy,hx',hy'⟩ := H.controls r hr
  refine ⟨D a δ q v r,H.form_jet r hr,?_⟩
  have hdir := oscillatory_derivative_bound (s := Real.cos (q r 0/δ)) (L := 10) (θ := q r 0/δ) ha.le hδ H.short hl (by norm_num)
    (Real.abs_cos_le_one _) hx hy hx' hy'
  rw [show 2*(q r 0/δ) = 2*q r 0/δ by ring] at hdir
  exact forcing_bound ha hδ H.short hl (H.range_y r hr).1 hdir (hw r hr) (hn r hr)

omit H in
private lemma clip {f df ddf : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x ∈ J, HasDerivWithinAt f (df x) J x)
    (hd : ∀ x ∈ J, HasDerivWithinAt df (ddf x) J x)
    (hs : ∀ x ∈ J, 0 < f x → -B ≤ ddf x)
    {t : ℝ} (ht : t ∈ J) :
    max (f t) 0 ≤ Program.mix t (max (f 0) 0) (max (f 1) 0) + B/2*t*(1-t) := by
  have hh := positive_part_chord_defect_within (M := 0) (Q := fun _ => 0) (dQ := fun _ => 0)
    le_rfl hb hf hd (fun x _ => (hasDerivAt_const x 0).hasDerivWithinAt)
    (fun _ _ => by simp) (fun x hx hx' => by simpa using hs x hx hx') ht
  simpa [Program.mix] using hh

theorem both_signs (t : ℝ) (ht : t ∈ J) :
    |q t 2/q t 1| ≤ Program.mix t |q 0 2/q 0 1| |q 1 2/q 1 1| +
      49*a*δ*ell^2/2*t*(1-t) := by
  obtain ⟨p,hp,_,_,_,hsign⟩ := H.data
  let W := fun z => a*δ^2*form (q z 0) δ (v z 0) (v z 1)
  choose! d hd hb using fun x (hx : x ∈ J) => H.force x hx
  have hf := normalized_height_jet_within H.ypos (H.dq 2) (H.dq 1) (H.dv 1) hd
    (p := p) (fun x hx => hp x hx)
  obtain ⟨der,h₁,h₂,_⟩ := hf
  let B := 49*a*δ*ell^2
  have ha := H.amp
  have hδ := H.period
  have hB : 0 ≤ B := by unfold B; positivity
  let F := fun x => q x 2/q x 1
  let dd := fun x => (2*v x 1^2-q x 1*acc a δ q v x 1)/q x 1^2*F x -
    (d x*q x 1-W x*v x 1)/q x 1^2+W x/q x 1*(v x 1/q x 1)
  have test (e : ℝ) (he : |e| ≤ 1) :
      e*F t ≤ Program.mix t |F 0| |F 1| + B/2*t*(1-t) := by
    have hdiff (x) (hx : x ∈ J) : HasDerivWithinAt (fun z => e*F z) (e*der x) J x :=
      (h₁ x hx).const_mul _
    have hdiff' (x) (hx : x ∈ J) : HasDerivWithinAt (fun z => e*der z) (e*dd x) J x :=
      (h₂ x hx).const_mul _
    have hp (x) (hx : x ∈ J) (hg : 0 < e*F x) : -B ≤ e*dd x := by
      have ht' := div_nonneg (hsign x hx) (sq_nonneg (q x 1))
      have hh := mul_nonneg ht' hg.le
      have ha' : e*(d x/q x 1-2*(W x/q x 1)*(v x 1/q x 1)) ≤ B := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hb x hx)
      have hy := H.ypos _ hx
      have eq : e*dd x =
          (2*v x 1^2-q x 1*acc a δ q v x 1)/q x 1^2 * (e*F x) -
           e*(d x/q x 1-2*(W x/q x 1)*(v x 1/q x 1)) := by
        unfold dd
        field_simp [hy.ne']
        ring
      rw [eq]
      linarith only [hh,ha']
    apply (le_max_left _ _).trans ((clip hB hdiff hdiff' hp ht).trans _)
    have endpoint (z) : max (e*F z) 0 ≤ |F z| := by
      exact max_le ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_of_le_one_left (abs_nonneg _) he))) (abs_nonneg _)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (endpoint 0) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (endpoint 1) ht.1)) le_rfl
  change |F t| ≤ _
  rcases le_total 0 (F t) with h|h
  · rw [abs_of_nonneg h]; simpa using test 1 (by norm_num)
  rw [abs_of_nonpos h]; simpa using test (-1) (by norm_num)

end ArcData
end Witness
end Excursion
