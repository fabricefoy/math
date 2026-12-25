import InterpolationGeoEuler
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
private lemma physical {y A V W B k d : ℝ} (hy : 0 < y)
    (hy' : y ≤ 2) (hs : A^2+V^2+W^2 = (y*ell)^2)
    (hp : |y*k| ≤ 1) (ha : |B| ≤ y*ell)
    (eq : y*d = 2*B*V+y*W*k*V) : |d| ≤ 10*ell^2 := by
  have hv : |V| ≤ y*ell := le_of_sq_le_sq (by rw [sq_abs]; nlinarith) ((abs_nonneg _).trans ha)
  have hw : |W| ≤ y*ell := le_of_sq_le_sq (by rw [sq_abs]; nlinarith) ((abs_nonneg _).trans ha)
  apply le_of_mul_le_mul_left _ hy
  rw [← abs_of_pos hy,← abs_mul,eq,abs_of_pos hy]
  apply (abs_add_le ..).trans
  rw [mul_right_comm y W k,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hn := (abs_nonneg _).trans ha
  have hz := mul_le_mul_of_nonneg_right hy' (mul_nonneg hy.le (sq_nonneg ell))
  calc
    _ ≤ 2*(y*ell)*(y*ell)+1*(y*ell)*(y*ell) := by gcongr
    _ ≤ _ := by linarith only [hz,mul_nonneg hy.le (sq_nonneg ell)]

omit H in
private lemma other {y A V W k d : ℝ} (hy : 0 < y)
    (hy' : y ≤ 2) (hs : A^2+V^2+W^2 = (y*ell)^2)
    (hp : |y*k| ≤ 1) (he : 0 ≤ ell)
    (eq : 2*V^2-y*d = (y*ell)^2+y*W*k*A) : |d| ≤ 10*ell^2 := by
  have hn := mul_nonneg hy.le he
  have hx : |A| ≤ y*ell := le_of_sq_le_sq (by rw [sq_abs]; nlinarith) hn
  have hw : |W| ≤ y*ell := le_of_sq_le_sq (by rw [sq_abs]; nlinarith) hn
  have hb : |y*W*k*A| ≤ (y*ell)^2 := by
    rw [mul_right_comm y W k,abs_mul,abs_mul]
    nlinarith only [mul_le_mul (mul_le_mul hp hw (abs_nonneg _) (by norm_num)) hx
      (abs_nonneg _) (by positivity)]
  apply le_of_mul_le_mul_left _ hy
  rw [← abs_of_pos hy,← abs_mul,abs_of_pos hy,abs_le]
  have hz := mul_le_mul_of_nonneg_right hy' (mul_nonneg hy.le (sq_nonneg ell))
  constructor <;> nlinarith only [hz,eq,hs,sq_nonneg A,sq_nonneg V,sq_nonneg W,
    (abs_le.mp hb).1,(abs_le.mp hb).2,mul_nonneg hy.le (sq_nonneg ell)]

lemma controls (r) (hr : r ∈ J) :
    |v r 0| ≤ 2*ell ∧ |v r 1| ≤ 2*ell ∧
      |acc a δ q v r 0| ≤ 10*ell^2 ∧ |acc a δ q v r 1| ≤ 10*ell^2 := by
  obtain ⟨p,_,speed,_⟩ := H.data
  obtain ⟨h1,h2,h3⟩ := H.geodesic_equations r hr
  let k := a*δ*Real.cos (q r 0/δ)
  have hy := H.ypos r hr
  have hy' := (H.range_y r hr).2
  have hk : |q r 1*k| ≤ 1 := by
    unfold k
    rw [← mul_assoc,abs_mul,abs_of_pos (mul_pos hy (mul_pos H.amp H.period))]
    exact (mul_le_of_le_one_right (mul_pos hy (mul_pos H.amp H.period)).le
      (Real.abs_cos_le_one _)).trans (by linarith only [H.tiny r hr])
  have he := mul_le_mul_of_nonneg_right hy' H.len
  refine ⟨(speed r hr).1.trans he,(speed r hr).2.trans he,?_,?_⟩
  · apply physical hy hy' h1 hk (speed r hr).1
    unfold k
    linarith only [h3]
  · apply other hy hy' h1 hk H.len
    unfold k
    linarith only [h2]

omit H in
lemma movement {f v : ℝ → ℝ} {B : ℝ}
    (hf : ∀ r ∈ J, HasDerivWithinAt f (v r) J r)
    (hb : ∀ r ∈ J, |v r| ≤ B) (x) (hx : x ∈ J) (y) (hy : y ∈ J) :
    |f x-f y| ≤ B*|x-y| := by
  have aux (i j) (hi : i ∈ J) (hj : j ∈ J) (hij : i < j) : |f j-f i| ≤ B*|j-i| := by
    have hsub := Icc_subset_Icc hi.1 hj.2
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f v hij
      (fun r hr => (hf _ (hsub hr)).continuousWithinAt.mono hsub)
      (fun r hr => (hf _ (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (Ioo_subset_Icc_self.trans hsub)))
    rw [← div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hij.ne')), ← abs_div,← h]
    exact hb z (hsub (Ioo_subset_Icc_self hz))
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]; exact aux x y hx hy h
  · simp [h]
  exact aux y x hy hx h

lemma base_acc (i : Fin 3) (hi : i = 0 ∨ i = 1) (z) (hz : z ∈ J) (w) (hw : w ∈ J) :
    |v z i-v w i| ≤ 10*ell^2*|z-w| := by
  apply movement (H.dv i) _ z hz w hw
  intro r hr
  rcases hi with rfl|rfl
  · exact (H.controls r hr).2.2.1
  exact (H.controls r hr).2.2.2

end ArcData
end Witness
end Excursion
