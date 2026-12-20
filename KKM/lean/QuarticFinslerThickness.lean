import QuarticFinslerBox
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! From the two quartic centroid heights to the quantitative content bound. -/

noncomputable section
open Filter Metric Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace KKM.QuarticFinslerThickness

abbrev Ambient := Fin 3 → ℝ

def centroid : Plane := (1/3,1/3)

def planarRatio (x y : ℝ) : ℝ := (x^4 - 6*x^2*y^2 + y^4)/(x^2+y^2)

def leadingHeight (a : ℝ) (z : Plane) (t : ℝ) : ℝ :=
  let s := z.1/(1-t)
  let u := z.2/t
  a*((1-t)*s*(1-s) - 2*t*u*(1-u) + t*(1-t)*planarRatio u (s-u))

theorem centroid_left (a : ℝ) : leadingHeight a centroid (1/2) = 0 := by
  norm_num [leadingHeight, centroid, planarRatio]

theorem centroid_right (a : ℝ) : leadingHeight a centroid (3/5) = -4*a/15 := by
  norm_num [leadingHeight, centroid, planarRatio]
  ring

theorem edge_fractions_interior {ρ t : ℝ} (hρ : ρ ≤ 1/30) {z : Plane}
    (hz : z ∈ closedBall centroid ρ) (ht : t ∈ Icc (1/2 : ℝ) (3/5)) :
    z.1/(1-t) ∈ Ioo (0 : ℝ) 1 ∧ z.2/t ∈ Ioo (0 : ℝ) 1 := by
  have hb : ‖z-centroid‖ ≤ ρ := by simpa [dist_eq_norm] using hz
  have hx : |z.1-1/3| ≤ ρ := (norm_fst_le (z-centroid)).trans hb
  have hy : |z.2-1/3| ≤ ρ := (norm_snd_le (z-centroid)).trans hb
  have h₀ : 0 < 1-t := by linarith [ht.2]
  have h₁ : 0 < t := by linarith [ht.1]
  refine ⟨⟨div_pos (by linarith [(abs_le.mp hx).1]) h₀, (div_lt_iff₀ h₀).2 ?_⟩,
    ⟨div_pos (by linarith [(abs_le.mp hy).1]) h₁, (div_lt_iff₀ h₁).2 ?_⟩⟩
  · linarith [ht.2,(abs_le.mp hx).2]
  · linarith [ht.1,(abs_le.mp hy).2]

private theorem abs_sub_le_add (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

private theorem planarRatio_close {x y x₀ y₀ ρ : ℝ}
    (hx : x ∈ Icc (1/2 : ℝ) 1) (hx₀ : x₀ ∈ Icc (1/2 : ℝ) 1)
    (hy : |y| ≤ 1) (hy₀ : |y₀| ≤ 1)
    (hxd : |x-x₀| ≤ 2*ρ) (hyd : |y-y₀| ≤ 5*ρ) :
    |planarRatio x y - planarRatio x₀ y₀| ≤ 910*ρ := by
  let d := x^2+y^2
  let d₀ := x₀^2+y₀^2
  let n := x^2*y^2
  let n₀ := x₀^2*y₀^2
  have hd : 1/4 ≤ d := by dsimp [d]; nlinarith [hx.1, sq_nonneg y]
  have hd₀ : 1/4 ≤ d₀ := by dsimp [d₀]; nlinarith [hx₀.1, sq_nonneg y₀]
  have hp : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hd
  have hp₀ : 0 < d₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hd₀
  have hsq (u u₀ K : ℝ) (hu : |u| ≤ 1) (hu₀ : |u₀| ≤ 1) (h : |u-u₀| ≤ K) :
      |u^2-u₀^2| ≤ 2*K := by
    rw [show u^2-u₀^2 = (u+u₀)*(u-u₀) by ring, abs_mul]
    have hs : |u+u₀| ≤ 2 := (abs_add_le ..).trans (by linarith)
    nlinarith [mul_le_mul hs h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hxs : |x^2-x₀^2| ≤ 4*ρ := by
    have H := hsq x x₀ (2*ρ) (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)
      (abs_le.mpr ⟨by linarith [hx₀.1],hx₀.2⟩) hxd
    linarith
  have hys : |y^2-y₀^2| ≤ 10*ρ := by linarith [hsq y y₀ (5*ρ) hy hy₀ hyd]
  have hdd : |d-d₀| ≤ 14*ρ := by
    rw [show d-d₀ = (x^2-x₀^2)+(y^2-y₀^2) by dsimp [d,d₀]; ring]
    exact (abs_add_le ..).trans (by linarith)
  have hyy : y^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y, mul_le_mul hy hy (abs_nonneg y) (by norm_num : (0 : ℝ) ≤ 1)]
  have hyy₀ : y₀^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y₀, mul_le_mul hy₀ hy₀ (abs_nonneg y₀) (by norm_num : (0 : ℝ) ≤ 1)]
  have hxx₀ : x₀^2 ≤ 1 := by nlinarith [mul_le_mul hx₀.2 hx₀.2 (by linarith [hx₀.1]) (by norm_num : (0 : ℝ) ≤ 1)]
  have hnn : |n-n₀| ≤ 14*ρ := by
    rw [show n-n₀ = (x^2-x₀^2)*y^2+x₀^2*(y^2-y₀^2) by dsimp [n,n₀]; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (sq_nonneg x₀)]
    have H := mul_le_mul hxs hyy (sq_nonneg y) (by linarith [abs_nonneg (x^2-x₀^2)])
    have H' := mul_le_mul hxx₀ hys (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hn : 0 ≤ n₀/d₀ := div_nonneg (by dsimp [n₀]; positivity) hp₀.le
  have hn' : n₀/d₀ ≤ 1 := by
    rw [div_le_one hp₀]
    dsimp [n₀,d₀]
    nlinarith [mul_le_mul_of_nonneg_left hyy₀ (sq_nonneg x₀), sq_nonneg y₀]
  have HQ : |n/d-n₀/d₀| ≤ 112*ρ := by
    rw [show n/d-n₀/d₀ = ((n-n₀)+(n₀/d₀)*(d₀-d))/d by field_simp [hp.ne',hp₀.ne']; ring,
      abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have hD : |d₀-d| ≤ 14*ρ := by rwa [abs_sub_comm]
    have H := mul_le_mul hn' hD (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have Hb : |(n-n₀)+(n₀/d₀)*(d₀-d)| ≤ 28*ρ := (abs_add_le ..).trans (by
      rw [abs_mul, abs_of_nonneg hn]; linarith)
    have hρ : 0 ≤ ρ := by linarith [abs_nonneg (n-n₀)]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 112*ρ by positivity)]
  have hP : planarRatio x y = d-8*(n/d) := by
    unfold planarRatio; change (x^4-6*x^2*y^2+y^4)/d = _
    field_simp [hp.ne']; dsimp [d,n]; ring
  have hP₀ : planarRatio x₀ y₀ = d₀-8*(n₀/d₀) := by
    unfold planarRatio; change (x₀^4-6*x₀^2*y₀^2+y₀^4)/d₀ = _
    field_simp [hp₀.ne']; dsimp [d₀,n₀]; ring
  rw [hP,hP₀,show d-8*(n/d)-(d₀-8*(n₀/d₀)) = (d-d₀)-8*(n/d-n₀/d₀) by ring]
  refine (abs_sub_le_add _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  linarith

/-- One explicit normalized radius works at both times, independently of scale and amplitude. -/
theorem leadingHeight_close {ρ t : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/30)
    {z : Plane} (hz : z ∈ closedBall centroid ρ) (ht : t ∈ Icc (1/2 : ℝ) (3/5)) :
    |leadingHeight 1 z t-leadingHeight 1 centroid t| ≤ 917*ρ := by
  let s := z.1/(1-t)
  let u := z.2/t
  let s₀ := centroid.1/(1-t)
  let u₀ := centroid.2/t
  have hc : centroid ∈ closedBall centroid ρ := mem_closedBall_self hρ
  obtain ⟨hs,hu⟩ := edge_fractions_interior hr hz ht
  obtain ⟨hs₀,hu₀⟩ := edge_fractions_interior hr hc ht
  have hT : 0 < t := by linarith [ht.1]
  have hS : 0 < 1-t := by linarith [ht.2]
  have hb : ‖z-centroid‖ ≤ ρ := by simpa [dist_eq_norm] using hz
  have hx : |z.1-1/3| ≤ ρ := (norm_fst_le (z-centroid)).trans hb
  have hy : |z.2-1/3| ≤ ρ := (norm_snd_le (z-centroid)).trans hb
  have hsd : |s-s₀| ≤ 3*ρ := by
    dsimp [s,s₀,centroid]; rw [← sub_div, abs_div, abs_of_pos hS, div_le_iff₀ hS]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 3*(1-t) by linarith [ht.2]) hρ]
  have hud : |u-u₀| ≤ 2*ρ := by
    dsimp [u,u₀,centroid]; rw [← sub_div, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2*t by linarith [ht.1]) hρ]
  have hlo : 1/2 ≤ u := by
    dsimp [u]; rw [le_div_iff₀ hT]; linarith [ht.2,(abs_le.mp hy).1]
  have hlo₀ : 1/2 ≤ u₀ := by
    dsimp [u₀,centroid]; rw [le_div_iff₀ hT]; linarith [ht.2]
  have hSu : |s-u| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,hu.2],by linarith [hs.2,hu.1]⟩
  have hSu₀ : |s₀-u₀| ≤ 1 := abs_le.mpr ⟨by linarith [hs₀.1,hu₀.2],by linarith [hs₀.2,hu₀.1]⟩
  have hD : |(s-u)-(s₀-u₀)| ≤ 5*ρ := by
    rw [show (s-u)-(s₀-u₀) = (s-s₀)-(u-u₀) by ring]
    exact (abs_sub_le_add _ _).trans (by linarith)
  have hR := planarRatio_close ⟨hlo,hu.2.le⟩ ⟨hlo₀,hu₀.2.le⟩ hSu hSu₀ hud hD
  have hq (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
      |x*(1-x)-y*(1-y)| ≤ |x-y| := by
    rw [show x*(1-x)-y*(1-y) = (x-y)*(1-x-y) by ring,abs_mul]
    have H : |1-x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2,hy.2],by linarith [hx.1,hy.1]⟩
    simpa using mul_le_mul_of_nonneg_left H (abs_nonneg (x-y))
  have hdecomp : leadingHeight 1 z t-leadingHeight 1 centroid t =
      (1-t)*(s*(1-s)-s₀*(1-s₀)) - (2*t)*(u*(1-u)-u₀*(1-u₀)) +
      (t*(1-t))*(planarRatio u (s-u)-planarRatio u₀ (s₀-u₀)) := by
    simp only [leadingHeight,one_mul,s,u,s₀,u₀]; ring
  rw [hdecomp]
  refine (abs_add_le ..).trans (add_le_add_right (abs_sub_le_add _ _) _ |>.trans ?_)
  simp only [abs_mul, abs_of_pos hS, abs_of_pos hT, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have b₁ := mul_le_mul (show 1-t ≤ 1 by linarith) ((hq s s₀ hs hs₀).trans hsd)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have b₂ := mul_le_mul (show 2*t ≤ 2 by linarith [ht.2]) ((hq u u₀ hu hu₀).trans hud)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have b₃ := mul_le_mul (show t*(1-t) ≤ 1 by nlinarith [sq_nonneg (t-1/2)]) hR
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith

def boxRadius : ℝ := 1/100000

theorem numeric_box_controls :
    (∀ z ∈ closedBall centroid boxRadius, |leadingHeight 1 z (1/2)| < 1/30) ∧
    (∀ z ∈ closedBall centroid boxRadius, |leadingHeight 1 z (3/5)+4/15| < 1/30) := by
  constructor
  · intro z hz
    have H := leadingHeight_close (by norm_num [boxRadius]) (by norm_num [boxRadius]) hz
      (by norm_num : (1/2 : ℝ) ∈ Icc (1/2) (3/5))
    rw [centroid_left,sub_zero] at H
    exact H.trans_lt (by norm_num [boxRadius])
  · intro z hz
    have H := leadingHeight_close (by norm_num [boxRadius]) (by norm_num [boxRadius]) hz
      (by norm_num : (3/5 : ℝ) ∈ Icc (1/2) (3/5))
    rw [centroid_right,show -(4 : ℝ)*1/15 = -(4/15) by ring,sub_neg_eq_add] at H
    exact H.trans_lt (by norm_num [boxRadius])

def normalized (r : ℝ) (p : Ambient) : Plane × ℝ :=
  ((1-(p 0+p 1)/r,p 0/r),p 2/r^2)

def physicalBox (a ρ r : ℝ) : Set Ambient := pi univ (fun i =>
  if i = 2 then Icc (-a*r^2/5) (-a*r^2/15)
  else Icc (r/3-r*ρ/8) (r/3+r*ρ/8))

private theorem normalized_mem_prism {a ρ r : ℝ} (hr : 0 < r) {p : Ambient}
    (hp : p ∈ physicalBox a ρ r) :
    normalized r p ∈ closedBall centroid (ρ/4) ×ˢ Icc (-a/5) (-a/15) := by
  have ha (i : Fin 3) : p i ∈ (if i = 2 then Icc (-a*r^2/5) (-a*r^2/15)
      else Icc (r/3-r*ρ/8) (r/3+r*ρ/8)) := hp i (mem_univ _)
  have hp₀ := ha 0
  have hp₁ := ha 1
  have hp₂ := ha 2
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true] at hp₀ hp₁ hp₂
  have h₀ : |p 0/r-1/3| ≤ ρ/8 := abs_le.mpr ⟨by
    have H : 1/3-ρ/8 ≤ p 0/r := (le_div_iff₀ hr).2 (by linarith only [hp₀.1])
    linarith only [H], by
    have H : p 0/r ≤ 1/3+ρ/8 := (div_le_iff₀ hr).2 (by linarith only [hp₀.2])
    linarith only [H]⟩
  have h₁ : |p 1/r-1/3| ≤ ρ/8 := abs_le.mpr ⟨by
    have H : 1/3-ρ/8 ≤ p 1/r := (le_div_iff₀ hr).2 (by linarith only [hp₁.1])
    linarith only [H], by
    have H : p 1/r ≤ 1/3+ρ/8 := (div_le_iff₀ hr).2 (by linarith only [hp₁.2])
    linarith only [H]⟩
  refine ⟨?_,⟨(le_div_iff₀ (by positivity)).2 (by linarith only [hp₂.1]),
    (div_le_iff₀ (by positivity)).2 (by linarith only [hp₂.2])⟩⟩
  rw [mem_closedBall, dist_eq_norm]
  change max |(1-(p 0+p 1)/r)-1/3| |p 0/r-1/3| ≤ ρ/4
  rw [max_le_iff]
  refine ⟨?_,by linarith [abs_nonneg (p 0/r-1/3)]⟩
  rw [show (1-(p 0+p 1)/r)-1/3 = -((p 0/r-1/3)+(p 1/r-1/3)) by rw [add_div]; ring, abs_neg]
  exact (abs_add_le ..).trans (by linarith)

private theorem normalized_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (normalized r) := by
  intro p q he
  have h₀ := congrArg (fun z : Plane × ℝ => z.1.1) he
  have h₁ := congrArg (fun z : Plane × ℝ => z.1.2) he
  have h₂ := congrArg Prod.snd he
  simp only [normalized] at h₀ h₁ h₂
  field_simp [hr] at h₀ h₁ h₂
  ext i
  fin_cases i
  · exact h₁
  · change p 1 = q 1; linarith
  · exact h₂

/-- Uniform errors at the two times and a uniformly invertible horizontal projection
put one physical box inside the image. -/
theorem physicalBox_subset {a ρ r : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hr : 0 < r)
    {H : Set Ambient} {F : Plane × ℝ → Plane × ℝ}
    (hF : ContinuousOn F (closedBall centroid ρ ×ˢ Icc (1/2) (3/5)))
    (hLip : ∀ t ∈ Icc (1/2 : ℝ) (3/5), LipschitzOnWith (1/2 : ℝ≥0)
      (fun z => (F (z,t)).1-z) (closedBall centroid ρ))
    (hsmall : ∀ t ∈ Icc (1/2 : ℝ) (3/5), ‖(F (centroid,t)).1-centroid‖ ≤ ρ/4)
    (h₀ : ∀ z ∈ closedBall centroid ρ, |leadingHeight 1 z (1/2)| < 1/30)
    (h₁ : ∀ z ∈ closedBall centroid ρ, |leadingHeight 1 z (3/5)+4/15| < 1/30)
    (he : ∀ z ∈ closedBall centroid ρ, ∀ t ∈ ({1/2,3/5} : Set ℝ),
      |(F (z,t)).2-leadingHeight a z t| ≤ a/30)
    (himage : MapsTo F (closedBall centroid ρ ×ˢ Icc (1/2) (3/5)) (normalized r '' H)) :
    physicalBox a ρ r ⊆ H := by
  have hfac (z : Plane) (t : ℝ) : leadingHeight a z t = a * leadingHeight 1 z t := by
    simp [leadingHeight]
  have hleft (z : Plane) (hz : z ∈ closedBall centroid ρ) : -a/15 ≤ (F (z,1/2)).2 := by
    have h := abs_le.mp (he z hz (1/2) (by simp))
    have hb := mul_le_mul_of_nonneg_left (abs_lt.mp (h₀ z hz)).1.le ha.le
    rw [hfac] at h
    linarith
  have hright (z : Plane) (hz : z ∈ closedBall centroid ρ) : (F (z,3/5)).2 ≤ -a/5 := by
    have h := abs_le.mp (he z hz (3/5) (by simp))
    have hb := mul_le_mul_of_nonneg_left (abs_lt.mp (h₁ z hz)).2.le ha.le
    rw [hfac] at h
    linarith
  intro p hp
  have hprism := prism_subset F centroid hρ (by norm_num : (1/2 : ℝ) ≤ 3/5) hF hLip hsmall hleft hright
  obtain ⟨zt,hzt,heq⟩ := hprism (normalized_mem_prism hr hp)
  obtain ⟨q,hq,heq'⟩ := himage hzt
  exact (normalized_injective hr.ne' (heq'.trans heq)) ▸ hq

/-- Unnormalised 3-dimensional Hausdorff content using all countable covers. -/
def content3 (S : Set Ambient) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set Ambient) (_ : S ⊆ ⋃ j, U j), ∑' j, (EMetric.diam (U j))^3

private theorem volume_le_diam_cube (S : Set Ambient) :
    volume S ≤ 8*(EMetric.diam S)^3 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp
  by_cases hd : EMetric.diam S = ⊤
  · simp [hd]
  let d := (EMetric.diam S).toReal
  have hsub : S ⊆ closedBall p d := by
    intro q hq
    apply mem_closedBall.mpr
    exact Metric.dist_le_diam_of_mem' (ne_of_lt (lt_top_iff_ne_top.mpr hd)) hq hp
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_pi_closedBall _ ENNReal.toReal_nonneg, Fin.prod_univ_three]
  simp only [Real.volume_closedBall]
  rw [show 2*d = 2*d from rfl, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : ENNReal.ofReal d = EMetric.diam S := ENNReal.ofReal_toReal hd
  simp only [he, ENNReal.ofReal_ofNat]
  ring

theorem volume_le_content3 (S : Set Ambient) : volume S / 8 ≤ content3 S := by
  unfold content3
  refine le_iInf fun U => le_iInf fun hU => ?_
  have hm := (measure_mono (μ := volume) hU).trans (measure_iUnion_le U)
  have hsum : (∑' j, volume (U j)) ≤ ∑' j, 8*(EMetric.diam (U j))^3 :=
    ENNReal.tsum_le_tsum fun j => volume_le_diam_cube (U j)
  rw [ENNReal.tsum_mul_left] at hsum
  exact (ENNReal.div_le_iff (by norm_num) (by simp)).2
    (by simpa [mul_comm] using hm.trans hsum)

theorem physicalBox_volume {a ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    volume (physicalBox a ρ r) = ENNReal.ofReal (a*ρ^2*r^4/120) := by
  rw [physicalBox, volume_pi_pi, Fin.prod_univ_three]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true, Real.volume_Icc]
  have hw : 0 ≤ r/3+r*ρ/8-(r/3-r*ρ/8) := by nlinarith [mul_nonneg hr hρ]
  rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (mul_nonneg hw hw)]
  congr 1
  ring

/-- The box implies a content lower bound with an explicit scale coefficient. -/
theorem content3_lower {a ρ r : ℝ} {H : Set Ambient}
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hbox : physicalBox a ρ r ⊆ H) :
    ENNReal.ofReal (a*ρ^2*r^4/960) ≤ content3 H := by
  refine le_trans ?_ (volume_le_content3 H)
  have hvol := measure_mono (μ := volume) hbox
  rw [physicalBox_volume hρ hr] at hvol
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).2
  rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_mul (by positivity)]
  convert hvol using 2
  ring

end KKM.QuarticFinslerThickness
