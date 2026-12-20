import InterpolationTreeDirectional
import Mathlib.Topology.Order.Monotone

/-! A one-sided first variation from the lower squared-distance inequality. -/

open Set Filter Metric
open scoped unitInterval Topology

namespace KKM.InterpolationTreeClipping

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The radius-normalized Euclidean comparison inner product. -/
def radialPair (g : Interpolation X) (p b x : X) (s t : ℝ) : ℝ :=
  ((s*dist b p)^2+(t*dist x p)^2-dist (g.point p b s) (g.point p x t)^2)/(2*s*t)

theorem radialPair_swap (g : Interpolation X) (p b x : X) (s t : ℝ) :
    radialPair g p b x s t = radialPair g p x b t s := by
  unfold radialPair
  rw [dist_comm (g.point p b s)]
  ring

private theorem ray_dist {g : Interpolation X} (hs : EndpointSpeed g) (p x : X)
    {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) : dist (g.point p x s) p = s*dist x p := by
  rw [dist_comm x p]
  exact (hs p x ⟨s,h⟩).1

private theorem radialPair_abs_le {g : Interpolation X} (hs : EndpointSpeed g) (p b x : X)
    {s t : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) (ht₀ : t ∈ Ioc (0:ℝ) 1) :
    |radialPair g p b x s t| ≤ dist b p*dist x p := by
  let B := g.point p b s
  let Y := g.point p x t
  have hB : dist B p = s*dist b p := ray_dist hs p b ⟨hs₀.1.le,hs₀.2⟩
  have hY : dist Y p = t*dist x p := ray_dist hs p x ⟨ht₀.1.le,ht₀.2⟩
  have h₁ := pow_le_pow_left₀ (dist_nonneg (x := B) (y := Y))
    (show dist B Y ≤ dist B p+dist Y p by rw [dist_comm Y p]; exact dist_triangle ..) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg (dist B p-dist Y p))
    (abs_dist_sub_le B Y p) 2
  rw [sq_abs,hB,hY] at h₂
  rw [hB,hY] at h₁
  have hd : 0 < 2*s*t := mul_pos (mul_pos (by norm_num) hs₀.1) ht₀.1
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hd).2
    change _ ≤ (s*dist b p)^2+(t*dist x p)^2-dist B Y^2
    nlinarith only [h₁]
  · apply (div_le_iff₀ hd).2
    change (s*dist b p)^2+(t*dist x p)^2-dist B Y^2 ≤ _
    nlinarith only [h₂]

private theorem radialPair_antitone {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X)
    {s t u : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (hu : u ∈ Ioc (0:ℝ) 1) (hut : u ≤ t) :
    radialPair g p b x s t ≤ radialPair g p b x s u := by
  let a : I := ⟨u/t,div_nonneg hu.1.le ht.1.le,(div_le_one ht.1).2 hut⟩
  let B := g.point p b s
  let Y := g.point p x t
  let Z := g.point p x u
  have ha : (a:ℝ)*t = u := div_mul_cancel₀ _ ht.1.ne'
  have he : g.interp p Y a = Z := by
    have h := g.subsegment p x (a := 0) (b := t) (u := a) (by constructor <;> norm_num)
      ⟨ht.1.le,ht.2⟩ ht.1.le a.2
    rw [g.left,mul_zero,zero_add,ha] at h
    exact h
  have hB : dist p B = s*dist b p := (dist_comm ..).trans
    (ray_dist hs p b ⟨hs₀.1.le,hs₀.2⟩)
  have hY : dist p Y = t*dist x p := (dist_comm ..).trans
    (ray_dist hs p x ⟨ht.1.le,ht.2⟩)
  have h := hc.lower B p Y a
  rw [he] at h
  simp only [splitCost,hB,hY,dist_comm Y B,dist_comm Z B] at h
  unfold radialPair
  have hd : 0 < 2*s := mul_pos (by norm_num) hs₀.1
  have h' :
      (a:ℝ)*((s*dist b p)^2+(t*dist x p)^2-dist B Y^2) ≤
        (s*dist b p)^2+(u*dist x p)^2-dist B Z^2 := by
    rw [← ha]
    nlinarith only [h]
  change ((s*dist b p)^2+(t*dist x p)^2-dist B Y^2)/(2*s*t) ≤
    ((s*dist b p)^2+(u*dist x p)^2-dist B Z^2)/(2*s*u)
  apply (div_le_div_iff₀ (mul_pos hd ht.1) (mul_pos hd hu.1)).2
  rw [← ha]
  rw [← ha] at h'
  have hh := mul_le_mul_of_nonneg_right h' (mul_nonneg hd.le ht.1.le)
  linarith only [hh]

private def radialSup (g : Interpolation X) (p b x : X) (s : ℝ) :=
  sSup (radialPair g p b x s '' Ioo (0:ℝ) 1)

private theorem radialPair_bdd {g : Interpolation X} (hs : EndpointSpeed g) (p b x : X)
    {s : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) :
    BddAbove (radialPair g p b x s '' Ioo (0:ℝ) 1) :=
  ⟨dist b p*dist x p,fun _ ⟨_,ht,he⟩ => he ▸
    (le_abs_self _).trans (radialPair_abs_le hs p b x hs₀ ⟨ht.1,ht.2.le⟩)⟩

private theorem radialPair_tendsto {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X)
    {s : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (radialPair g p b x s) (𝓝[>] (0:ℝ)) (𝓝 (radialSup g p b x s)) := by
  apply AntitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr zero_lt_one) _
    (radialPair_bdd hs p b x hs₀)
  exact fun t ht u hu htu => radialPair_antitone hc hs p b x hs₀ ⟨hu.1,hu.2.le⟩
    ⟨ht.1,ht.2.le⟩ htu

private theorem eventually_unit : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  exact self_mem_nhdsWithin

private theorem sq_slope {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X)
    {s : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun t => (dist (g.point p b s) (g.point p x t)^2-dist (g.point p b s) p^2)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*s*radialSup g p b x s)) := by
  have hzero : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have h := (hzero.mul_const ((dist x p)^2)).sub
    ((radialPair_tendsto hc hs p b x hs₀).const_mul (2*s))
  simp only [zero_mul,zero_sub] at h
  rw [show -(2*s*radialSup g p b x s) = -2*s*radialSup g p b x s by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_unit] with t ht
  unfold radialPair
  rw [ray_dist hs p b ⟨hs₀.1.le,hs₀.2⟩]
  field_simp [hs₀.1.ne',ht.1.ne']; ring

private theorem dist_slope {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X)
    (hb : b ≠ p) {s : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun t => (dist (g.point p b s) (g.point p x t)-dist (g.point p b s) p)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (-radialSup g p b x s/dist b p)) := by
  let B := g.point p b s
  have hB : dist B p = s*dist b p := ray_dist hs p b ⟨hs₀.1.le,hs₀.2⟩
  have hbp : 0 < dist b p := dist_pos.mpr hb
  have hBp : 0 < dist B p := hB ▸ mul_pos hs₀.1 hbp
  have hg : Tendsto (g.point p x) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have h := (g.continuousOn p x).continuousWithinAt
      (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    rw [ContinuousWithinAt,g.left] at h
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact h.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hdCont : Continuous (fun y : X => dist B y) := continuous_const.dist continuous_id
  have hdist := (hdCont.tendsto p).comp hg
  change Tendsto (fun t => dist B (g.point p x t)) _ (𝓝 (dist B p)) at hdist
  have h := (sq_slope hc hs p b x hs₀).div (hdist.add_const (dist B p))
    (by linarith only [hBp] : dist B p+dist B p ≠ 0)
  have he : (-2*s*radialSup g p b x s)/(dist B p+dist B p) =
      -radialSup g p b x s/dist b p := by rw [hB]; field_simp [hbp.ne',hs₀.1.ne']; ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_unit] with t ht
  change ((dist B (g.point p x t)^2-dist B p^2)/t)/(dist B (g.point p x t)+dist B p) = _
  have hn : 0 < dist B (g.point p x t)+dist B p := add_pos_of_nonneg_of_pos dist_nonneg hBp
  field_simp [ht.1.ne',hn.ne']; ring

/-- Shortening the fixed ray preserves its normalized one-sided slope.
Lower comparison gives one inequality and the triangle inequality along
the fixed ray gives the other. -/
private theorem radialSup_eq {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X)
    {s : ℝ} (hs₀ : s ∈ Ioc (0:ℝ) 1) :
    radialSup g p b x s = radialSup g p b x 1 := by
  have h1 : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  by_cases hbp : b = p
  · subst b
    have hz {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
        radialPair g p p x v =ᶠ[𝓝[>] (0:ℝ)] (fun _ => (0:ℝ)) := by
      filter_upwards [eventually_unit] with t ht
      rw [radialPair,g.same p ⟨hv.1.le,hv.2⟩,dist_comm p (g.point p x t),
        ray_dist hs p x ⟨ht.1.le,ht.2.le⟩]
      simp
    have hzero {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) : radialSup g p p x v = 0 :=
      tendsto_nhds_unique (radialPair_tendsto hc hs p p x hv)
        (tendsto_const_nhds.congr' (hz hv).symm)
    rw [hzero hs₀,hzero h1]
  have hA := radialPair_tendsto hc hs p b x h1
  have hS := radialPair_tendsto hc hs p b x hs₀
  apply le_antisymm
  · have hB := dist_slope hc hs p b x hbp h1
    simp only [g.right] at hB
    have hh := le_of_tendsto_of_tendsto hB (dist_slope hc hs p b x hbp hs₀) (by
      filter_upwards [eventually_unit] with t ht
      apply div_le_div_of_nonneg_right _ ht.1.le
      have h := dist_triangle b (g.point p b s) (g.point p x t)
      have h' := (hs p b ⟨s,hs₀.1.le,hs₀.2⟩).2
      change dist (g.point p b s) b = _ at h'
      change _ = (1-s)*dist p b at h'
      rw [dist_comm b (g.point p b s),h',dist_comm p b] at h
      rw [ray_dist hs p b ⟨hs₀.1.le,hs₀.2⟩]
      linarith only [h])
    exact neg_le_neg_iff.mp ((div_le_div_iff_of_pos_right (dist_pos.mpr hbp)).1 hh)
  · apply le_of_tendsto_of_tendsto hA hS
    filter_upwards [eventually_unit] with t ht
    rw [radialPair_swap g p b x 1 t,radialPair_swap g p b x s t]
    exact radialPair_antitone hc hs p x b ⟨ht.1,ht.2.le⟩ h1 hs₀ hs₀.2

/-- The limiting radial comparison inner product for two rays. -/
def tangentGram (g : Interpolation X) (p b x : X) : ℝ := radialSup g p b x 1

/-- Equal radial scales give the same limit as the one-sided slope at the
original fixed endpoint. -/
theorem diagonal_radial_limit {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X) :
    Tendsto (fun t => radialPair g p b x t t) (𝓝[>] (0:ℝ)) (𝓝 (tangentGram g p b x)) := by
  have h1 : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (radialPair_tendsto hc hs p b x h1) (tendsto_const_nhds (x := tangentGram g p b x))
  · filter_upwards [eventually_unit] with t ht
    rw [radialPair_swap g p b x 1 t,radialPair_swap g p b x t t]
    exact radialPair_antitone hc hs p x b ⟨ht.1,ht.2.le⟩ h1 ⟨ht.1,ht.2.le⟩ ht.2.le
  · filter_upwards [eventually_unit] with t ht
    rw [tangentGram,← radialSup_eq hc hs p b x ⟨ht.1,ht.2.le⟩]
    exact le_csSup (radialPair_bdd hs p b x ⟨ht.1,ht.2.le⟩) ⟨t,ht,rfl⟩

theorem tangentGram_firstVariation {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p b x : X) :
    HasDerivWithinAt (fun t => dist b (g.point p x t)^2)
      (-2*tangentGram g p b x) (Ioi (0:ℝ)) 0 := by
  have h := sq_slope hc hs p b x (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  simp only [g.right,mul_one] at h
  rw [hasDerivWithinAt_iff_tendsto_slope' (not_mem_Ioi_self)]
  apply h.congr
  intro t
  rw [slope_def_field,g.left,sub_zero]

end

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.diagonal_radial_limit
#print axioms KKM.InterpolationTreeClipping.tangentGram_firstVariation
