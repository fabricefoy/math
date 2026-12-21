import HullStageDescent
import GaussLemma
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter
open scoped Topology InnerProductSpace

set_option maxHeartbeats 1200000

namespace TrappedLength

open KKM.GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a normalized chart the connection correction is small in operator
norm, uniformly in the velocity. -/
theorem eventually_hessian_bound (m : MetricConnection E) {p : E}
    (hp : p ∈ m.domain) (hn : ∀ v, m.g p v v = ‖v‖ ^ 2)
    (hΓ : ContinuousAt m.Γ p) :
    ∀ᶠ x in 𝓝 p, ∀ v : E,
      m.g x v v ≤ 2 * ‖v‖ ^ 2 - 2 * ⟪x - p, m.Γ x v v⟫_ℝ := by
  have hg : ContinuousAt m.g p := HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (m.deriv p hp)
  have hnormg : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ => ‖B‖) :=
    @continuous_norm (E →L[ℝ] E →L[ℝ] ℝ) inferInstance
  have hnormΓ : Continuous (fun B : E →L[ℝ] E →L[ℝ] E => ‖B‖) :=
    @continuous_norm (E →L[ℝ] E →L[ℝ] E) inferInstance
  have hg' : ∀ᶠ x in 𝓝 p, ‖m.g x - m.g p‖ < (1 / 2 : ℝ) := by
    have h : ContinuousAt (fun x => ‖m.g x - m.g p‖) p :=
      hnormg.continuousAt.comp (hg.sub continuousAt_const)
    apply h.eventually_lt continuousAt_const
    rw [sub_self, ContinuousLinearMap.opNorm_zero]
    norm_num
  have hΓ' : ∀ᶠ x in 𝓝 p, ‖x - p‖ * ‖m.Γ x‖ < (1 / 4 : ℝ) := by
    have h : ContinuousAt (fun x => ‖x - p‖ * ‖m.Γ x‖) p :=
      (continuousAt_id.sub continuousAt_const).norm.mul (hnormΓ.continuousAt.comp hΓ)
    exact h.eventually_lt continuousAt_const (by simp)
  filter_upwards [hg', hΓ'] with x hx hxΓ v
  have hgv : ‖(m.g x - m.g p) v v‖ ≤ ‖m.g x - m.g p‖ * ‖v‖ ^ 2 := by
    simpa only [pow_two, mul_assoc] using (m.g x - m.g p).le_opNorm₂ v v
  have hΓv : ‖m.Γ x v v‖ ≤ ‖m.Γ x‖ * ‖v‖ ^ 2 := by
    simpa only [pow_two, mul_assoc] using (m.Γ x).le_opNorm₂ v v
  have hi := abs_real_inner_le_norm (x - p) (m.Γ x v v)
  have hgval : |m.g x v v - ‖v‖ ^ 2| ≤ ‖m.g x - m.g p‖ * ‖v‖ ^ 2 := by
    simpa only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs, hn] using hgv
  have hΓval : ⟪x - p, m.Γ x v v⟫_ℝ ≤ ‖x - p‖ * (‖m.Γ x‖ * ‖v‖ ^ 2) :=
    (le_trans (le_trans (le_abs_self _) hi)
      (mul_le_mul_of_nonneg_left hΓv (norm_nonneg _)))
  have h1 := (abs_le.mp hgval).2
  have h2 := mul_le_mul_of_nonneg_right hx.le (sq_nonneg ‖v‖)
  have h3 := mul_le_mul_of_nonneg_right hxΓ.le (sq_nonneg ‖v‖)
  nlinarith only [h1, h2, h3, hΓval]

/-- Along a unit-speed affine geodesic the corrected squared chart
radius is convex. No minimizing hypothesis is used. -/
theorem convex_corrected {m : MetricConnection E} {p : E} {s : ℝ}
    {q u : ℝ → E}
    (hq : ∀ t ∈ Icc 0 s, HasDerivWithinAt q (u t) (Icc 0 s) t)
    (hu : ∀ t ∈ Icc 0 s,
      HasDerivWithinAt u (-(m.Γ (q t) (u t) (u t))) (Icc 0 s) t)
    (hspeed : ∀ t ∈ Icc 0 s, m.g (q t) (u t) (u t) = 1)
    (hbound : ∀ t ∈ Icc 0 s,
      m.g (q t) (u t) (u t) ≤ 2 * ‖u t‖ ^ 2 -
        2 * ⟪q t - p, m.Γ (q t) (u t) (u t)⟫_ℝ) :
    ConvexOn ℝ (Icc 0 s) (fun t => ‖q t - p‖ ^ 2 - t ^ 2 / 2) := by
  let f := fun t => ‖q t - p‖ ^ 2 - t ^ 2 / 2
  let d := fun t => 2 * ⟪q t - p, u t⟫_ℝ - t
  have hf (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt f (d t) (Icc 0 s) t := by
    have h := (((hq t ht).sub_const p).norm_sq).sub
      (((hasDerivWithinAt_id t (Icc 0 s)).pow 2).div_const 2)
    convert h using 1
    all_goals simp [f, d]
  have hd (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt d (2 * (‖u t‖ ^ 2 -
        ⟪q t - p, m.Γ (q t) (u t) (u t)⟫_ℝ) - 1) (Icc 0 s) t := by
    have h := ((((hq t ht).sub_const p).inner ℝ (hu t ht)).const_mul 2).sub
      (hasDerivWithinAt_id t (Icc 0 s))
    convert h using 1
    all_goals simp [d, inner_neg_right, real_inner_self_eq_norm_sq]
    all_goals ring
  have heq (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) s)) : deriv f t = d t :=
    ((hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv
  have h₂ (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) s)) :
      HasDerivAt (deriv f) (2 * (‖u t‖ ^ 2 -
        ⟪q t - p, m.Γ (q t) (u t) (u t)⟫_ℝ) - 1) t :=
    ((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun a ha => heq a ha)
  change ConvexOn ℝ (Icc 0 s) f
  refine convexOn_of_deriv2_nonneg (convex_Icc (𝕜 := ℝ) 0 s)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  change 0 ≤ deriv (deriv f) t
  rw [(h₂ t ht).deriv]
  linarith only [hbound t (interior_subset ht), hspeed t (interior_subset ht)]

/-- Every unit-speed geodesic arc contained in the small coordinate ball
has bounded parameter length, whether or not it minimizes. -/
theorem length_le (m : MetricConnection E) {p : E}
    (hp : p ∈ m.domain) (hn : ∀ v, m.g p v v = ‖v‖ ^ 2)
    (hΓ : ContinuousAt m.Γ p) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} {q u : ℝ → E}, 0 ≤ s →
      (∀ t ∈ Icc 0 s, ‖q t - p‖ ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt q (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u (-(m.Γ (q t) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, m.g (q t) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (eventually_hessian_bound m hp hn hΓ)
  have hr : ∀ᶠ r in 𝓝[≥] (0 : ℝ), r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr, self_mem_nhdsWithin] with r hr hr0 s q u hs hq hq' hu hv
  have hb (t : ℝ) (ht : t ∈ Icc 0 s) : q t ∈ Metric.ball p R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hq t ht).trans_lt hr
  have hc := convex_corrected hq' hu hv
    (fun t ht => hball (hb t ht) (u t))
  apply KKM.HullStageDescent.prefix_length_le (f := fun t => ‖q t - p‖ ^ 2) hs hr0 hc
  · exact pow_le_pow_left₀ (norm_nonneg _) (hq 0 ⟨le_rfl, hs⟩) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hq s ⟨hs, le_rfl⟩) 2
  · positivity

/-- Transfer the coordinate bound to a radial distance function. The
local equality and the sublevel-set containment are the chart mapping
conditions; they do not assert that the arc minimizes. -/
theorem length_le_of_radial_distance (m : MetricConnection E) {p : E}
    (hp : p ∈ m.domain) (hn : ∀ v, m.g p v v = ‖v‖ ^ 2)
    (hΓ : ContinuousAt m.Γ p) {D : E → ℝ}
    (hD : ∀ᶠ x in 𝓝 p, D x = ‖x - p‖)
    (hsub : ∀ U ∈ 𝓝 p, ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ x, D x ≤ r → x ∈ U) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} {q u : ℝ → E}, 0 ≤ s →
      (∀ t ∈ Icc 0 s, D (q t) ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt q (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u (-(m.Γ (q t) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, m.g (q t) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  have hU : {x | D x = ‖x - p‖} ∈ 𝓝 p := hD
  filter_upwards [length_le m hp hn hΓ, hsub _ hU] with r hr hru s q u hs hq hq' hu hv
  apply hr hs _ hq' hu hv
  intro t ht
  rw [← hru _ (hq t ht)]
  exact hq t ht

end TrappedLength
