import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Filter Metric
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform scaling stays in an open inverse-chart source. -/
theorem eventually_scaled_source {p : E} {U : Set (E × E)} {l : E × E → E}
    (hU : U ∈ 𝓝 (p, 0)) (hl : ContinuousAt l (p, p)) (h0 : l (p, p) = 0) :
    ∀ᶠ ab : E × E in 𝓝 (p, p), ∀ t ∈ Icc (0 : ℝ) 1, (ab.1, t • l ab) ∈ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have h1 : ∀ᶠ ab : E × E in 𝓝 (p, p), dist ab.1 p < r :=
    continuousAt_fst (ball_mem_nhds _ hr)
  have h2 : ∀ᶠ ab : E × E in 𝓝 (p, p), ‖l ab‖ < r := by
    have h : ball (0 : E) r ∈ 𝓝 (l (p, p)) := by
      rw [h0]
      exact ball_mem_nhds _ hr
    have hh : ∀ᶠ ab in 𝓝 (p, p), l ab ∈ ball (0 : E) r := hl h
    simpa only [mem_ball, dist_zero_right] using hh
  filter_upwards [h1, h2] with ab ha hb
  intro t ht
  apply hsub
  change max (dist ab.1 p) (dist (t • l ab) 0) < r
  refine max_lt ha ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hb

end Innami
