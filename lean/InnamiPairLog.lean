import InnamiLocalNormalInverse
import ShortSegmentMinimization

open Set Filter
open scoped Topology

namespace Innami

open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1200000 in
/-- Uniform radial inversion for the endpoint chart of a short spray. -/
theorem eventually_pairLog_scale {A : E × E → E} {p : E}
    (g : ShortExponential A p) :
    ∀ᶠ ab : E × E in 𝓝 (p, p), ∀ t ∈ Icc (0 : ℝ) 1,
      pairLog g ab.1 (g.endpoint (ab.1, t • pairLog g ab.1 ab.2)) =
        t • pairLog g ab.1 ab.2 := by
  let c : PartialHomeomorph (E × E) (E × E) := g.endpointChart
  let l : E × E → E := fun ab => (c.symm ab).2
  have hc : ContinuousAt c.symm (p, p) :=
    (c.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (c.open_target.mem_nhds g.endpointChart_base_mem)
  have hl : ContinuousAt l (p, p) := continuousAt_snd.comp hc
  have h0 : l (p, p) = 0 := by
    have h := c.left_inv g.endpointChart_rest_mem
    have he : c (p, 0) = (p, p) := by
      change g.endpointChart (p, 0) = (p, p)
      rw [g.endpointChart_apply, g.endpoint_at_rest]
    rw [he] at h
    exact congrArg Prod.snd h
  have hs : ∀ᶠ ab : E × E in 𝓝 (p, p), ∀ t ∈ Icc (0 : ℝ) 1,
      (ab.1, t • l ab) ∈ c.source :=
    eventually_scaled_source (c.open_source.mem_nhds g.endpointChart_rest_mem) hl h0
  filter_upwards [hs] with ab hab
  intro t ht
  have h : c.symm (c (ab.1, t • l ab)) = (ab.1, t • l ab) :=
    c.left_inv (hab t ht)
  have he : c (ab.1, t • l ab) = (ab.1, g.endpoint (ab.1, t • l ab)) :=
    g.endpointChart_apply _
  rw [he] at h
  exact congrArg Prod.snd h

set_option maxHeartbeats 1200000 in
/-- Nearby endpoint pairs have the advertised normal inverse. -/
theorem eventually_pairLog_inverse {A : E × E → E} {p : E}
    (g : ShortExponential A p) :
    ∀ᶠ ab : E × E in 𝓝 (p, p),
      g.endpoint (ab.1, pairLog g ab.1 ab.2) = ab.2 := by
  let c : PartialHomeomorph (E × E) (E × E) := g.endpointChart
  have hc : c.target ∈ 𝓝 (p, p) := c.open_target.mem_nhds g.endpointChart_base_mem
  filter_upwards [hc] with ab hab
  have hi : (c.symm ab).1 = ab.1 := g.inverse_initial_position hab
  have he : c.symm ab = (ab.1, pairLog g ab.1 ab.2) :=
    Prod.ext hi rfl
  have h := c.right_inv hab
  rw [he] at h
  have he' : c (ab.1, pairLog g ab.1 ab.2) =
      (ab.1, g.endpoint (ab.1, pairLog g ab.1 ab.2)) := g.endpointChart_apply _
  rw [he'] at h
  exact congrArg Prod.snd h

end Innami
