import MovingAffineNormal

open Set Filter
open scoped Topology
namespace MovingReverseSegment
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.AffineSubchord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Reversal is the same short phase path, so its terminal velocity is
    the negative initial velocity of the forward path. -/
theorem eventually_reverse_velocity {A : E × E → E} {p : E}
    (g : ShortExponential A p)
    (hq : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k^2 • A (x,v))
    (hL : ∃ K, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ ab in 𝓝 (p,p),
      (g.path (g.endpointChart.symm (ab.2, ab.1)) 1).2 =
        -(g.path (g.endpointChart.symm ab) 0).2 := by
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hdata := short_geodesic_affine_data g hq hL
  have hdata' := hi.tendsto.eventually (hz₀.symm ▸ hdata)
  filter_upwards [hdata', g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem]
    with ab hdat htar
  let z := g.endpointChart.symm ab
  have h0 : g.path z 0 = z := g.initial _ hdat.1
  have h1 : (g.path z 1).1 = ab.2 := congrArg Prod.snd (g.endpointChart.right_inv htar)
  have hfst : z.1 = ab.1 := g.inverse_initial_position htar
  have hr := (hdat.2 1 (by simp) 0 (by simp)).2.1 (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hr' := congrArg Prod.snd hr
  simpa [affinePhase, h0, h1, hfst, z] using hr'

end MovingReverseSegment

#print axioms MovingReverseSegment.eventually_reverse_velocity
