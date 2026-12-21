import MovingNormalizedContact

open Set Filter
open scoped Topology InnerProductSpace
namespace MovingFrameVariation
open KKM.ManifoldLength KKM.ShortGeodesicChart

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 4000000 in
/-- Joint short-segment variation in any normalized affine frame at the
    contact. The terminal velocity here belongs to the center-to-contact
    segment. -/
theorem eventually_first_variation_in_frame (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) :
    ∀ᶠ ba in 𝓝 (p,p), ∀ (L : E ≃L[ℝ] E) (ν : E) (r : ℝ),
      (∀ v w, (A.metric i).g ba.2 (L v) (L w) = ⟪v,w⟫_ℝ) →
      (g.path (g.endpointChart.symm ba) 1).2 = (-r) • L ν →
      HasFDerivAt
        (fun v => dist ((A.chart i).symm (ba.2 + L v)) ((A.chart i).symm ba.1)^2)
        ((-2 * r) • innerSL ℝ ν) 0 := by
  filter_upwards [MovingVelocityVariation.eventually_distance_derivative_velocity
    A i g hΓ hp hn hd] with ba hF
  intro L ν r hL hu
  exact MovingNormalizedContact.first_variation_in_frame A i ba.2 ba.1 L ν
    (g.path (g.endpointChart.symm ba) 1).2 r hL hu hF

end MovingFrameVariation

#print axioms MovingFrameVariation.eventually_first_variation_in_frame
