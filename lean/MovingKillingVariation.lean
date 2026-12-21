import MovingVelocityVariation
import StationaryFlowContact

open Set Filter
open scoped Topology
namespace MovingKillingVariation
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.ManifoldLength KKM.StationaryFlowContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 4000000 in
/-- Uniform moving-center variation on the same short segment, with Killing
    transport back to its initial endpoint. -/
theorem eventually_killing_variation (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) (X : E → E)
    (hX : ∀ x ∈ (A.metric i).domain, DifferentiableAt ℝ X x)
    (hK : ∀ x ∈ (A.metric i).domain, ∀ v,
      (A.metric i).g x (fderiv ℝ X x v + (A.metric i).Γ x v (X x)) v = 0) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ (y : ℝ → E) (s T : ℝ), y s = ab.2 →
      HasDerivAt y (T • X (y s)) s →
      HasDerivAt (fun t => dist ((A.chart i).symm ab.1) ((A.chart i).symm (y t)) ^ 2)
        (2 * T * (A.metric i).g ab.1 (g.path (g.endpointChart.symm ab) 0).2
          (X ab.1)) s := by
  let m := A.metric i
  have hdom : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hp' : p ∈ m.domain := A.domain i ▸ hp
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hs : ∀ᶠ ab in 𝓝 (p,p), ∀ t ∈ Icc (0 : ℝ) 1,
      (g.path (g.endpointChart.symm ab) t).1 ∈ m.domain := by
    have hh := g.stays_near m.domain (hdom.mem_nhds hp')
    exact hi.tendsto.eventually (hz₀.symm ▸ hh)
  have hsource : ∀ᶠ ab in 𝓝 (p,p), g.endpointChart.symm ab ∈ g.source :=
    hi.tendsto.eventually (hz₀.symm ▸ g.source_open.mem_nhds g.rest_mem)
  have hv := MovingVelocityVariation.eventually_distance_derivative_velocity A i g hΓ hp hn hd
  filter_upwards [hs, hsource, hv,
    g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem] with ab hst hsrc hF htar
  intro y s T hy hdy
  let z := g.endpointChart.symm ab
  let γ := fun t => (g.path z t).1
  let u := fun t => (g.path z t).2
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (u t) (Icc 0 1) t := by
    intro t ht
    simpa [γ, u, Function.comp_def, spray] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hsrc t ht)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (-(m.Γ (γ t) (u t) (u t))) (Icc 0 1) t := by
    intro t ht
    simpa [γ, u, Function.comp_def, spray, christoffelAcceleration] using
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hsrc t ht)
  have h0 : γ 0 = ab.1 := by
    dsimp [γ]
    rw [g.initial _ hsrc]
    exact g.inverse_initial_position htar
  have h1 : γ 1 = ab.2 := congrArg Prod.snd (g.endpointChart.right_inv htar)
  have hk := killing_pairing_along_geodesic m X hst hγ hu hX hK
    (t := 1) (show (1 : ℝ) ∈ Icc 0 1 by simp)
  change m.g (γ 1) (X (γ 1)) (u 1) = m.g (γ 0) (X (γ 0)) (u 0) at hk
  change HasFDerivAt _ ((2 : ℝ) • m.g ab.2 (u 1)) ab.2 at hF
  have hF' : HasFDerivAt
      (fun w => dist ((A.chart i).symm ab.1) ((A.chart i).symm w)^2)
      ((2 : ℝ) • m.g ab.2 (u 1)) (y s) := hy.symm ▸ hF
  have hmove := hF'.comp_hasDerivAt s hdy
  have he : (((2 : ℝ) • m.g ab.2 (u 1)) (T • X (y s))) =
      2 * T * m.g ab.1 (u 0) (X ab.1) := by
    rw [hy, ← h1, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [m.symmetric _ (hst 1 (by simp)) (u 1) (X (γ 1)), hk, h0]
    have h0d : ab.1 ∈ m.domain := by rw [← h0]; exact hst 0 (by simp)
    rw [m.symmetric _ h0d (X ab.1) (u 0)]
    simp only [smul_eq_mul]
    ring
  change HasDerivAt _ _ _
  exact he ▸ hmove

end MovingKillingVariation

#print axioms MovingKillingVariation.eventually_killing_variation
