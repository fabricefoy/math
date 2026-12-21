import MovingKillingVariation
import RegularHullContact

open Set Filter
open scoped Topology InnerProductSpace
namespace MovingContactVariation
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.RegularHullContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 4000000 in
/-- Convert the uniform Killing variation to the positive scalar convention
    used by the inscribed-contact selector. The normal is represented in the
    chart at the initial endpoint. -/
theorem eventually_contact_variation (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) (X : E → E)
    (hX : ∀ x ∈ (A.metric i).domain, DifferentiableAt ℝ X x)
    (hK : ∀ x ∈ (A.metric i).domain, ∀ v,
      (A.metric i).g x (fderiv ℝ X x v + (A.metric i).Γ x v (X x)) v = 0)
    (V : M → E) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ {Q : Set M} {q : M} (c : InscribedContact E Q q)
      (y : ℝ → M) (z : ℝ → E) (s : ℝ) (ν : E),
      q = (A.chart i).symm ab.1 → c.center = y s →
      (y =ᶠ[𝓝 s] fun t => (A.chart i).symm (z t)) → z s = ab.2 →
      HasDerivAt z (X (z s)) s →
      (g.path (g.endpointChart.symm ab) 0).2 = c.radius • ν →
      (A.metric i).g ab.1 ν (X ab.1) = ⟪c.normal, V q⟫_ℝ →
      HasDerivAt (fun t => dist (y t) q ^ 2)
        ((2 * c.radius) * ⟪c.normal, V q⟫_ℝ) s := by
  filter_upwards [MovingKillingVariation.eventually_killing_variation A i g hΓ hp hn hd
    X hX hK] with ab hvar
  intro Q q c y z s ν hq hc hy hz hdz hv hpair
  have hdz' : HasDerivAt z ((1 : ℝ) • X (z s)) s := by simpa using hdz
  have h := hvar z s 1 hz hdz'
  have he : 2 * (1 : ℝ) * (A.metric i).g ab.1
      (g.path (g.endpointChart.symm ab) 0).2 (X ab.1) =
      (2 * c.radius) * ⟪c.normal, V q⟫_ℝ := by
    rw [hv, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hpair]
    ring
  have heq : (fun t => dist ((A.chart i).symm ab.1) ((A.chart i).symm (z t)) ^ 2)
      =ᶠ[𝓝 s] (fun t => dist (y t) q ^ 2) := by
    filter_upwards [hy] with t ht
    rw [ht, hq, dist_comm]
  exact he ▸ h.congr_of_eventuallyEq heq.symm

end MovingContactVariation

#print axioms MovingContactVariation.eventually_contact_variation
