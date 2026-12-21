import MovingBallPaths
import MovingRadialVelocity

open Set Filter Metric
open scoped Topology
namespace MovingCommonTrap
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 5000000 in
/-- One coordinate ball works for every pair, including the rescaling
    identity and the ambient length comparison. -/
theorem exists_joint_trap (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∃ R > (0 : ℝ), ball p R ⊆ (A.chart i).target ∧
      ∀ x ∈ ball p R, ∀ y ∈ ball p R,
        (x,y) ∈ g.segmentDomain ∧
        dist ((A.chart i).symm x) ((A.chart i).symm y)^2 =
          (A.metric i).g x (pairLog g x y) (pairLog g x y) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x,y) t ∈ (A.metric i).domain ∧
          g.endpoint (x,t • pairLog g x y) = g.segment (x,y) t := by
  have hdom : IsOpen (A.metric i).domain := by
    rw [A.domain i]; exact (A.chart i).open_target
  have hp' : p ∈ (A.metric i).domain := A.domain i ▸ hp
  have hq (x v : E) (s : ℝ) : christoffelAcceleration (A.metric i).Γ (x, s • v) =
      s^2 • christoffelAcceleration (A.metric i).Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hL : ∃ K, ∃ S ∈ 𝓝 (p,(0 : E)),
      LipschitzOnWith K (spray (christoffelAcceleration (A.metric i).Γ)) S :=
    (((KKM.VariationalFlow.christoffel_spray_contDiffAt hΓ).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hnear : ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ g.source ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (g.path z t).1 ∈ (A.metric i).domain) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.endpoint (z.1,t • z.2) = (g.path z t).1 :=
    (show ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ g.source from
      g.source_open.mem_nhds g.rest_mem).and
      ((g.stays_near _ (hdom.mem_nhds hp')).and
        (MovingRadialVelocity.eventually_rescale g hq hL))
  have hpair := hi.tendsto.eventually (hz₀.symm ▸ hnear)
  have hfirst : ∀ᶠ ab : E × E in 𝓝 (p,p), (ab.1,(0 : E)) ∈
      g.endpointChart.source ∩ g.source := by
    have hc : Continuous (fun ab : E × E => (ab.1,(0 : E))) :=
      continuous_fst.prodMk continuous_const
    exact (hc.tendsto (p,p)).eventually
      (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (g.source_open.mem_nhds g.rest_mem))
  have htgt : ∀ᶠ ab : E × E in 𝓝 (p,p), ab.1 ∈ (A.chart i).target :=
    (continuous_fst.tendsto (p,p)).eventually ((A.chart i).open_target.mem_nhds hp)
  have hall : ∀ᶠ ab in 𝓝 (p,p), ab.1 ∈ (A.chart i).target ∧
      ab ∈ g.segmentDomain ∧
      dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2)^2 =
        (A.metric i).g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ (A.metric i).domain ∧
        g.endpoint (ab.1,t • pairLog g ab.1 ab.2) = g.segment ab t := by
    filter_upwards [htgt, hfirst, hpair, g.endpointChart.open_target.mem_nhds
      g.endpointChart_base_mem,
      MovingPairEnergy.eventually_pair_distance_sq A i g hΓ hp hn] with ab ha hf hs htar he
    have hinit := g.inverse_initial_position htar
    refine ⟨ha, ⟨⟨htar, hs.1⟩, hf⟩, ?_, ?_⟩
    · simpa only [hd] using he
    · intro t ht
      exact ⟨hs.2.1 t ht, by
        have hh := hs.2.2 t ht
        rw [hinit] at hh
        exact hh⟩
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hall
  have hpair' {x y : E} (hx : x ∈ ball p R) (hy : y ∈ ball p R) :
      (x,y) ∈ ball (p,p) R := by
    change max (dist x p) (dist y p) < R
    exact max_lt hx hy
  exact ⟨R, hR, fun x hx => (hsub (hpair' hx hx)).1,
    fun x hx y hy => (hsub (hpair' hx hy)).2⟩

end MovingCommonTrap

#print axioms MovingCommonTrap.exists_joint_trap
