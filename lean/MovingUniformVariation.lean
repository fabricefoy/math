import MovingPairEnergy

open Set Filter Metric
open scoped Topology
namespace MovingUniformVariation
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.NormalChartLength KKM.ManifoldLength KKM.ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 3200000 in
/-- A single neighborhood works for all pairs; the derivative is taken in
    the second endpoint, with the radial vector supplied by Gauss' lemma. -/
theorem exists_uniform_distance_derivative (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) :
    ∃ R > (0 : ℝ), ball p R ⊆ (A.chart i).target ∧
      ∀ x ∈ ball p R, ∃ radial : E → E, ContinuousOn radial (ball p R) ∧
        ∀ y ∈ ball p R, (x,y) ∈ g.segmentDomain ∧
          HasFDerivAt (fun w => dist ((A.chart i).symm x) ((A.chart i).symm w)^2)
            ((2 : ℝ) • (A.metric i).g y (radial y)) y ∧
          (A.metric i).g y (radial y) (radial y) =
            (A.metric i).g x (pairLog g x y) (pairLog g x y) := by
  let m := A.metric i
  have hdom : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hp' : p ∈ m.domain := A.domain i ▸ hp
  obtain ⟨R₀, hR₀, _, hr⟩ := exists_radialEnergy_neighborhood g hΓ hdom hp'
  have he := MovingPairEnergy.eventually_pair_distance_sq A i g hΓ hp hn
  have he' : ∀ᶠ ab in 𝓝 (p,p), ∀ᶠ cd in 𝓝 ab,
      A.pathLengthDistance ((A.chart i).symm cd.1) ((A.chart i).symm cd.2)^2 =
        m.g cd.1 (pairLog g cd.1 cd.2) (pairLog g cd.1 cd.2) :=
    eventually_eventually_nhds.mpr he
  have ht : ∀ᶠ ab : E × E in 𝓝 (p,p), ab.1 ∈ (A.chart i).target :=
    (continuous_fst.tendsto (p,p)).eventually ((A.chart i).open_target.mem_nhds hp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (he'.and ht)
  let R := min (R₀ / 2) (δ / 2)
  have hR : 0 < R := lt_min (half_pos hR₀) (half_pos hδ)
  have hR₀' : R ≤ R₀ := (min_le_left _ _).trans (half_le_self hR₀.le)
  have hRδ : R < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hpair {x y : E} (hx : x ∈ ball p R) (hy : y ∈ ball p R) :
      (x,y) ∈ ball (p,p) δ := max_lt (hx.trans hRδ) (hy.trans hRδ)
  have hclosed {x : E} (hx : x ∈ ball p R) : x ∈ closedBall p R₀ :=
    (ball_subset_closedBall hx |> fun h => closedBall_subset_closedBall hR₀' h)
  refine ⟨R, hR, ?_, ?_⟩
  · intro x hx
    exact (hsub (hpair hx hx)).2
  intro x hx
  obtain ⟨radial, hrc, hrad⟩ := hr x (hclosed hx)
  refine ⟨radial, hrc.mono (fun _ hy => hclosed hy), ?_⟩
  intro y hy
  obtain ⟨hs, hder, hnorm⟩ := hrad y (hclosed hy)
  have hcont : ContinuousAt (fun w : E => (x,w)) y :=
    continuousAt_const.prodMk continuousAt_id
  have heq := hcont.tendsto.eventually (hsub (hpair hx hy)).1
  have heq' : (fun w => dist ((A.chart i).symm x) ((A.chart i).symm w)^2) =ᶠ[𝓝 y]
      (fun w => m.g x (pairLog g x w) (pairLog g x w)) := by
    filter_upwards [heq] with w hw
    change A.pathLengthDistance ((A.chart i).symm x) ((A.chart i).symm w)^2 = _ at hw
    simpa only [hd] using hw
  exact ⟨hs, hder.congr_of_eventuallyEq heq', hnorm⟩

end MovingUniformVariation

#print axioms MovingUniformVariation.exists_uniform_distance_derivative
