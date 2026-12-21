import MovingCommonTrap

open Set Filter Metric
open scoped Topology
namespace MovingAmbientPaths
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 5000000 in
/-- The ambient ball at any sufficiently close pair is path accessible
    from its center, even allowing points outside the coordinate chart as
    potential competitors. All points of this ball are trapped in the chart. -/
theorem exists_ball_paths (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∃ R > (0 : ℝ), ∀ a ∈ ball p R, ∀ b ∈ ball p R,
      ∀ z ∈ ball ((A.chart i).symm b)
          (dist ((A.chart i).symm b) ((A.chart i).symm a)),
        ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = (A.chart i).symm b ∧
          γ 1 = z ∧ MapsTo γ (Icc 0 1)
            (ball ((A.chart i).symm b)
              (dist ((A.chart i).symm b) ((A.chart i).symm a))) := by
  let e := A.chart i
  let p₀ := e.symm p
  obtain ⟨R₀, hR₀, htarget, htrap⟩ := MovingCommonTrap.exists_joint_trap A i g hΓ hp hn hd
  have hp₀ : p₀ ∈ e.source := e.map_target hp
  have hO : ∀ᶠ z in 𝓝 p₀, z ∈ e.source ∧ e z ∈ ball p R₀ := by
    have hc : ContinuousAt e p₀ :=
      (e.continuousOn _ hp₀).continuousAt (e.open_source.mem_nhds hp₀)
    have he : e p₀ = p := e.right_inv hp
    exact (show ∀ᶠ z in 𝓝 p₀, z ∈ e.source from e.open_source.mem_nhds hp₀).and
      (hc.tendsto.eventually (he ▸ ball_mem_nhds p hR₀))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hO
  have hclose : ∀ᶠ a in 𝓝 p, dist (e.symm a) p₀ < δ/3 := by
    have hc := (e.continuousOn_symm _ hp).continuousAt (e.open_target.mem_nhds hp)
    exact hc.tendsto.eventually (ball_mem_nhds p₀ (by positivity))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp
    (hclose.and (ball_mem_nhds p hR₀))
  refine ⟨R, hR, ?_⟩
  intro a ha b hb z hz
  have ha' := (hRsub ha).1
  have hb' := (hRsub hb).1
  have hb₀ : b ∈ ball p R₀ := (hRsub hb).2
  have hz₀ : z ∈ ball p₀ δ := by
    have hh := dist_triangle z (e.symm b) p₀
    have hh' := dist_triangle (e.symm b) p₀ (e.symm a)
    change dist z (e.symm b) < dist (e.symm b) (e.symm a) at hz
    rw [dist_comm p₀ (e.symm a)] at hh'
    change dist z p₀ < δ
    linarith
  obtain ⟨hzs, hzc⟩ := hsub hz₀
  have h := htrap (e z) hzc b hb₀
  have hlen := h.2.1
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, g.segment (e z,b) t ∈ (A.metric i).domain :=
    fun t ht => (h.2.2 t ht).1
  have hr : dist (e.symm b) (e.symm (e z)) <
      dist (e.symm b) (e.symm a) := by
    rw [e.left_inv hzs, dist_comm (e.symm b) z]
    exact hz
  obtain ⟨γ, hc, h0, h1, hm⟩ := MovingBallPaths.path_in_ball A i g hd
    (e.map_source hzs) (htarget hb₀) h.1 hstay hlen hr
  exact ⟨γ, hc, h0, h1.trans (e.left_inv hzs), hm⟩

end MovingAmbientPaths

#print axioms MovingAmbientPaths.exists_ball_paths
