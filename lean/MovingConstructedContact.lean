import MovingAmbientPaths

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace MovingConstructedContact
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.RegularHullContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 6000000 in
/-- Construct the actual contact for a compact geodesically convex
    coordinate set in one common normal trap. -/
theorem exists_contact_in_frame (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∃ R > (0 : ℝ), ∀ (K : Set E), IsCompact K → K ⊆ ball p R →
      (∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x,y) t ∈ K) →
      ∀ a ∈ frontier K, ∀ b ∈ K,
      0 < dist ((A.chart i).symm a) ((A.chart i).symm b) →
      ((A.chart i).symm b) ∈ interior ((A.chart i).symm '' K) →
      dist ((A.chart i).symm b) ((A.chart i).symm a) =
        infDist ((A.chart i).symm b) (frontier ((A.chart i).symm '' K)) →
      ∀ L : E ≃L[ℝ] E, (∀ v w, (A.metric i).g a (L v) (L w) = ⟪v,w⟫_ℝ) →
      ∃ c : InscribedContact E ((A.chart i).symm '' K) ((A.chart i).symm a),
        c.center = (A.chart i).symm b ∧
        c.radius = dist ((A.chart i).symm a) ((A.chart i).symm b) ∧
        (g.path (g.endpointChart.symm (a,b)) 0).2 = c.radius • L c.normal ∧
        c.chart ⁻¹' ((A.chart i).symm '' K) = {v | a + L v ∈ K} := by
  obtain ⟨R₀, hR₀, ht, htrap⟩ := MovingCommonTrap.exists_joint_trap A i g hΓ hp hn hd
  obtain ⟨R₁, hR₁, hpaths⟩ := MovingAmbientPaths.exists_ball_paths A i g hΓ hp hn hd
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (MovingCompactContact.eventually_contact A i g hΓ hp hn hd)
  let R := min R₀ (min R₁ δ)
  have hR : 0 < R := lt_min hR₀ (lt_min hR₁ hδ)
  have h0 : R ≤ R₀ := min_le_left _ _
  have h1 : R ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : R ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, hR, ?_⟩
  intro K hK hKR hconv a ha b hb hr hy hnear L hL
  have haK : a ∈ K := hK.isClosed.closure_eq ▸ ha.1
  have haR := hKR haK
  have hbR := hKR hb
  have ha0 : a ∈ ball p R₀ := (ball_subset_ball h0) haR
  have hb0 : b ∈ ball p R₀ := (ball_subset_ball h0) hbR
  have ha' : a ∈ (A.chart i).target := ht ha0
  have hb' : b ∈ (A.chart i).target := ht hb0
  have ho : ∃ o : M, o ∉ (A.chart i).symm '' K := by
    have hac : a ∈ closure Kᶜ := by rw [closure_compl]; exact ha.2
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hac _
      ((A.chart i).open_target.mem_nhds ha')
    refine ⟨(A.chart i).symm w, ?_⟩
    rintro ⟨v, hv, he⟩
    have he' := congrArg (A.chart i) he
    have hv' : v ∈ (A.chart i).target := ht ((ball_subset_ball h0) (hKR hv))
    rw [(A.chart i).right_inv hv', (A.chart i).right_inv hw] at he'
    exact hw' (he' ▸ hv)
  obtain ⟨o, ho⟩ := ho
  have hab : (a,b) ∈ ball (p,p) δ := by
    change max (dist a p) (dist b p) < δ
    exact (max_lt haR hbR).trans_le h2
  have hK0 : K ⊆ (A.chart i).target := fun _ hx => ht ((ball_subset_ball h0) (hKR hx))
  have htrap' : ∀ x ∈ K, ∀ y ∈ K, (x,y) ∈ g.endpointChart.target ∧
      g.endpointChart.symm (x,y) ∈ g.source ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (g.path (g.endpointChart.symm (x,y)) t).1 ∈ K ∧
        g.endpoint (x,t • pairLog g x y) = (g.path (g.endpointChart.symm (x,y)) t).1 := by
    intro x hx y hy
    have hh := htrap x ((ball_subset_ball h0) (hKR hx)) y
      ((ball_subset_ball h0) (hKR hy))
    exact ⟨hh.1.1.1, hh.1.1.2, fun t ht => ⟨hconv x hx y hy t ht, (hh.2.2 t ht).2⟩⟩
  obtain ⟨c, hc, hrad, hvel, hpre⟩ := hsub hab L K o hL hK hK0 ha ho hr hy hnear
    (fun z hz => hpaths a ((ball_subset_ball h1) haR) b
      ((ball_subset_ball h1) hbR) z hz) htrap'
  exact ⟨c, hc, hrad, hvel, hpre⟩

end MovingConstructedContact

#print axioms MovingConstructedContact.exists_contact_in_frame
