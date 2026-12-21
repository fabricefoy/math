import RegularMetricCompletion

open Set Filter Metric Topology UniformSpace

namespace KKM.RegularMetricCompletion

variable {R M Y E : Type*} [TopologicalSpace R] [TopologicalSpace M]
  [MetricSpace Y] [CompleteSpace Y] [MetricSpace E] {i : R → M} {f : R → Y}

private theorem local_limit (hi : IsDenseInducing i) (x : M) {U : Set M}
    (hx : x ∈ U) (hU : IsOpen U) (g : M → E) (hg : ContinuousOn g U)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ a b : R, i a ∈ U → i b ∈ U → dist (f a) (f b) ≤ K * dist (g (i a)) (g (i b))) :
    ∃ y, Tendsto f (comap i (𝓝 x)) (𝓝 y) := by
  haveI := hi.comap_nhds_neBot x
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  let r := ε / (2 * (K + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hu : U ∩ g ⁻¹' ball (g x) r ∈ 𝓝 x := by
    apply inter_mem (hU.mem_nhds hx)
    exact (hg x hx).continuousAt (hU.mem_nhds hx) (ball_mem_nhds _ hr)
  refine ⟨f '' (i ⁻¹' (U ∩ g ⁻¹' ball (g x) r)),?_,?_⟩
  · exact mem_map.mpr (mem_of_superset (preimage_mem_comap hu)
      fun a ha => mem_image_of_mem f ha)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb',rfl⟩
    have htri := dist_triangle (g (i a)) (g x) (g (i b))
    have hdist : dist (g (i a)) (g (i b)) ≤ 2*r := by
      have ha' := mem_ball.mp ha.2
      have hb'' := mem_ball.mp hb'.2
      rw [dist_comm (g x)] at htri
      linarith
    apply (hb a b ha.1 hb'.1).trans_lt
    refine (mul_le_mul_of_nonneg_left hdist hK).trans_lt ?_
    have he : 2 * (K + 1) * r = ε := by dsimp [r]; field_simp
    nlinarith

/-- The map from the regular part into its completion extends continuously
across a missing stratum whenever the local coordinate Lipschitz bound
holds for regular points on both sides. -/
theorem extend_continuous_of_local_bound (hi : IsDenseInducing i)
    (h : ∀ x : M, ∃ (U : Set M), x ∈ U ∧ IsOpen U ∧
      ∃ g : M → E, ContinuousOn g U ∧ ∃ K ≥ (0 : ℝ),
        ∀ a b : R, i a ∈ U → i b ∈ U → dist (f a) (f b) ≤ K * dist (g (i a)) (g (i b))) :
    Continuous (hi.extend f) ∧ ∀ a, hi.extend f (i a) = f a := by
  have hh (x : M) : ∃ y, Tendsto f (comap i (𝓝 x)) (𝓝 y) := by
    obtain ⟨U,hx,hU,g,hg,K,hK,hb⟩ := h x
    exact local_limit hi x hx hU g hg K hK hb
  exact ⟨hi.continuous_extend hh,hi.extend_eq' hh⟩

/-- Once extended continuously, any continuous upper bound for the distance
on regular points holds for all points of the chart. -/
theorem extend_pair_bound {F : M → Y} (hi : IsDenseInducing i) (hF : Continuous F)
    (hFreg : ∀ a, F (i a) = f a) {U : Set M} (hU : IsOpen U)
    (B : M × M → ℝ) (hB : ContinuousOn B (U ×ˢ U))
    (hb : ∀ a b : R, i a ∈ U → i b ∈ U → dist (f a) (f b) ≤ B (i a,i b))
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    dist (F x) (F y) ≤ B (x,y) := by
  let j : R × R → M × M := Prod.map i i
  have hd : IsDenseInducing j := hi.prodMap hi
  haveI := hd.comap_nhds_neBot (x,y)
  have hT : Tendsto j (comap j (𝓝 (x,y))) (𝓝 (x,y)) := Filter.map_comap_le
  have hBc := (hB (x,y) ⟨hx,hy⟩).continuousAt
    ((hU.prod hU).mem_nhds (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩))
  have hdist : Continuous (fun z : M × M => dist (F z.1) (F z.2)) :=
    (hF.comp continuous_fst).dist (hF.comp continuous_snd)
  apply le_of_tendsto_of_tendsto (hdist.continuousAt.tendsto.comp hT) (hBc.tendsto.comp hT)
  filter_upwards [preimage_mem_comap ((hU.prod hU).mem_nhds
    (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩))] with p hp
  change dist (F (i p.1)) (F (i p.2)) ≤ B (i p.1,i p.2)
  simpa only [hFreg] using hb p.1 p.2 hp.1 hp.2

#print axioms extend_continuous_of_local_bound
#print axioms extend_pair_bound

end KKM.RegularMetricCompletion
