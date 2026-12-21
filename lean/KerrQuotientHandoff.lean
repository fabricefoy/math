import KerrQuotientSmooth

open Set Filter Topology
open scoped Topology
open KKM KKM.Kerr KKM.ManifoldLength

namespace KKM.KerrQuotient

/-- Local restriction of the quotient stationary action. Values after leaving
this particular coordinate patch are irrelevant to its germ at time zero. -/
noncomputable def localAction (z : Regular) (s : ℝ) : Regular := by
  classical
  exact if h : stationary period (2 * Real.pi) twist s (z : KerrOrbit) ∈ patch.target then
    ⟨_, h⟩ else z

theorem localAction_agrees (z : Regular) :
    ∀ᶠ s : ℝ in 𝓝 0, ((localAction z s : Regular) : KerrOrbit) =
      stationary period (2 * Real.pi) twist s (z : KerrOrbit) := by
  classical
  filter_upwards [stationary_remains z] with s hs
  simp [localAction, hs]

theorem localAction_deriv (z : Regular) :
    HasDerivAt (fun s => chart (localAction z s))
      (contactCoordinates (CoordinateMetricJet.axis (0 : Fin 4))) 0 := by
  have he : (fun s => chart (localAction z s)) =ᶠ[𝓝 0]
      (fun s => contactCoordinates
        (patch.symm (stationary period (2 * Real.pi) twist s (z : KerrOrbit)))) :=
    (localAction_agrees z).mono fun s hs => by
      change chart (localAction z s) = _
      rw [chart_apply, hs]
  exact (stationary_chart_deriv z).congr_of_eventuallyEq he

/-- A chart identification transports the actual stationary action to any
ambient atlas. Metric and connection germ agreement are explicit inputs when
passing to a completion. -/
theorem stationary_deriv_in_ambient {M ι : Type} [TopologicalSpace M]
    (A : MetricAtlas ι E M) (i : ι) (j : Regular → M)
    (hj : ∀ z, A.chart i (j z) = chart z) (z : Regular) :
    HasDerivAt (fun s => A.chart i (j (localAction z s)))
      (contactCoordinates (CoordinateMetricJet.axis (0 : Fin 4))) 0 := by
  simpa only [hj] using localAction_deriv z

/-- A chart identification on the entire patch is automatically an open
embedding; the image lies in the indicated ambient chart. -/
theorem identified_patch_openEmbedding {M ι : Type} [TopologicalSpace M]
    (A : MetricAtlas ι E M) (i : ι) (j : Regular → M)
    (hsource : ∀ z, j z ∈ (A.chart i).source)
    (hchart : ∀ z, A.chart i (j z) = chart z) : IsOpenEmbedding j := by
  let e := chart.trans (A.chart i).symm
  have he : e.source = univ := by
    ext z
    simp only [e, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, mem_univ, iff_true]
    refine ⟨?_, ?_⟩
    · rw [chart_source]
      exact mem_univ _
    · rw [← hchart]
      exact (A.chart i).map_source (hsource z)
  have hj : (e : Regular → M) = j := by
    funext z
    change (A.chart i).symm (chart z) = j z
    rw [← hchart, (A.chart i).left_inv (hsource z)]
  exact hj ▸ e.to_isOpenEmbedding he

theorem identified_patch_germs {M ι : Type} [TopologicalSpace M]
    (A : MetricAtlas ι E M) (i : ι) (j : Regular → M)
    (hsource : ∀ z, j z ∈ (A.chart i).source)
    (hchart : ∀ z, A.chart i (j z) = chart z)
    (hg : ∀ y ∈ chart.target, (A.metric i).g y = connection.g y)
    (hΓ : ∀ y ∈ chart.target, (A.metric i).Γ y = connection.Γ y) :
    contactCoordinates testPoint ∈ (A.chart i).target ∧
      (∀ᶠ y in 𝓝 (contactCoordinates testPoint), (A.metric i).g y = kerrLengthConnection.g y) ∧
      (∀ᶠ y in 𝓝 (contactCoordinates testPoint), (A.metric i).Γ y = kerrLengthConnection.Γ y) := by
  let z : Regular := ⟨patch testPoint, patch.map_source test_mem⟩
  have hz : chart z = contactCoordinates testPoint := by
    simp [z, chart_apply, patch.left_inv test_mem]
  have hp : contactCoordinates testPoint ∈ (A.chart i).target := by
    rw [← hz, ← hchart]
    exact (A.chart i).map_source (hsource z)
  refine ⟨hp, ?_, ?_⟩
  · filter_upwards [chart.open_target.mem_nhds marked_target] with y hy
    exact hg y hy
  · filter_upwards [chart.open_target.mem_nhds marked_target] with y hy
    exact hΓ y hy

noncomputable def hull_of_identified_patch {M ι : Type} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι E M) (i : ι) (j : Regular → M)
    (hsource : ∀ z, j z ∈ (A.chart i).source)
    (hchart : ∀ z, A.chart i (j z) = chart z)
    (hg : ∀ y ∈ chart.target, (A.metric i).g y = connection.g y)
    (hΓ : ∀ y ∈ chart.target, (A.metric i).Γ y = connection.Γ y) :=
  let h := identified_patch_germs A i j hsource hchart hg hΓ
  KerrAmbient.kerr_ambient_ordinary_local A i h.1 h.2.1 h.2.2

#print axioms localAction_deriv
#print axioms stationary_deriv_in_ambient
#print axioms identified_patch_openEmbedding
#print axioms identified_patch_germs
#print axioms hull_of_identified_patch
end KKM.KerrQuotient
