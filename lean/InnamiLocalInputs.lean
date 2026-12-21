import InnamiLocalChord
import InnamiAtlasDimension

open Set Filter Metric
open scoped Topology

namespace Innami

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- A single neighborhood supplies both the original minimizing chords
    and the intrinsic Hausdorff comparison for every subset in it. -/
theorem exists_local_manifold_inputs (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hp : p ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ U ∈ 𝓝 ((A.chart i).symm p), ∀ Q : Set M, Q ⊆ U →
      Q ⊆ (A.chart i).source ∧ dimH Q = dimH (A.chart i '' Q) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∃ D : AffineChord A a b, D.Minimizing ∧
        ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
          g.endpoint (A.chart i a, t • pairLog g (A.chart i a) (A.chart i b)) := by
  obtain ⟨V, hV, hch⟩ := exists_normal_chord_neighborhood A i g hΓ hp hinner
  obtain ⟨R, hR, hT, hd⟩ := atlas_dimH_local A hp hinner hdist
  let e := A.chart i
  have hp' : e.symm p ∈ e.source := e.map_target hp
  have hc : ContinuousAt e (e.symm p) :=
    (e.continuousOn _ hp').continuousAt (e.open_source.mem_nhds hp')
  have hb : e ⁻¹' closedBall p R ∈ 𝓝 (e.symm p) := by
    apply hc
    rw [e.right_inv hp]
    exact closedBall_mem_nhds _ hR
  refine ⟨V ∩ e ⁻¹' closedBall p R ∩ e.source,
    inter_mem (inter_mem hV hb) (e.open_source.mem_nhds hp'), ?_⟩
  intro Q hQ
  have hQs : Q ⊆ e.source := fun _ hx => (hQ hx).2
  have hQb : e '' Q ⊆ closedBall p R := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hQ hx).1.2
  exact ⟨hQs, hd Q hQs hQb, fun a ha b hb => hch a (hQ ha).1.1 b (hQ hb).1.1⟩

end Innami
