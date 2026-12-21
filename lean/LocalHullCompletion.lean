import LocalAtlasBetweenness
import RegularMetricHullCompletion

open Set Filter Metric
open UniformSpace (Completion)
open scoped Topology ContDiff

namespace KKM.LocalHullCompletion

open ManifoldLength EinsteinRepeatedAmbientHull RegularMetricCompletion NormalChartLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- The canonical inclusion preserves the original finite stages and the
omitted extremality witness, using all metric-between points in the completion. -/
def PreservesHull (A : MetricAtlas ι E M) (S : Set M) : Prop :=
  let f : M → Completion M := (↑)
  let H := hull A S
  let H' := metricHull (f '' S)
  (∀ n, metricStage (f '' S) n = f '' stage A S n) ∧
    H' = f '' H ∧ closure H' = f '' closure H ∧ IsCompact (closure H') ∧
    (interior (closure H')).Nonempty ∧ ¬ IsClosed H' ∧
    ∀ z ∈ closure H, z ∉ H →
      (∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
        ∀ D : AffineChord A a b, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ z) →
      f z ∈ closure H' ∧ f z ∉ H' ∧
      ∀ a ∈ closure H', ∀ b ∈ closure H', f z ≠ a → f z ≠ b →
        dist a (f z) + dist (f z) b ≠ dist a b

theorem exists_neighborhood_preserves_hull [WeaklyLocallyCompactSpace M] (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hd : dist = A.pathLengthDistance) (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ U ∈ 𝓝 p, ∀ S : Set M, closure (hull A S) ⊆ U →
      IsCompact (closure (hull A S)) →
      (interior (closure (hull A S))).Nonempty → ¬ IsClosed (hull A S) →
      PreservesHull A S := by
  obtain ⟨R,hR,hiff⟩ := LocalAtlasBetweenness.exists_ball_iff A hA hd i p hp hΓ
  obtain ⟨T,hT,ht⟩ := AtlasMetricHullCompletion.completion_of_atlas_hull (A := A) p
  refine ⟨ball p (min R (T / 2)),ball_mem_nhds _ (lt_min hR (half_pos hT)),?_⟩
  intro S hsub hcompact hinterior hn
  have hsmall : hull A S ⊆ closedBall p (T / 2) :=
    subset_closure.trans (hsub.trans
      ((ball_subset_ball (min_le_right R (T / 2))).trans ball_subset_closedBall))
  obtain ⟨hstage,hh,hcl,hc,hi,hnot,he⟩ :=
    ht (T / 2) ⟨half_pos hT,half_lt_self hT⟩ S
      (fun a ha b hb => hiff a (ball_subset_ball (min_le_left _ _) (hsub ha))
        b (ball_subset_ball (min_le_left _ _) (hsub hb))) hsmall hcompact
  exact ⟨hstage,hh,hcl,hc,hi hinterior,hnot hn,he⟩

#print axioms exists_neighborhood_preserves_hull
end KKM.LocalHullCompletion
