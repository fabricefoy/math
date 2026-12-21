import RegularMetricCompletion

open Set Metric Topology
open UniformSpace (Completion)
open scoped Topology

namespace KKM.RegularMetricCompletion

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

/-- Iteration of metric betweenness, where betweenness is equality in the
triangle inequality. -/
def metricStage (S : Set M) : ℕ → Set M
  | 0 => S
  | n+1 => metricStage S n ∪ {z | ∃ a ∈ metricStage S n, ∃ b ∈ metricStage S n,
      dist a z + dist z b = dist a b}

def metricHull (S : Set M) : Set M := ⋃ n, metricStage S n

/-- The metric completion cannot add new points to any hull stage if the
stages are confined to a ball whose triple radius is inside the regular
isometric image. The bound concerns all between-points in the completion. -/
theorem metric_stages_dense_isometry {f : M → N} (hf : Isometry f)
    (S : Set M) (p : M) {r : ℝ} (hr : 0 < r)
    (hball : ball (f p) (4*r) ⊆ range f)
    (htrap : metricHull S ⊆ closedBall p r) (n : ℕ) :
    metricStage (f '' S) n = f '' metricStage S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext y
    change (y ∈ metricStage (f '' S) n ∨ _) ↔ _
    constructor
    · rintro (hy | ⟨a,ha,b,hb,hbetween⟩)
      · obtain ⟨x,hx,rfl⟩ := show y ∈ f '' metricStage S n from ih ▸ hy
        exact ⟨x,Or.inl hx,rfl⟩
      · rw [ih] at ha hb
        obtain ⟨a,ha,rfl⟩ := ha
        obtain ⟨b,hb,rfl⟩ := hb
        have h₁ := mem_closedBall.mp (htrap (mem_iUnion.mpr ⟨n,ha⟩))
        have h₂ := mem_closedBall.mp (htrap (mem_iUnion.mpr ⟨n,hb⟩))
        have h₃ : dist a b ≤ 2*r := by
          linarith [dist_triangle a p b,dist_comm p b]
        have h₄ : dist (f a) y ≤ 2*r := by
          rw [hf.dist_eq] at hbetween
          linarith [dist_nonneg (x := y) (y := f b)]
        have hy : y ∈ ball (f p) (4*r) := by
          apply mem_ball.mpr
          have h := dist_triangle y (f a) (f p)
          rw [dist_comm y (f a), hf.dist_eq] at h
          linarith
        obtain ⟨z,rfl⟩ := hball hy
        simp only [hf.dist_eq] at hbetween
        exact ⟨z,Or.inr ⟨a,ha,b,hb,hbetween⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      rcases hx with hx | ⟨a,ha,b,hb,hbetween⟩
      · exact Or.inl (ih.symm ▸ mem_image_of_mem f hx)
      · exact Or.inr ⟨f a,ih.symm ▸ mem_image_of_mem f ha,
          f b,ih.symm ▸ mem_image_of_mem f hb, by simpa only [hf.dist_eq] using hbetween⟩

theorem metric_hull_in_completion [WeaklyLocallyCompactSpace M] (p : M) :
    ∃ R > 0, ∀ r ∈ Ioo 0 R, ∀ S : Set M,
      metricHull S ⊆ closedBall p r →
      (∀ n, metricStage (((↑) : M → Completion M) '' S) n =
        ((↑) : M → Completion M) '' metricStage S n) ∧
      metricHull (((↑) : M → Completion M) '' S) = ((↑) : M → Completion M) '' metricHull S := by
  let f : M → Completion M := (↑)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
    (completion_openEmbedding.isOpen_range.mem_nhds (mem_range_self (f := f) p))
  refine ⟨ε/4,by positivity,?_⟩
  intro r hr S htrap
  have hball : ball (f p) (4*r) ⊆ range f := by
    apply (ball_subset_ball _).trans hsub
    linarith [hr.2]
  have hst := metric_stages_dense_isometry Completion.coe_isometry S p hr.1 hball htrap
  exact ⟨hst,by simp only [metricHull,hst,image_iUnion]⟩

/-- A confined metric hull with compact closure keeps its closure and its
omitted extreme points under completion. -/
theorem compact_closure_and_extreme_in_completion [WeaklyLocallyCompactSpace M] (p : M) :
    ∃ R > 0, ∀ r ∈ Ioo 0 R, ∀ S : Set M,
      let H := metricHull S
      let f : M → Completion M := (↑)
      let H' := metricHull (f '' S)
      H ⊆ closedBall p r → IsCompact (closure H) →
      closure H' = f '' closure H ∧ IsCompact (closure H') ∧
      (¬ IsClosed H → ¬ IsClosed H') ∧
      ∀ z ∈ closure H, z ∉ H →
        (∀ a ∈ closure H, ∀ b ∈ closure H, z ≠ a → z ≠ b →
          dist a z + dist z b ≠ dist a b) →
        f z ∈ closure H' ∧ f z ∉ H' ∧
          ∀ a ∈ closure H', ∀ b ∈ closure H', f z ≠ a → f z ≠ b →
            dist a (f z) + dist (f z) b ≠ dist a b := by
  obtain ⟨R,hR,hR'⟩ := metric_hull_in_completion p
  refine ⟨R,hR,?_⟩
  intro r hr S H f H' htrap hc
  have hf : Isometry f := Completion.coe_isometry
  have hh : H' = f '' H := (hR' r hr S htrap).2
  have hC : closure H' = f '' closure H := by
    rw [hh]
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) (hc.image hf.continuous).isClosed
    · exact image_closure_subset_closure_image hf.continuous
  refine ⟨hC,hC.symm ▸ hc.image hf.continuous,?_,?_⟩
  · intro hne hs
    apply hne
    apply isClosed_of_closure_subset
    intro z hz
    have hz' : f z ∈ H' := by rw [← hs.closure_eq,hC]; exact mem_image_of_mem f hz
    rw [hh] at hz'
    obtain ⟨w,hw,he⟩ := hz'
    exact hf.injective he ▸ hw
  · intro z hz hnot hext
    refine ⟨hC.symm ▸ mem_image_of_mem f hz,?_,?_⟩
    · rw [hh]
      rintro ⟨w,hw,he⟩
      exact hnot (hf.injective he ▸ hw)
    · rintro a ha b hb ha' hb' hbwt
      rw [hC] at ha hb
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      exact hext a ha b hb (fun h => ha' (congrArg f h))
        (fun h => hb' (congrArg f h)) (by simpa only [hf.dist_eq] using hbwt)

#print axioms metric_hull_in_completion
#print axioms compact_closure_and_extreme_in_completion

end KKM.RegularMetricCompletion
