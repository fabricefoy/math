import AtlasMetricHullCompletion
import MetricBetweenness
import FrameRefinement

open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace KKM.LocalAtlasBetweenness

open ManifoldLength ShortGeodesicChart GaussLemma NormalChartLength EinsteinRepeatedAmbientHull

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

theorem exists_ball_iff (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hd : dist = A.pathLengthDistance) (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ R > 0, ∀ a ∈ ball p R, ∀ b ∈ ball p R, ∀ z : M,
      dist a z + dist z b = dist a b ↔
        ∃ D : AffineChord A a b, D.Minimizing ∧ ∃ t ∈ times, D.pos t = z := by
  obtain ⟨B, R, hpB, h0, hn, hsm, _⟩ :=
    FrameRefinement.exists_normalized_refinement_with_chart A hA i p hp hΓ
  let j : ι ⊕ M := Sum.inr p
  have hz : (0 : E) ∈ (B.chart j).target := h0 ▸ (B.chart j).map_source hpB
  have h₂ := (hsm 0 (B.domain j ▸ hz)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have hI (v : E) : (B.metric j).g 0 v v = ‖v‖^2 :=
    (hn v v).trans (real_inner_self_eq_norm_sq v)
  have hdB : dist = B.pathLengthDistance := by
    funext a b
    exact (congrFun (congrFun hd a) b).trans (FrameRefinement.distance_eq R a b).symm
  obtain ⟨g⟩ := exists_christoffel_shortExponential (h₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
  have ht : Tendsto (fun x : M × M × M => (B.chart j x.1, B.chart j x.2.1, B.chart j x.2.2))
      (𝓝 (p,p,p)) (𝓝 ((0 : E),0,0)) := by
    have hc := (B.chart j).continuousAt hpB
    simpa only [← h0] using (hc.comp continuous_fst.continuousAt).prodMk
      ((hc.comp (continuous_fst.comp continuous_snd).continuousAt).prodMk
        (hc.comp (continuous_snd.comp continuous_snd).continuousAt))
  have he := ht.eventually (MetricBetweenness.eventually_ambient_betweenness B j g h₂ hz hI hdB)
  have hp₂ : Tendsto (fun ab : M × M => (B.chart j ab.1, B.chart j ab.2))
      (𝓝 (p,p)) (𝓝 ((0 : E),0)) := by
    have hc := (B.chart j).continuousAt hpB
    simpa only [← h0] using
      (hc.comp continuous_fst.continuousAt).prodMk (hc.comp continuous_snd.continuousAt)
  have hch := hp₂.eventually (eventually_ambient_chords g h₂ hz hI)
  obtain ⟨δ,hδ,htriple⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨ε,hε,hpair⟩ := Metric.mem_nhds_iff.mp hch
  obtain ⟨η,hη,hsrc⟩ := Metric.mem_nhds_iff.mp ((B.chart j).open_source.mem_nhds hpB)
  let r := min (δ / 3) (min ε (η / 3))
  have hr : 0 < r := lt_min (by positivity) (lt_min hε (by positivity))
  have hrδ : r ≤ δ / 3 := min_le_left _ _
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hrη : r ≤ η / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,?_⟩
  intro a ha b hb z
  have ha' : dist a p < r := ha
  have hb' : dist b p < r := hb
  have hsa : a ∈ (B.chart j).source := hsrc (show dist a p < η by linarith)
  have hsb : b ∈ (B.chart j).source := hsrc (show dist b p < η by linarith)
  have hh := hpair (show (a,b) ∈ ball (p,p) ε by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ha'.trans_le hrε,hb'.trans_le hrε⟩)
  have hCa := (B.chart j).left_inv hsa
  have hCb := (B.chart j).left_inv hsb
  constructor
  · intro hadd
    have hza := dist_triangle z a p
    have hab := dist_triangle a p b
    rw [dist_comm z a] at hza
    rw [dist_comm p b] at hab
    have hzp : dist z p < 3 * r := by linarith [dist_nonneg (x := z) (y := b)]
    have hsz : z ∈ (B.chart j).source := hsrc (show dist z p < η by linarith)
    have hh := htriple (show (a,z,b) ∈ ball (p,p,p) δ by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      exact ⟨by linarith, by linarith, by linarith⟩)
    simp only [mem_setOf_eq] at hh
    rw [hCa,hCb,(B.chart j).left_inv hsz] at hh
    obtain ⟨C,hC,t,ht,htz⟩ := hh hadd
    obtain ⟨D,hD,hpos,_⟩ := (R.minimizing_iff (a := a) (b := b) C.pos C.length).mpr ⟨C,hC,rfl,rfl⟩
    exact ⟨D,hD,t,ht,(congrFun hpos t).trans htz⟩
  · rintro ⟨D,hD,t,ht,heq⟩
    obtain ⟨D',hD',hpos,_⟩ := (R.minimizing_iff (a := a) (b := b) D.pos D.length).mp ⟨D,hD,rfl,rfl⟩
    simp only [mem_setOf_eq] at hh
    obtain ⟨_,_,C,hC,_,⟨J,_,hJ⟩,_,hu⟩ := hh
    have hCp : MapsTo C.pos times (B.chart j).source := by
      intro s hs
      rw [hJ hs]
      exact (B.chart j).map_target (B.domain j ▸ J.mem hs)
    have hchord : ∃ C : AffineChord B ((B.chart j).symm (B.chart j a))
        ((B.chart j).symm (B.chart j b)), C.Minimizing ∧
        MapsTo C.pos times (B.chart j).source ∧
        ∀ Q : AffineChord B ((B.chart j).symm (B.chart j a))
          ((B.chart j).symm (B.chart j b)), Q.Minimizing → EqOn Q.pos C.pos times :=
      ⟨C,hC,hCp,hu⟩
    rw [hCa,hCb] at hchord
    obtain ⟨C₁,hC₁,hC₁p,huniq⟩ := hchord
    rw [heq.symm, ← congrFun hpos t, huniq D' hD' ht]
    exact AtlasMetricHullCompletion.between_of_chord_in_chart hdB C₁ hC₁ j hC₁p ht

#print axioms exists_ball_iff
end KKM.LocalAtlasBetweenness
