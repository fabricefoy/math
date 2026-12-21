import InnamiSmoothPatch
import FrameRefinement
import CubicHullLocalTrap

open Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace Innami

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortSegmentMinimization KKM.HullInterpolation

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace M]

/-- Center a metric-normalized chart at the marked point. Convexity for
the original minimizing chords is convexity for the same chords in the refinement. -/
theorem exists_normalized_data (G : SmoothRiemannianAtlas ι E M) (p : M)
    (hd : ∀ a b, dist a b = G.toMetricAtlas.pathLengthDistance a b) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement G.toMetricAtlas B),
      (0 : E) ∈ (B.chart (Sum.inr p)).target ∧ (B.chart (Sum.inr p)).symm 0 = p ∧
      (∀ v, (B.metric (Sum.inr p)).g 0 v v = ‖v‖^2) ∧
      (∀ x ∈ (B.chart (Sum.inr p)).target, ContDiffAt ℝ ∞ (B.metric (Sum.inr p)).Γ x) ∧
      (∀ a b, dist a b = B.pathLengthDistance a b) ∧
      (∀ Q : Set M, MinimizingConvex G.toMetricAtlas Q → MinimizingConvex B Q) ∧
      ∃ (i : ι) (q : PartialHomeomorph E E),
        B.chart (Sum.inr p) = (G.chart i).trans q.symm ∧
        ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target := by
  obtain ⟨i, hi⟩ := G.covers p
  let A := G.toMetricAtlas
  have ht (j k : ι) (x : E) (hx : x ∈ (A.chart j).target)
      (hy : (A.chart j).symm x ∈ (A.chart k).source) :
      ContDiffAt ℝ 3 (A.chart k ∘ (A.chart j).symm) x :=
    (G.transition j k x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B, R, hp, hz, hn, hΓ, q, hq, hqs, hqsi⟩ :=
    FrameRefinement.exists_normalized_refinement_with_chart A ht i p hi
    (fun x hx => KKM.CubicHullLocalTrap.smooth_atlas_connection G i x (A.domain i ▸ hx))
  let j : ι ⊕ M := Sum.inr p
  have hc : (0 : E) ∈ (B.chart j).target := hz ▸ (B.chart j).map_source hp
  have hcenter : (B.chart j).symm 0 = p := hz ▸ (B.chart j).left_inv hp
  refine ⟨B,R,hc,hcenter,fun v => (hn v v).trans (real_inner_self_eq_norm_sq v),
    fun x hx => hΓ x (B.domain j ▸ hx),fun a b => (hd a b).trans
      (FrameRefinement.distance_eq R a b).symm,?_,⟨i,q,hq,hqs,hqsi⟩⟩
  intro Q hQ a ha b hb D hD t ht
  obtain ⟨C, hC, hpos, _⟩ := (R.minimizing_iff D.pos D.length).mpr ⟨D,hD,rfl,rfl⟩
  rw [← hpos]
  exact hQ a ha b hb C hC ht

set_option maxHeartbeats 1200000 in
/-- At every point of a smooth metric atlas, the dense patch-center and
Hausdorff-dimension conclusion holds for all nonempty minimizing-convex
sets in one sufficiently small neighborhood. -/
theorem density_and_dimension_at_point (G : SmoothRiemannianAtlas ι E M) (p : M)
    (hd : ∀ a b, dist a b = G.toMetricAtlas.pathLengthDistance a b) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M)
      (g : ShortExponential (christoffelAcceleration (B.metric (Sum.inr p)).Γ) (0 : E)),
      ∃ U ∈ 𝓝 p, ∀ Q : Set M, Q ⊆ U → Q.Nonempty → MinimizingConvex G.toMetricAtlas Q →
        ∃ y ∈ Q,
          let e : M → E := B.chart (Sum.inr p)
          let d := Module.finrank ℝ (Submodule.span ℝ (pairLog g (e y) '' (e '' Q)))
          (∀ x ∈ Q, x ∈ closure {z | z ∈ Q ∧ PatchCenter
            (fun z v => g.endpoint (z,v)) (pairLog g) (e '' Q) d (e z)}) ∧
          dimH Q = (d : ℝ≥0∞) := by
  obtain ⟨B,_,hc,hp,hn,hΓ,hD,hQ,_⟩ := exists_normalized_data G p hd
  obtain ⟨g,U,hU,h⟩ := innami B (Sum.inr p)
    ((hΓ 0 hc).of_le (WithTop.coe_le_coe.mpr le_top)) hc hn hD
  exact ⟨B,g,U,hp ▸ hU,fun Q hsub hne hconv => h Q hsub hne (hQ Q hconv)⟩

set_option maxHeartbeats 1200000 in
/-- The intrinsic local patch theorem at an arbitrary point. The auxiliary
coordinate chart is smoothly compatible with an original atlas chart.
Convexity and Hausdorff dimension are taken in the original manifold. -/
theorem smooth_innami_at_point (G : SmoothRiemannianAtlas ι E M) (p : M)
    (hd : ∀ a b, dist a b = G.toMetricAtlas.pathLengthDistance a b) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement G.toMetricAtlas B)
      (i : ι) (q : PartialHomeomorph E E)
      (g : ShortExponential (christoffelAcceleration (B.metric (Sum.inr p)).Γ) (0 : E)),
      B.chart (Sum.inr p) = (G.chart i).trans q.symm ∧
      ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target ∧
      (0 : E) ∈ (B.chart (Sum.inr p)).target ∧ (B.chart (Sum.inr p)).symm 0 = p ∧
      ∃ U ∈ 𝓝 p,
        (∀ a ∈ U, ∀ b ∈ U, ∃ D : AffineChord G.toMetricAtlas a b, D.Minimizing ∧
          ∀ t ∈ Icc (0 : ℝ) 1, B.chart (Sum.inr p) (D.pos t) =
            g.endpoint (B.chart (Sum.inr p) a, t • pairLog g (B.chart (Sum.inr p) a)
              (B.chart (Sum.inr p) b))) ∧
        ∀ Q : Set M, Q ⊆ U → Q.Nonempty → MinimizingConvex G.toMetricAtlas Q →
        ∃ y ∈ Q,
          let e : M → E := B.chart (Sum.inr p)
          let P := e '' Q
          let d := Module.finrank ℝ (Submodule.span ℝ (pairLog g (e y) '' P))
          Q ⊆ (B.chart (Sum.inr p)).source ∧
          (∀ z ∈ Q, Module.finrank ℝ (Submodule.span ℝ (pairLog g (e z) '' P)) ≤ d) ∧
          dimH Q = (d : ℝ≥0∞) ∧ ∀ x ∈ Q,
            x ∈ closure {z | z ∈ Q ∧ SmoothGeodesicPatch g P d (e z)} := by
  obtain ⟨B,R,hc,hp,hn,hΓ,hD,hQ,i,q,hq,hqs,hqsi⟩ := exists_normalized_data G p hd
  have hs : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (B.metric (Sum.inr p)).Γ x :=
    (show ∀ᶠ x in 𝓝 (0 : E), x ∈ (B.chart (Sum.inr p)).target from
      (B.chart (Sum.inr p)).open_target.mem_nhds hc).mono hΓ
  obtain ⟨g,U,hU,hch,h⟩ := smooth_innami_patch B (Sum.inr p) hc hs hn hD
  refine ⟨B,R,i,q,g,hq,hqs,hqsi,hc,hp,U,hp ▸ hU,?_,
    fun Q hsub hne hconv => h Q hsub hne (hQ Q hconv)⟩
  intro a ha b hb
  obtain ⟨D,hD,hpos⟩ := hch a ha b hb
  obtain ⟨C,hC,hEq,_⟩ := (R.minimizing_iff D.pos D.length).mpr ⟨D,hD,rfl,rfl⟩
  exact ⟨C,hC,fun t ht => by rw [hEq]; exact hpos t ht⟩

#print axioms exists_normalized_data
#print axioms density_and_dimension_at_point
#print axioms smooth_innami_at_point

end Innami
