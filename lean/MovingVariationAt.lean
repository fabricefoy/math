import MovingVariation

open Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace MovingVariation
open KKM.ShortGeodesicChart KKM.ManifoldLength KKM.GaussLemma

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]

set_option maxHeartbeats 2400000 in
/-- At an arbitrary manifold point, use a normalized refinement while
    retaining the original atlas's path-length distance. -/
theorem exists_reversed_variation_at (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      p ∈ (B.chart (Sum.inr p)).source ∧ B.chart (Sum.inr p) p = 0 ∧
      (∀ a b, B.pathLengthDistance a b = A.pathLengthDistance a b) ∧
      ∃ (g : ShortExponential (christoffelAcceleration (B.metric (Sum.inr p)).Γ) 0)
        (c : KKM.NormalChartLength.Data E), c.center = 0 ∧ c.g = (B.metric (Sum.inr p)).g ∧
        c.exp = (fun v => g.endpoint (0, v)) ∧
        ∀ᶠ y in 𝓝 (0 : E), ∃ C : AffineChord B ((B.chart (Sum.inr p)).symm 0)
            ((B.chart (Sum.inr p)).symm y), C.Minimizing ∧
          EqOn C.pos ((B.chart (Sum.inr p)).symm ∘ fun t => (g.path (0, c.log y) t).1) times ∧
          HasFDerivAt (fun w => A.pathLengthDistance p ((B.chart (Sum.inr p)).symm w) ^ 2)
            ((-2 : ℝ) • (B.metric (Sum.inr p)).g y (-(g.path (0, c.log y) 1).2)) y ∧
          KKM.AffineSubchord.affinePhase (g.path (0, c.log y)) 1 0 0 =
            (y, -(g.path (0, c.log y) 1).2) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (KKM.AffineSubchord.affinePhase (g.path (0, c.log y)) 1 0)
              (spray (christoffelAcceleration (B.metric (Sum.inr p)).Γ)
                (KKM.AffineSubchord.affinePhase (g.path (0, c.log y)) 1 0 t)) (Icc 0 1) t := by
  obtain ⟨B, R, hpB, h0, hn, hsm, _⟩ :=
    FrameRefinement.exists_normalized_refinement_with_chart A hA i p hp hΓ
  let j : ι ⊕ M := Sum.inr p
  have hz : (0 : E) ∈ (B.chart j).target := by
    rw [← h0]
    exact (B.chart j).map_source hpB
  have hdom : (0 : E) ∈ (B.metric j).domain := B.domain j ▸ hz
  have hΓ' := (hsm 0 hdom).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have hn' : ∀ v : E, (B.metric j).g 0 v v = ‖v‖^2 := fun v =>
    (hn v v).trans (real_inner_self_eq_norm_sq v)
  obtain ⟨g, c, hc, hg, he, hv⟩ := exists_ambient_reversed_variation B j hz hΓ' hn' hn
  have hd := FrameRefinement.distance_eq R
  have hp' : (B.chart j).symm 0 = p := by
    rw [← h0, (B.chart j).left_inv hpB]
  refine ⟨B, R, hpB, h0, hd, g, c, hc, hg, he, ?_⟩
  filter_upwards [hv] with y hy
  obtain ⟨C, hC, hpos, hder, hrev, hode⟩ := hy
  refine ⟨C, hC, hpos, ?_, hrev, hode⟩
  change HasFDerivAt (fun w => A.pathLengthDistance p ((B.chart j).symm w) ^ 2) _ y
  rw [hp'] at hder
  simpa only [hd] using hder

end MovingVariation
