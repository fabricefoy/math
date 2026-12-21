import CubicHullConjectures
import InnamiChartTransport

open Set Filter
open scoped Topology

namespace Innami

open KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]

/-- A minimizing convex set supplies the radial membership needed by
    the coordinate theorem, when the common normal segments are
    represented by actual minimizing ambient chords. -/
theorem atlas_normal_scale (A : MetricAtlas ι E M) (i : ι) (Q : Set M)
    (ex lg : E → E → E) (hconv : MinimizingConvex A Q)
    (hchord : ∀ a ∈ Q, ∀ b ∈ Q, ∃ D : AffineChord A a b, D.Minimizing ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        A.chart i (D.pos t) = ex (A.chart i a) (t • lg (A.chart i a) (A.chart i b)))
    (hleft : ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ∀ t ∈ Ioo (0 : ℝ) 1,
      lg y (ex y (t • lg y q)) = t • lg y q) :
    ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ∀ t ∈ Ioo (0 : ℝ) 1,
      ex y (t • lg y q) ∈ A.chart i '' Q ∧
        lg y (ex y (t • lg y q)) = t • lg y q := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  obtain ⟨D, hD, he⟩ := hchord a ha b hb
  refine ⟨⟨D.pos t, hconv a ha b hb D hD (Ioo_subset_Icc_self ht),
    he t (Ioo_subset_Icc_self ht)⟩, ?_⟩
  exact hleft _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht

end Innami
