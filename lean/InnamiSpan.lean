import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Filter Metric
open scoped Topology ENNReal

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The maximum exists even when the set of points is not closed. -/
theorem exists_max_logSpan (Q : Set E) (hQ : Q.Nonempty) (log : E → E → E) :
    ∃ x ∈ Q, ∀ y ∈ Q,
      Module.finrank ℝ (Submodule.span ℝ (log y '' Q)) ≤
        Module.finrank ℝ (Submodule.span ℝ (log x '' Q)) := by
  let rank (x : E) := Module.finrank ℝ (Submodule.span ℝ (log x '' Q))
  have hb : ∀ x, rank x ≤ Module.finrank ℝ E := fun x =>
    Submodule.finrank_le _
  have hf : (rank '' Q).Finite :=
    (Set.finite_Iic (Module.finrank ℝ E)).subset (by
      rintro _ ⟨x, _, rfl⟩
      exact hb x)
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ :=
    Set.exists_max_image (rank '' Q) id hf (hQ.image rank)
  exact ⟨x, hx, fun y hy => hmax (rank y) ⟨y, hy, rfl⟩⟩

/-- A smooth span parametrization and a locally Lipschitz inverse covering
    an open set give the two Hausdorff dimension inequalities. -/
theorem dimH_eq_of_span_cover (W : Submodule ℝ E) (Q : Set E)
    (s : Set W) (hs : Convex ℝ s) (f : W → E)
    (hf : ContDiffOn ℝ 1 f s) (hQ : Q ⊆ f '' s)
    (g : E → W)
    (hg : ∀ x ∈ Q, ∃ C, ∃ t ∈ 𝓝[Q] x, LipschitzOnWith C g t)
    {w : W} (hw : g '' Q ∈ 𝓝 w) :
    dimH Q = (Module.finrank ℝ W : ℝ≥0∞) := by
  apply le_antisymm
  · calc
      dimH Q ≤ dimH (f '' s) := dimH_mono hQ
      _ ≤ dimH s := hf.dimH_image_le hs Subset.rfl
      _ ≤ dimH (univ : Set W) := dimH_mono (subset_univ _)
      _ = _ := Real.dimH_univ_eq_finrank W
  · calc
      (Module.finrank ℝ W : ℝ≥0∞) = dimH (g '' Q) :=
        (Real.dimH_of_mem_nhds hw).symm
      _ ≤ dimH Q := dimH_image_le_of_locally_lipschitzOn hg

/-- The same bound for a normal domain that need not be convex. -/
theorem dimH_eq_of_local_span_cover (W : Submodule ℝ E) (Q : Set E)
    (s : Set W) (f : W → E)
    (hf : ∀ w ∈ s, ContDiffAt ℝ 1 f w) (hQ : Q ⊆ f '' s)
    (g : E → W)
    (hg : ∀ x ∈ Q, ∃ C, ∃ t ∈ 𝓝[Q] x, LipschitzOnWith C g t)
    {w : W} (hw : g '' Q ∈ 𝓝 w) :
    dimH Q = (Module.finrank ℝ W : ℝ≥0∞) := by
  apply le_antisymm
  · calc
      dimH Q ≤ dimH (f '' s) := dimH_mono hQ
      _ ≤ dimH s := dimH_image_le_of_locally_lipschitzOn (by
        intro x hx
        obtain ⟨C, t, ht, hC⟩ := (hf x hx).exists_lipschitzOnWith
        exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩)
      _ ≤ dimH (univ : Set W) := dimH_mono (subset_univ _)
      _ = _ := Real.dimH_univ_eq_finrank W
  · calc
      (Module.finrank ℝ W : ℝ≥0∞) = dimH (g '' Q) :=
        (Real.dimH_of_mem_nhds hw).symm
      _ ≤ dimH Q := dimH_image_le_of_locally_lipschitzOn hg

end Innami
