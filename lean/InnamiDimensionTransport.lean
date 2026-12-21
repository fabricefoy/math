import InnamiSpan
import InnamiInverseSeed
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter
open scoped Topology ENNReal

namespace Innami

/-- Local Lipschitz chart comparisons in both directions preserve
    Hausdorff dimension, including for nonclosed subsets. -/
theorem dimH_transport {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (f : X → Y) (g : Y → X) (s : Set X)
    (hinv : ∀ x ∈ s, g (f x) = x)
    (hf : ∀ x ∈ s, ∃ C, ∃ t ∈ 𝓝[s] x, LipschitzOnWith C f t)
    (hg : ∀ y ∈ f '' s, ∃ C, ∃ t ∈ 𝓝[f '' s] y, LipschitzOnWith C g t) :
    dimH (f '' s) = dimH s := by
  apply le_antisymm (dimH_image_le_of_locally_lipschitzOn hf)
  have he : g '' (f '' s) = s := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hinv z hz]
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hinv x hx⟩
  calc
    dimH s = dimH (g '' (f '' s)) := by rw [he]
    _ ≤ _ := dimH_image_le_of_locally_lipschitzOn hg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A normal-coordinate span cover with an open seed has exactly its
    linear dimension in the coordinate metric. -/
theorem dimH_of_normal_span (V : Submodule ℝ E) (Q : Set E)
    (exp log : E → E) (w : V)
    (hlogQ : ∀ q ∈ Q, log q ∈ V ∧ exp (log q) = q)
    (hexp : ∀ v : V, (v : E) ∈ log '' Q → ContDiffAt ℝ 1 exp (v : E))
    (hlog : ∀ q ∈ Q, ContDiffAt ℝ 1 log q)
    (hseed : ∀ᶠ v : V in 𝓝 w, exp (v : E) ∈ Q)
    (hinv : ∀ᶠ v : V in 𝓝 w, log (exp (v : E)) = (v : E)) :
    dimH Q = (Module.finrank ℝ V : ℝ≥0∞) := by
  let s : Set V := {v | (v : E) ∈ log '' Q}
  let f : V → E := fun v => exp (v : E)
  let g : E → V := fun q => V.orthogonalProjection (log q)
  have hf : ∀ v ∈ s, ContDiffAt ℝ 1 f v := by
    intro v hv
    exact (hexp v hv).comp v V.subtypeL.contDiff.contDiffAt
  have hQ : Q ⊆ f '' s := by
    intro q hq
    refine ⟨⟨log q, (hlogQ q hq).1⟩, ⟨q, hq, rfl⟩, (hlogQ q hq).2⟩
  have hg : ∀ q ∈ Q, ∃ C, ∃ t ∈ 𝓝[Q] q, LipschitzOnWith C g t := by
    intro q hq
    have hd : ContDiffAt ℝ 1 g q :=
      V.orthogonalProjection.contDiff.contDiffAt.comp q (hlog q hq)
    obtain ⟨C, t, ht, hC⟩ := hd.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  have hw : g '' Q ∈ 𝓝 w := by
    filter_upwards [hseed, hinv] with v hv hi
    exact ⟨exp (v : E), hv, by
      change V.orthogonalProjection (log (exp (v : E))) = v
      rw [hi, Submodule.orthogonalProjection_mem_subspace_eq_self]⟩
  exact dimH_eq_of_local_span_cover V Q s f hf hQ g hg hw

/-- The open seed and the normal inverse theorem supply the Hausdorff
    lower bound without assuming a separate open log image. -/
theorem dimH_of_normal_seed (V : Submodule ℝ E) (Q : Set E)
    (exp log : E → E) (w : V)
    (hw : (w : E) ∈ log '' Q)
    (hlogQ : ∀ q ∈ Q, log q ∈ V ∧ exp (log q) = q)
    (hex : ∃ D : E →L[ℝ] E, HasStrictFDerivAt exp D (w : E) ∧
      Function.Injective D)
    (hseed : ∀ᶠ v : V in 𝓝 w, exp (v : E) ∈ Q)
    (hexp : ∀ v : V, (v : E) ∈ log '' Q → ContDiffAt ℝ 1 exp (v : E))
    (hlog : ∀ q ∈ Q, ContDiffAt ℝ 1 log q) :
    dimH Q = (Module.finrank ℝ V : ℝ≥0∞) := by
  obtain ⟨q, hq, hqw⟩ := hw
  have heq : exp (w : E) = q := by rw [← hqw, (hlogQ q hq).2]
  have hlq : log (exp (w : E)) = (w : E) := by rw [heq, hqw]
  obtain ⟨D, hD, hi⟩ := hex
  have hinv := left_inv_near_seed V w exp log hD hi
    (heq ▸ (hlog q hq).continuousAt) hlq
    (hseed.mono fun v hv => (hlogQ _ hv).2)
  exact dimH_of_normal_span V Q exp log w hlogQ hexp hlog hseed hinv

end Innami
