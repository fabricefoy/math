import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Filter
open scoped Topology

namespace Innami

variable {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth parametrization with a smooth local left inverse is locally
    bi-Lipschitz onto its image. -/
theorem local_bilipschitz {f : W → E} {g : E → W} {w : W}
    (hf : ContDiffAt ℝ 1 f w) (hg : ContDiffAt ℝ 1 g (f w))
    (hgf : ∀ᶠ v in 𝓝 w, g (f v) = v) :
    ∃ s ∈ 𝓝 w, ∃ K L, LipschitzOnWith K f s ∧
      LipschitzOnWith L g (f '' s) ∧ ∀ v ∈ s, g (f v) = v := by
  obtain ⟨K, s, hs, hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨L, t, ht, hL⟩ := hg.exists_lipschitzOnWith
  have hft : f ⁻¹' t ∈ 𝓝 w := hf.continuousAt ht
  let u := s ∩ f ⁻¹' t ∩ {v | g (f v) = v}
  have hu : u ∈ 𝓝 w := (inter_mem (inter_mem hs hft) hgf)
  refine ⟨u, hu, K, L, hK.mono (fun _ hx => hx.1.1), ?_, fun _ hx => hx.2⟩
  apply hL.mono
  rintro _ ⟨v, hv, rfl⟩
  exact hv.1.2

end Innami
