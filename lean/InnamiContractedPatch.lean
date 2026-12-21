import InnamiLocalPatch
import Mathlib.Analysis.InnerProductSpace.Projection

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Transfer an open interpolation disk by a smooth radial contraction.
    The two normal charts and the contraction are supplied with their
    differentials; no closedness of Q is used. -/
theorem contracted_patch (Q : Set E) (V W : Submodule ℝ E)
    (ex ey ly C : E → E) (w : V)
    (Dex DC : E →L[ℝ] E)
    (hex : HasStrictFDerivAt ex Dex (w : E)) (hexinj : Function.Injective Dex)
    (hC : HasStrictFDerivAt C DC (ex (w : E))) (hCinj : Function.Injective DC)
    (hseed : ∀ᶠ v : V in 𝓝 w, ex (v : E) ∈ Q)
    (hCQ : ∀ q ∈ Q, C q ∈ Q)
    (hly : HasStrictFDerivAt ly (ContinuousLinearMap.id ℝ E) (C (ex (w : E))))
    (hly0 : ly (C (ex (w : E))) = 0)
    (hlogQ : ∀ q ∈ Q, ly q ∈ W ∧ ey (ly q) = q)
    (hdim : Module.finrank ℝ W ≤ Module.finrank ℝ V) :
    Module.finrank ℝ V ≤ Module.finrank ℝ W ∧
    ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 (C (ex (w : E))),
      z ∈ Q ↔ ∃ v : W, v ∈ Metric.ball 0 r ∧ ey (v : E) = z := by
  let f : V → E := fun v => C (ex (v : E))
  have he : HasStrictFDerivAt (fun v : V => ex (v : E)) (Dex.comp V.subtypeL) w :=
    hex.comp w V.subtypeL.hasStrictFDerivAt
  have hf : HasStrictFDerivAt f (DC.comp (Dex.comp V.subtypeL)) w :=
    hC.comp w he
  have hfi : Function.Injective (DC.comp (Dex.comp V.subtypeL)) :=
    hCinj.comp (hexinj.comp Subtype.val_injective)
  have hQ : ∀ᶠ v in 𝓝 w, f v ∈ Q :=
    hseed.mono fun v hv => hCQ _ hv
  refine ⟨finrank_le_of_immersed_disk W W.orthogonalProjection
    Submodule.orthogonalProjection_mem_subspace_eq_self
    hf hfi rfl hly hQ (fun q hq => (hlogQ q hq).1), ?_⟩
  exact local_eq_of_immersed_disk W Q ey ly W.orthogonalProjection
    Submodule.orthogonalProjection_mem_subspace_eq_self
    hf hfi rfl hly hly0 hQ hlogQ hdim

end Innami
