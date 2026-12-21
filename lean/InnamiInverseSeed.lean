import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The right inverse on a seed and the local inverse theorem give the
    left inverse on that seed. -/
theorem left_inv_near_seed (V : Submodule ℝ E) (w : V) (ex lg : E → E)
    {D : E →L[ℝ] E} (hd : HasStrictFDerivAt ex D (w : E))
    (hi : Function.Injective D) (hc : ContinuousAt lg (ex (w : E)))
    (h0 : lg (ex (w : E)) = (w : E))
    (hr : ∀ᶠ v : V in 𝓝 w, ex (lg (ex (v : E))) = ex (v : E)) :
    ∀ᶠ v : V in 𝓝 w, lg (ex (v : E)) = (v : E) := by
  have hs : Function.Surjective D :=
    LinearMap.surjective_of_injective hi
  let e := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have he : (e : E →L[ℝ] E) = D := rfl
  have hd' : HasStrictFDerivAt ex (e : E →L[ℝ] E) (w : E) := he ▸ hd
  let c := hd'.toPartialHomeomorph ex
  have hw : (w : E) ∈ c.source := hd'.mem_toPartialHomeomorph_source
  have hv : ∀ᶠ v : V in 𝓝 w, (v : E) ∈ c.source :=
    V.subtypeL.continuous.continuousAt (c.open_source.mem_nhds hw)
  have hgv : ∀ᶠ v : V in 𝓝 w, lg (ex (v : E)) ∈ c.source := by
    have ht : ContinuousAt (fun v : V => lg (ex (v : E))) w :=
      hc.comp_of_eq (hd.continuousAt.comp V.subtypeL.continuous.continuousAt) rfl
    have hn : c.source ∈ 𝓝 (lg (ex (w : E))) := by
      rw [h0]
      exact c.open_source.mem_nhds hw
    exact ht hn
  filter_upwards [hv, hgv, hr] with v hv hgv hr
  calc
    lg (ex (v : E)) = c.symm (ex (lg (ex (v : E)))) := (c.left_inv hgv).symm
    _ = c.symm (ex (v : E)) := congrArg c.symm hr
    _ = (v : E) := c.left_inv hv

end Innami
