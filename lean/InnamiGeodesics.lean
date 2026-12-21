import InnamiRegular

open Set Filter
open scoped Topology
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The local patch contains the short radial geodesics tangent to it.
    This is the normal-coordinate form of the totally geodesic condition. -/
theorem regular_patch_short_geodesics {A : E × E → E} {p : E}
    {U Q : Set E} (g : ShortExponential A p) (h : RegularNormal g U)
    (hQ : Q ⊆ U) (d : ℕ) (y : E)
    (hp : PatchCenter (fun z v => g.endpoint (z, v)) (pairLog g) Q d y)
    (hm : ∀ z ∈ Q, Module.finrank ℝ (Submodule.span ℝ (pairLog g z '' Q)) ≤ d)
    {V : Set E} (hV : V ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y, z ∈ Q → ∀ v : Submodule.span ℝ (pairLog g z '' Q),
      ∀ᶠ t : ℝ in 𝓝 0, g.endpoint (z, t • (v : E)) ∈ Q ∩ V := by
  have hy : y ∈ U := hQ hp.1
  have he : ContDiffAt ℝ 1 (fun v => g.endpoint (y, v)) 0 := by
    simpa only [h.zero y hy] using h.smoothExp y hy y hy
  exact patch_short_geodesics _ _ Q d y hp
    (fun z hz => (h.atRest z (hQ hz)).2)
    (fun z hz => (h.atRest z (hQ hz)).1)
    (h.expRest y hy) he
    (fun z hz => h.zero z (hQ hz))
    (fun z hz q hq => h.inv z (hQ hz) q (hQ hq))
    (fun z hz => h.logRest z (hQ hz)) hm hV

end Innami
