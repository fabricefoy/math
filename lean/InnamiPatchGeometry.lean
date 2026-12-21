import InnamiPatchAssembly
import InnamiInverseSeed
import InnamiBiLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A coordinate patch center has a local bi-Lipschitz parametrization,
    and the normal radial geodesics in tangent directions stay in Q. -/
theorem patch_center_geometry
    (ex lg : E → E → E) (Q : Set E) (d : ℕ) (y : E)
    (hp : PatchCenter ex lg Q d y)
    (he0 : ex y 0 = y)
    (he : HasStrictFDerivAt (ex y) (ContinuousLinearMap.id ℝ E) 0)
    (hes : ContDiffAt ℝ 1 (ex y) 0) (hls : ContDiffAt ℝ 1 (lg y) y)
    (hl0 : lg y y = 0) (hinv : ∀ q ∈ Q, ex y (lg y q) = q) :
    let W := Submodule.span ℝ (lg y '' Q)
    (∃ s ∈ 𝓝 (0 : W), ∃ K L,
      LipschitzOnWith K (fun v : W => ex y (v : E)) s ∧
      LipschitzOnWith L (fun z => W.orthogonalProjection (lg y z))
        ((fun v : W => ex y (v : E)) '' s) ∧
      ∀ v ∈ s, W.orthogonalProjection (lg y (ex y (v : E))) = v) ∧
    (∀ v : W, ∀ᶠ t : ℝ in 𝓝 0, ex y (t • (v : E)) ∈ Q) := by
  classical
  dsimp only
  let W := Submodule.span ℝ (lg y '' Q)
  obtain ⟨hy, hd, r, hr, heq⟩ := hp
  have hseed : ∀ᶠ v : W in 𝓝 0, ex y (v : E) ∈ Q := by
    have ht : ContinuousAt (fun v : W => ex y (v : E)) 0 := by
      exact he.continuousAt.comp_of_eq W.subtypeL.continuous.continuousAt rfl
    have ht' : ∀ᶠ v : W in 𝓝 0, ex y (v : E) ∈ Q ↔
        ∃ u : W, u ∈ Metric.ball 0 r ∧ ex y (u : E) = ex y (v : E) := by
      have hh : ∀ᶠ z in 𝓝 (ex y ((0 : W) : E)), z ∈ Q ↔
          ∃ u : W, u ∈ Metric.ball 0 r ∧ ex y (u : E) = z := by
        simpa only [Submodule.coe_zero, he0] using heq
      exact ht hh
    filter_upwards [ht', Metric.ball_mem_nhds (0 : W) hr] with v hv hv'
    exact hv.2 ⟨v, hv', rfl⟩
  have hl : ∀ᶠ v : W in 𝓝 0, lg y (ex y (v : E)) = (v : E) :=
    left_inv_near_seed W 0 (ex y) (lg y) he
      Function.injective_id (by simpa [he0] using hls.continuousAt)
      (by simpa [he0] using hl0)
      (hseed.mono fun v hv => hinv _ hv)
  have hf : ContDiffAt ℝ 1 (fun v : W => ex y (v : E)) 0 :=
    hes.comp 0 W.subtypeL.contDiff.contDiffAt
  have hg : ContDiffAt ℝ 1 (fun z => W.orthogonalProjection (lg y z))
      (ex y ((0 : W) : E)) := by
    simpa only [Submodule.coe_zero, he0, Function.comp_def] using
      W.orthogonalProjection.contDiff.contDiffAt.comp y hls
  have hgf : ∀ᶠ v : W in 𝓝 0,
      W.orthogonalProjection (lg y (ex y (v : E))) = v :=
    hl.mono fun v hv => by rw [hv, Submodule.orthogonalProjection_mem_subspace_eq_self]
  refine ⟨local_bilipschitz hf hg hgf, ?_⟩
  exact fun v => radial_mem_of_local_eq W Q (ex y) y he0 he.continuousAt hr heq v

end Innami
