import InnamiPatchGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter Metric
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Regularity of the exponential at zero gives regularity throughout
    a smaller normal-coordinate neighborhood. -/
theorem eventually_strict_injective_of_contDiff {f : E → E}
    (hf : ContDiffAt ℝ 1 f 0)
    (hd : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∀ᶠ v : E in 𝓝 0, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt f D v ∧ Function.Injective D := by
  have hc : ContinuousAt (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hunit : IsUnit (fderiv ℝ f 0) := by
    rw [hd.hasFDerivAt.fderiv]
    exact isUnit_one
  have hu : ∀ᶠ v in 𝓝 (0 : E), IsUnit (fderiv ℝ f v) :=
    hc (Units.isOpen.mem_nhds hunit)
  filter_upwards [hf.eventually (by norm_num), hu] with v hv hv'
  exact ⟨fderiv ℝ f v, hv.hasStrictFDerivAt le_rfl,
    (ContinuousLinearMap.isUnit_iff_bijective.mp hv').1⟩

/-- A patch center has an open neighborhood of patch centers when the
    normal charts are regular and the log spans have the same upper bound.
    This permits the short radial invariance theorem to be applied at every
    point of the local disk. -/
theorem patch_center_eventually
    (ex lg : E → E → E) (Q : Set E) (d : ℕ) (y : E)
    (hp : PatchCenter ex lg Q d y)
    (he0 : ex y 0 = y)
    (he : HasStrictFDerivAt (ex y) (ContinuousLinearMap.id ℝ E) 0)
    (hzero : ∀ z ∈ Q, lg z z = 0)
    (hinv : ∀ z ∈ Q, ∀ q ∈ Q, ex z (lg z q) = q)
    (hlog : ∀ z ∈ Q, HasStrictFDerivAt (lg z) (ContinuousLinearMap.id ℝ E) z)
    (hmax : ∀ z ∈ Q, Module.finrank ℝ (Submodule.span ℝ (lg z '' Q)) ≤ d)
    (hes : ContDiffAt ℝ 1 (ex y) 0) :
    ∀ᶠ z in 𝓝 y, z ∈ Q → PatchCenter ex lg Q d z := by
  classical
  let W := Submodule.span ℝ (lg y '' Q)
  have hder : ∀ᶠ v : W in 𝓝 0,
      ∃ D : E →L[ℝ] E, HasStrictFDerivAt (ex y) D (v : E) ∧ Function.Injective D :=
    (W.subtypeL.continuous.continuousAt (x := (0 : W))).tendsto.eventually
      (eventually_strict_injective_of_contDiff hes he)
  obtain ⟨hy, hdim, r, hr, heq⟩ := hp
  have hseed : ∀ᶠ v : W in 𝓝 0, ex y (v : E) ∈ Q := by
    have ht : ContinuousAt (fun v : W => ex y (v : E)) 0 :=
      he.continuousAt.comp_of_eq W.subtypeL.continuous.continuousAt rfl
    have hh : ∀ᶠ z in 𝓝 (ex y ((0 : W) : E)), z ∈ Q ↔
        ∃ v : W, v ∈ ball 0 r ∧ ex y (v : E) = z := by
      simpa only [Submodule.coe_zero, he0] using heq
    filter_upwards [ht hh, ball_mem_nhds (0 : W) hr] with v hv hv'
    exact hv.2 ⟨v, hv', rfl⟩
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hseed.and hder)
  have hsmall : ∀ᶠ z in 𝓝 y, lg y z ∈ ball (0 : E) s := by
    have hb : ball (0 : E) s ∈ 𝓝 (lg y y) := by
      rw [hzero y hy]
      exact ball_mem_nhds _ hs
    exact (hlog y hy).continuousAt hb
  filter_upwards [hsmall] with z hz
  intro hzQ
  let v : W := ⟨lg y z, Submodule.subset_span ⟨z, hzQ, rfl⟩⟩
  have hv : v ∈ ball (0 : W) s := by
    simpa only [mem_ball, dist_zero_right, Submodule.coe_norm, v] using hz
  have hv0 : ex y (v : E) = z := hinv y hy z hzQ
  obtain ⟨D, hD, hi⟩ := (hsub hv).2
  have hf : HasStrictFDerivAt (fun v : W => ex y (v : E)) (D.comp W.subtypeL) v :=
    hD.comp v W.subtypeL.hasStrictFDerivAt
  have hfi : Function.Injective (D.comp W.subtypeL) := hi.comp Subtype.val_injective
  have hQ : ∀ᶠ u : W in 𝓝 v, ex y (u : E) ∈ Q := by
    filter_upwards [(isOpen_ball.mem_nhds hv)] with u hu
    exact (hsub hu).1
  let W' := Submodule.span ℝ (lg z '' Q)
  have hW' : ∀ q ∈ Q, lg z q ∈ W' :=
    fun q hq => Submodule.subset_span ⟨q, hq, rfl⟩
  have hle : Module.finrank ℝ W' ≤ Module.finrank ℝ W := by
    simpa only [W', W, hdim] using hmax z hzQ
  have hlow := finrank_le_of_immersed_disk W' W'.orthogonalProjection
    Submodule.orthogonalProjection_mem_subspace_eq_self
    hf hfi hv0 (hlog z hzQ) hQ hW'
  have heq' : Module.finrank ℝ W' = d := by
    exact (le_antisymm hle hlow).trans hdim
  have hpatch := local_eq_of_immersed_disk W' Q (ex z) (lg z)
    W'.orthogonalProjection Submodule.orthogonalProjection_mem_subspace_eq_self
    hf hfi hv0 (hlog z hzQ) (hzero z hzQ) hQ
    (fun q hq => ⟨hW' q hq, hinv z hzQ q hq⟩) hle
  exact ⟨hzQ, heq', hpatch⟩

/-- In the local patch, short normal geodesics tangent at any nearby
    point remain in the patch. The supplied normal curves must be the
    actual geodesics in the geometric application. -/
theorem patch_short_geodesics
    (ex lg : E → E → E) (Q : Set E) (d : ℕ) (y : E)
    (hp : PatchCenter ex lg Q d y)
    (he0 : ∀ z ∈ Q, ex z 0 = z)
    (hec : ∀ z ∈ Q, ContinuousAt (ex z) 0)
    (he : HasStrictFDerivAt (ex y) (ContinuousLinearMap.id ℝ E) 0)
    (hes : ContDiffAt ℝ 1 (ex y) 0)
    (hzero : ∀ z ∈ Q, lg z z = 0)
    (hinv : ∀ z ∈ Q, ∀ q ∈ Q, ex z (lg z q) = q)
    (hlog : ∀ z ∈ Q, HasStrictFDerivAt (lg z) (ContinuousLinearMap.id ℝ E) z)
    (hmax : ∀ z ∈ Q, Module.finrank ℝ (Submodule.span ℝ (lg z '' Q)) ≤ d)
    {U : Set E} (hU : U ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y, z ∈ Q → ∀ v : Submodule.span ℝ (lg z '' Q),
      ∀ᶠ t : ℝ in 𝓝 0, ex z (t • (v : E)) ∈ Q ∩ U := by
  have hy := hp.1
  have hpc := patch_center_eventually ex lg Q d y hp (he0 y hy) he
    hzero hinv hlog hmax hes
  have hUi : ∀ᶠ z in 𝓝 y, z ∈ interior U :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  filter_upwards [hpc, hUi] with z hz hzU
  intro hzQ v
  obtain ⟨_, _, r, hr, heq⟩ := hz hzQ
  have hq := radial_mem_of_local_eq _ Q (ex z) z (he0 z hzQ) (hec z hzQ) hr heq v
  have ht : ContinuousAt (fun t : ℝ => t • (v : E)) 0 :=
    continuousAt_id.smul continuousAt_const
  have ht0 : Tendsto (fun t : ℝ => t • (v : E)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ht.tendsto
  have htu : ∀ᶠ t : ℝ in 𝓝 0, ex z (t • (v : E)) ∈ U := by
    have hu : U ∈ 𝓝 (ex z 0) := by
      rw [he0 z hzQ]
      exact mem_interior_iff_mem_nhds.mp hzU
    exact ((hec z hzQ).tendsto.comp ht0).eventually hu
  exact hq.and htu

end Innami
