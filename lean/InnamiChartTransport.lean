import InnamiCoordinateTheorem
import InnamiPatchPropagation
import InnamiDimensionTransport

open Set Filter
open scoped Topology ENNReal

namespace Innami

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- Density of patch centers pulls back through a common atlas chart. -/
theorem chart_dense {Q : Set M} (e : PartialHomeomorph M E)
    (hQ : Q ⊆ e.source) (P : E → Prop)
    (hP : ∀ z, P z → z ∈ e '' Q)
    (hd : ∀ x ∈ e '' Q, x ∈ closure {z | P z}) :
    ∀ x ∈ Q, x ∈ closure {y | y ∈ Q ∧ P (e y)} := by
  intro x hx
  rw [mem_closure_iff_nhds]
  intro U hU
  have hx' : x ∈ e.source := hQ hx
  have he' : e x ∈ e.target := e.map_source hx'
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    have hc := (e.continuousOn_symm _ he').continuousAt
      (e.open_target.mem_nhds he')
    exact hc (by rw [e.left_inv hx']; exact hU)
  obtain ⟨z, hzU, hzP⟩ := mem_closure_iff_nhds.mp (hd _ ⟨x, hx, rfl⟩)
    _ hpre
  obtain ⟨y, hy, hyz⟩ := hP z hzP
  refine ⟨y, ?_, hy, ?_⟩
  · change e.symm z ∈ U at hzU
    rw [← hyz, e.left_inv (hQ hy)] at hzU
    exact hzU
  · rwa [hyz]

/-- The chart patch equation is a neighborhood equation on the
    original manifold. -/
theorem chart_patch_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Q : Set M} (e : PartialHomeomorph M F)
    (hQ : Q ⊆ e.source) (y : M) (hy : y ∈ Q)
    (ex lg : F → F → F) (d : ℕ)
    (hp : PatchCenter ex lg (e '' Q) d (e y)) :
    ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 y, z ∈ Q ↔
      ∃ v : Submodule.span ℝ (lg (e y) '' (e '' Q)),
        v ∈ Metric.ball 0 r ∧ ex (e y) (v : F) = e z := by
  obtain ⟨_, _, r, hr, he⟩ := hp
  refine ⟨r, hr, ?_⟩
  have hy' := hQ hy
  have hc := (e.continuousOn _ hy').continuousAt (e.open_source.mem_nhds hy')
  filter_upwards [hc.tendsto.eventually he, e.open_source.mem_nhds hy'] with z hz hzs
  constructor
  · intro hzQ
    exact hz.1 ⟨z, hzQ, rfl⟩
  · intro hv
    obtain ⟨w, hw, hwz⟩ := hz.2 hv
    have hwz' : w = z := e.injOn (hQ hw) hzs hwz
    exact hwz' ▸ hw

end Innami
