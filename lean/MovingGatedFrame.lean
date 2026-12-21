import MovingActualFrameContact

open Set Filter
open scoped Topology
namespace MovingGatedFrame

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] [Zero E]

/-- Extend the affine chart outside the coordinate target by a point
    outside the compact set. This keeps its full preimage exact. -/
noncomputable def chart (e : PartialHomeomorph M E) (f : E ≃ₜ E) (o : M) (v : E) : M := by
  classical
  exact if f v ∈ e.target then e.symm (f v) else o

theorem preimage_eq (e : PartialHomeomorph M E) (f : E ≃ₜ E) (o : M)
    {K : Set E} (hK : K ⊆ e.target) (ho : o ∉ e.symm '' K) :
    chart e f o ⁻¹' (e.symm '' K) = f ⁻¹' K := by
  classical
  ext v
  change (if f v ∈ e.target then e.symm (f v) else o) ∈ e.symm '' K ↔ f v ∈ K
  by_cases hv : f v ∈ e.target
  · rw [if_pos hv]
    constructor
    · rintro ⟨w, hw, he⟩
      have hh := congrArg e he
      rw [e.right_inv (hK hw), e.right_inv hv] at hh
      exact hh ▸ hw
    · intro hw
      exact ⟨f v, hw, rfl⟩
  · rw [if_neg hv]
    exact iff_of_false ho (fun h => hv (hK h))

theorem compact_preimage (e : PartialHomeomorph M E) (f : E ≃ₜ E) (o : M)
    {K : Set E} (hK : K ⊆ e.target) (hc : IsCompact K) (ho : o ∉ e.symm '' K) :
    IsCompact (chart e f o ⁻¹' (e.symm '' K)) := by
  rw [preimage_eq e f o hK ho]
  exact f.isCompact_preimage.mpr hc

theorem frontier_origin (e : PartialHomeomorph M E) (f : E ≃ₜ E) (o : M)
    {K : Set E} (hK : K ⊆ e.target) (ho : o ∉ e.symm '' K)
    (h0 : f 0 ∈ frontier K) :
    (0 : E) ∈ frontier (chart e f o ⁻¹' (e.symm '' K)) := by
  rw [preimage_eq e f o hK ho, ← f.preimage_frontier]
  exact h0

theorem eventually_eq (e : PartialHomeomorph M E) (f : E ≃ₜ E) (o : M)
    (h0 : f 0 ∈ e.target) :
    chart e f o =ᶠ[𝓝 (0 : E)] fun v => e.symm (f v) := by
  classical
  filter_upwards [f.continuous.continuousAt.tendsto.eventually
    (e.open_target.mem_nhds h0)] with v hv
  exact if_pos hv

end MovingGatedFrame

#print axioms MovingGatedFrame.preimage_eq
#print axioms MovingGatedFrame.compact_preimage
#print axioms MovingGatedFrame.frontier_origin
#print axioms MovingGatedFrame.eventually_eq
