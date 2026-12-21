import Mathlib.Topology.PartialHomeomorph

open Filter Set
open scoped Topology

namespace KKM

/-- Realize two inverse germs as a partial homeomorphism with its source and
target inside prescribed neighborhoods, keeping the same underlying maps. -/
theorem exists_partialHomeomorph_of_inverse_germs
    {X : Type*} [TopologicalSpace X] {q ψ : X → X} {x y : X}
    (hq : q x = y) (hψ : ψ y = x)
    (hl : ψ ∘ q =ᶠ[𝓝 x] id) (hr : q ∘ ψ =ᶠ[𝓝 y] id)
    (hcq : ∀ᶠ z in 𝓝 x, ContinuousAt q z)
    (hcψ : ∀ᶠ z in 𝓝 y, ContinuousAt ψ z)
    {S T : Set X} (hS : S ∈ 𝓝 x) (hT : T ∈ 𝓝 y) :
    ∃ Q : PartialHomeomorph X X, (Q : X → X) = q ∧ (Q.symm : X → X) = ψ ∧
      x ∈ Q.source ∧ y ∈ Q.target ∧ Q.source ⊆ S ∧ Q.target ⊆ T := by
  have hS' : ∀ᶠ z in 𝓝 x, z ∈ S := hS
  have hT' : ∀ᶠ z in 𝓝 y, z ∈ T := hT
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp (hS'.and (hl.and hcq))
  obtain ⟨V, hV, hVopen, hyV⟩ := mem_nhds_iff.mp (hT'.and (hr.and hcψ))
  let A := U ∩ q ⁻¹' V
  let B := V ∩ ψ ⁻¹' U
  have hcU : ContinuousOn q U := fun z hz => (hU hz).2.2.continuousWithinAt
  have hcV : ContinuousOn ψ V := fun z hz => (hV hz).2.2.continuousWithinAt
  let Q : PartialHomeomorph X X :=
    { toFun := q
      invFun := ψ
      source := A
      target := B
      map_source' := by
        intro z hz
        have h : ψ (q z) = z := (hU hz.1).2.1
        refine ⟨hz.2, ?_⟩
        rw [mem_preimage, h]
        exact hz.1
      map_target' := by
        intro z hz
        have h : q (ψ z) = z := (hV hz.1).2.1
        refine ⟨hz.2, ?_⟩
        rw [mem_preimage, h]
        exact hz.1
      left_inv' := fun _ hz => (hU hz.1).2.1
      right_inv' := fun _ hz => (hV hz.1).2.1
      open_source := hcU.isOpen_inter_preimage hUopen hVopen
      open_target := hcV.isOpen_inter_preimage hVopen hUopen
      continuousOn_toFun := hcU.mono inter_subset_left
      continuousOn_invFun := hcV.mono inter_subset_left }
  refine ⟨Q,rfl,rfl,⟨hxU,?_⟩,⟨hyV,?_⟩,
    fun _ hz => (hU hz.1).1, fun _ hz => (hV hz.1).1⟩
  · show q x ∈ V
    rwa [hq]
  · show ψ y ∈ U
    rwa [hψ]

end KKM
