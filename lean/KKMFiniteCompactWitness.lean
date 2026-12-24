import KKMSubhullSimplex
import Mathlib.Topology.ShrinkingLemma

/-! Refine finite KKM witnesses to compact values on the labels used. -/

open Set
namespace KKM.Subhull

noncomputable section

variable {E D : Type*} [TopologicalSpace E] [T2Space E]

private theorem compact_cover_refine (S : Set E) (hS : IsCompact S) {ι : Type*} [Finite ι]
    (G : ι → Set E) (hG : (∀ i, IsOpen (G i)) ∨ (∀ i, IsClosed (G i)))
    (hcover : S ⊆ ⋃ i, G i) :
    ∃ H : ι → Set E, (∀ i, IsCompact (H i) ∧ H i ⊆ G i) ∧ S ⊆ ⋃ i, H i := by
  rcases hG with ho | hc
  · letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let G' (i : ι) : Set S := Subtype.val ⁻¹' G i
    have ho' (i : ι) : IsOpen (G' i) := (ho i).preimage continuous_subtype_val
    have hs : (univ : Set S) ⊆ ⋃ i, G' i := fun x _ => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover x.property)
      exact mem_iUnion.mpr ⟨i,hi⟩
    obtain ⟨H,hH,_,hsub,hcomp⟩ := exists_subset_iUnion_closure_subset_t2space
      (isCompact_univ (X := S)) ho' (fun _ _ => Set.toFinite _) hs
    refine ⟨fun i => Subtype.val '' closure (H i),fun i =>
      ⟨(hcomp i).image continuous_subtype_val,?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact hsub i hy
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hH (mem_univ (⟨x,hx⟩ : S)))
      exact mem_iUnion.mpr ⟨i,⟨⟨x,hx⟩,subset_closure hi,rfl⟩⟩
  · refine ⟨fun i => S ∩ G i, fun i => ⟨hS.inter_right (hc i),inter_subset_right⟩,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Collect the compact refinements for all subfamilies of the tested labels. -/
theorem compact_witness (Γ : Finset D → Set E) (M : Finset D) (G : D → Set E)
    (hΓ : ∀ A, A.Nonempty → IsCompact (Γ A))
    (hG : (∀ i, IsOpen (G i)) ∨ (∀ i, IsClosed (G i))) (hc : Covers Γ G) :
    ∃ C : M → Set E, (∀ i, IsCompact (C i) ∧ C i ⊆ G i.1) ∧
      ∀ A : Finset M, A.Nonempty →
        ∀ ⦃x⦄, x ∈ Γ (A.map ⟨Subtype.val,Subtype.val_injective⟩) → ∃ i ∈ A, x ∈ C i := by
  classical
  let Test := {A : Finset M // A.Nonempty}
  let j : M ↪ D := ⟨Subtype.val,Subtype.val_injective⟩
  have h (A : Test) : ∃ H : A.1 → Set E,
      (∀ i, IsCompact (H i) ∧ H i ⊆ G i.1.1) ∧ Γ (A.1.map j) ⊆ ⋃ i, H i := by
    apply compact_cover_refine _ (hΓ _ A.2.map) _
      (hG.imp (fun ho i => ho i.1.1) (fun hcl i => hcl i.1.1))
    intro x hx
    obtain ⟨d,hd,hgd⟩ := hc (A.1.map j) A.2.map hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hgd⟩
  choose H hH hCover using h
  let C (i : M) : Set E := ⋃ A : Test, ⋃ hi : i ∈ A.1, H A ⟨i,hi⟩
  refine ⟨C,fun i => ⟨isCompact_iUnion (fun A => isCompact_iUnion fun hi => (hH A ⟨i,hi⟩).1),?_⟩,?_⟩
  · intro x hx
    obtain ⟨A,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
    exact (hH A ⟨i,hi⟩).2 hx
  · intro A hA x hx
    let B : Test := ⟨A,hA⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover B hx)
    exact ⟨i.1,i.2,mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨i.2,hi⟩⟩⟩

end
end KKM.Subhull
