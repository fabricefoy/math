import KKMSubhullSimplex

/-! Counterfamilies supported on finitely many embedded labels. -/

open Set
namespace KKM.Subhull

noncomputable section

variable {E D ι : Type*} [TopologicalSpace E] [Fintype ι]

theorem extend_restricted_witness_exact [Nonempty ι]
    (Γ : Finset D → Set E) (j : ι ↪ D) (admissible : Set E → Prop)
    (hU : admissible univ) (G : ι → Set E) (hG : ∀ i, admissible (G i))
    (hcover : Covers (fun A => Γ (A.map j)) G) :
    ∃ H : D → Set E, (∀ d, admissible (H d)) ∧ Covers Γ H ∧
      (∀ d ∉ Set.range j, H d = univ) ∧ (∀ i, H (j i) = G i) := by
  classical
  let H (d : D) : Set E := if h : ∃ i, j i = d then G (Classical.choose h) else univ
  have hj (i : ι) : H (j i) = G i := by
    have he : ∃ a, j a = j i := ⟨i,rfl⟩
    exact (dif_pos he).trans (congrArg G (j.injective (Classical.choose_spec he)))
  have ha (d : D) : admissible (H d) := by
    by_cases h : ∃ i, j i = d
    · simpa only [H,dif_pos h] using hG (Classical.choose h)
    · simpa only [H,dif_neg h] using hU
  have hc : Covers Γ H := by
    intro A hA x hx
    by_cases ho : ∃ d ∈ A, ¬ ∃ i, j i = d
    · obtain ⟨d,hd,he⟩ := ho
      exact ⟨d,hd,by simp [H,he]⟩
    · push_neg at ho
      let B := Finset.univ.filter fun i => j i ∈ A
      have he : B.map j = A := by
        ext d
        constructor
        · intro hd
          obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
          exact (Finset.mem_filter.mp hi).2
        · intro hd
          obtain ⟨i,rfl⟩ := ho d hd
          exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩
      have hB : B.Nonempty := Finset.map_nonempty.mp (he.symm ▸ hA)
      obtain ⟨i,hi,hxG⟩ := hcover B hB (he.symm ▸ hx)
      exact ⟨j i,(Finset.mem_filter.mp hi).2,(hj i).symm ▸ hxG⟩
  refine ⟨H,ha,hc,?_,?_⟩
  · intro d hd
    exact dif_neg hd
  · exact hj

theorem extend_restricted_witness [Nonempty ι]
    (Γ : Finset D → Set E) (j : ι ↪ D) (admissible : Set E → Prop)
    (hU : admissible univ) (G : ι → Set E) (hG : ∀ i, admissible (G i))
    (hcover : Covers (fun A => Γ (A.map j)) G) (hempty : (⋂ i, G i) = ∅) :
    ∃ H : D → Set E, (∀ d, admissible (H d)) ∧ Covers Γ H ∧
      (∀ d ∉ Set.range j, H d = univ) ∧ (⋂ i, H (j i)) = ∅ := by
  obtain ⟨H,ha,hc,hout,hmatch⟩ := extend_restricted_witness_exact Γ j admissible hU G hG hcover
  exact ⟨H,ha,hc,hout,by simp only [hmatch,hempty]⟩

theorem not_principle_of_restricted_witness [Nonempty ι]
    (Γ : Finset D → Set E) (j : ι ↪ D) (admissible : Set E → Prop)
    (hU : admissible univ) (G : ι → Set E) (hG : ∀ i, admissible (G i))
    (hcover : Covers (fun A => Γ (A.map j)) G) (hempty : (⋂ i, G i) = ∅) :
    ¬ Principle Γ admissible := by
  classical
  obtain ⟨H,ha,hc,_,hEmpty⟩ := extend_restricted_witness Γ j admissible hU G hG hcover hempty
  intro h
  obtain ⟨x,hx⟩ := h H ha hc (Finset.univ.map j) Finset.univ_nonempty.map
  have hmem : x ∈ ⋂ i, H (j i) :=
    mem_iInter.mpr fun i => hx (j i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rwa [hEmpty] at hmem

end

end KKM.Subhull
