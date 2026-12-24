import KKMFiniteCompactWitness
import KKMSubhullRestriction

/-! Compact finite detection for rectangular KKM products. -/

open Set

namespace KKM.Subhull

noncomputable section

variable {ι : Type*} {X L : ι → Type*}

def rectangular (Γ : (i : ι) → Finset (L i) → Set (X i))
    (A : Finset (∀ i, L i)) : Set (∀ i, X i) := by
  classical
  exact {x | ∀ i, x i ∈ Γ i (A.image (fun d => d i))}

def restrictCoordinates {Y : ι → Type*} (J : Finset ι) (x : ∀ i, Y i) (i : J) : Y i.1 :=
  x i.1

private theorem continuous_restrict [∀ i, TopologicalSpace (X i)] (J : Finset ι) :
    Continuous (restrictCoordinates (Y := X) J) :=
  continuous_pi fun i => continuous_apply i.1

private theorem rectangular_project (Γ : (i : ι) → Finset (L i) → Set (X i))
    (hn : ∀ i A, A.Nonempty → (Γ i A).Nonempty) (J : Finset ι)
    (A : Finset (∀ i, L i)) (hA : A.Nonempty) :
    (restrictCoordinates (Y := X) J) '' rectangular Γ A =
      rectangular (fun i : J => Γ i.1) (by classical exact A.image (restrictCoordinates J)) := by
  classical
  have hlabel (i : J) : (A.image (restrictCoordinates J)).image (fun d => d i) =
      A.image (fun d => d i.1) := by rw [Finset.image_image]; rfl
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    rw [hlabel]
    exact hx i.1
  · intro hy
    choose z hz using fun i => hn i (A.image fun d => d i) (hA.image _)
    let x (i : ι) : X i := if hi : i ∈ J then y ⟨i,hi⟩ else z i
    refine ⟨x,fun i => ?_,?_⟩
    · by_cases hi : i ∈ J
      · simpa only [x,dif_pos hi] using (hlabel ⟨i,hi⟩ ▸ hy ⟨i,hi⟩)
      · simpa only [x,dif_neg hi] using hz i
    · exact funext fun i => dif_pos i.2

private theorem compact_rectangular [∀ i, TopologicalSpace (X i)]
    (Γ : (i : ι) → Finset (L i) → Set (X i))
    (hΓ : ∀ i A, A.Nonempty → IsCompact (Γ i A))
    (A : Finset (∀ i, L i)) (hA : A.Nonempty) : IsCompact (rectangular Γ A) := by
  classical
  exact isCompact_pi_infinite fun i => hΓ i _ (hA.image _)

private theorem compact_projection_separates [Nonempty ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] {D : Type*} [Nonempty D] (C : D → Set (∀ i, X i))
    (hC : ∀ d, IsCompact (C d)) (he : (⋂ d, C d) = ∅) :
    ∃ J : Finset ι, J.Nonempty ∧ (⋂ d, restrictCoordinates (Y := X) J '' C d) = ∅ := by
  classical
  let S : Set (D → ∀ i, X i) := {x | ∀ d, x d ∈ C d}
  let A (i : ι) : Set (D → ∀ i, X i) := {z | ∀ d e, z d i = z e i}
  have hc : IsCompact S := isCompact_pi_infinite hC
  have hcl (i : ι) : IsClosed (A i) := by
    have ha : A i = ⋂ d, ⋂ e, {z | z d i = z e i} := by ext z; simp [A]
    rw [ha]
    exact isClosed_iInter fun d => isClosed_iInter fun e =>
      isClosed_eq ((continuous_apply i).comp (continuous_apply d))
        ((continuous_apply i).comp (continuous_apply e))
  let d₀ : D := Classical.choice inferInstance
  have hn : S ∩ ⋂ i, A i = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    have hx : z d₀ ∈ ⋂ d, C d := by
      apply mem_iInter.mpr
      intro d
      have hh : z d₀ = z d := funext fun i => mem_iInter.mp hz.2 i d₀ d
      rw [hh]
      exact hz.1 d
    rwa [he] at hx
  obtain ⟨J,hJ⟩ := hc.elim_finite_subfamily_closed A hcl hn
  let J' := insert (Classical.choice (inferInstance : Nonempty ι)) J
  refine ⟨J',Finset.insert_nonempty _ _,Set.eq_empty_iff_forall_not_mem.mpr ?_⟩
  intro y hy
  have hpre (d : D) : ∃ z ∈ C d, restrictCoordinates (Y := X) J' z = y := mem_iInter.mp hy d
  choose z hz hzy using hpre
  have hmem : z ∈ S ∩ ⋂ i ∈ J, A i := by
    refine ⟨hz, mem_iInter.mpr fun i => mem_iInter.mpr fun hi d e => ?_⟩
    let j : J' := ⟨i,Finset.mem_insert_of_mem hi⟩
    exact (congrFun (hzy d) j).trans (congrFun (hzy e) j).symm
  rwa [hJ] at hmem

private theorem projection_failure [Nonempty ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)]
    (Γ : (i : ι) → Finset (L i) → Set (X i))
    (hn : ∀ i A, A.Nonempty → (Γ i A).Nonempty)
    (hΓ : ∀ i A, A.Nonempty → IsCompact (Γ i A))
    (G : (∀ i, L i) → Set (∀ i, X i))
    (hG : (∀ d, IsOpen (G d)) ∨ (∀ d, IsClosed (G d)))
    (hc : Covers (rectangular Γ) G)
    (M : Finset (∀ i, L i)) (hM : M.Nonempty) (he : ¬ ∃ x, ∀ d ∈ M, x ∈ G d) :
    ∃ J : Finset ι, J.Nonempty ∧
      ¬ Principle (rectangular (fun i : J => Γ i.1)) IsClosed := by
  classical
  letI : Nonempty (↑M : Type _) := hM.to_subtype
  obtain ⟨C,hC,hcover⟩ := compact_witness (rectangular Γ) M G
    (compact_rectangular Γ hΓ) hG hc
  have hempty : (⋂ d, C d) = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun x hx =>
    he ⟨x,fun d hd => (hC ⟨d,hd⟩).2 (mem_iInter.mp hx ⟨d,hd⟩)⟩
  obtain ⟨J,hJ,hsep⟩ := compact_projection_separates C (fun d => (hC d).1) hempty
  let sep (d e : M) : ι :=
    if h : ∃ i, d.1 i ≠ e.1 i then Classical.choose h else Classical.choice inferInstance
  let K := J ∪ Finset.univ.image (fun p : M × M => sep p.1 p.2)
  let j : M ↪ (∀ i : K, L i.1) := ⟨fun d => restrictCoordinates K d.1,by
    intro d e heq
    by_contra h
    have hex : ∃ i, d.1 i ≠ e.1 i := by
      by_contra! hh
      exact h (Subtype.ext (funext hh))
    have hi : sep d e ∈ K := Finset.mem_union_right J
      (Finset.mem_image.mpr ⟨(d,e),Finset.mem_univ _,rfl⟩)
    have hh := congrFun heq (⟨sep d e,hi⟩ : K)
    change d.1 (sep d e) = e.1 (sep d e) at hh
    rw [show sep d e = Classical.choose hex from dif_pos hex] at hh
    exact Classical.choose_spec hex hh⟩
  let H (d : M) := restrictCoordinates (Y := X) K '' C d
  have hH (d : M) : IsClosed (H d) := ((hC d).1.image (continuous_restrict K)).isClosed
  have hEmpty : (⋂ d, H d) = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun y hy => by
    have hm : (fun i : J => y ⟨i.1,Finset.mem_union_left _ i.2⟩) ∈
        ⋂ d, restrictCoordinates (Y := X) J '' C d := by
      apply mem_iInter.mpr
      intro d
      obtain ⟨x,hx,heq⟩ := mem_iInter.mp hy d
      exact ⟨x,hx,funext fun i => congrFun heq ⟨i.1,Finset.mem_union_left _ i.2⟩⟩
    rwa [hsep] at hm
  have hcov : Covers (fun A => rectangular (fun i : K => Γ i.1) (A.map j)) H := by
    intro A hA x hx
    let B := A.map (⟨Subtype.val,Subtype.val_injective⟩ : M ↪ (∀ i, L i))
    have hB : B.image (restrictCoordinates K) = A.map j := by
      dsimp only [B]
      rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
      rfl
    change x ∈ rectangular (fun i : K => Γ i.1) (A.map j) at hx
    rw [← hB, ← rectangular_project Γ hn K B hA.map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨i,hi,hyi⟩ := hcover A hA hy
    exact ⟨i,hi,mem_image_of_mem _ hyi⟩
  exact ⟨K,hJ.mono Finset.subset_union_left,
    not_principle_of_restricted_witness (rectangular (fun i : K => Γ i.1)) j IsClosed
      isClosed_univ H hH hcov hEmpty⟩

private theorem closed_principle_restrict [∀ i, Nonempty (L i)] [∀ i, TopologicalSpace (X i)]
    (Γ : (i : ι) → Finset (L i) → Set (X i))
    (hn : ∀ i A, A.Nonempty → (Γ i A).Nonempty)
    (h : Principle (rectangular Γ) IsClosed) (J : Finset ι) :
    Principle (rectangular (fun i : J => Γ i.1)) IsClosed := by
  classical
  intro G hG hc A hA
  let proj := restrictCoordinates (Y := L) J
  let lift (d : ∀ i : J, L i.1) (i : ι) : L i :=
    if hi : i ∈ J then d ⟨i,hi⟩ else Classical.choice inferInstance
  have hproj (d : ∀ i : J, L i.1) : proj (lift d) = d := funext fun i => dif_pos i.2
  let j : (∀ i : J, L i.1) ↪ (∀ i, L i) :=
    ⟨lift,fun a b he => by rw [← hproj a,he,hproj b]⟩
  let H (d : ∀ i, L i) := (restrictCoordinates (Y := X) J) ⁻¹' G (proj d)
  have hH : Covers (rectangular Γ) H := by
    intro B hB x hx
    have hx' : restrictCoordinates (Y := X) J x ∈ rectangular (fun i : J => Γ i.1) (B.image proj) := by
      rw [← rectangular_project Γ hn J B hB]
      exact mem_image_of_mem _ hx
    obtain ⟨d,hd,hgd⟩ := hc (B.image proj) (hB.image _) hx'
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨l,hl,hgd⟩
  obtain ⟨x,hx⟩ := h H (fun d => (hG _).preimage (continuous_restrict J)) hH (A.map j) hA.map
  refine ⟨restrictCoordinates J x,fun d hd => ?_⟩
  have hh := hx (j d) (Finset.mem_map.mpr ⟨d,hd,rfl⟩)
  change restrictCoordinates J x ∈ G (proj (lift d)) at hh
  simpa only [hproj] using hh

/-- An arbitrary Hausdorff product with nonempty compact finite factor
hulls satisfies both KKM principles exactly when each nonempty finite
subproduct satisfies the closed-valued principle. -/
theorem rectangular_principles_iff_finite_closed [Nonempty ι]
    [∀ i, Nonempty (L i)] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    (Γ : (i : ι) → Finset (L i) → Set (X i))
    (hn : ∀ i A, A.Nonempty → (Γ i A).Nonempty)
    (hΓ : ∀ i A, A.Nonempty → IsCompact (Γ i A)) :
    (Principle (rectangular Γ) IsClosed ∧ Principle (rectangular Γ) IsOpen) ↔
      ∀ J : Finset ι, J.Nonempty → Principle (rectangular (fun i : J => Γ i.1)) IsClosed := by
  constructor
  · exact fun h J _ => closed_principle_restrict Γ hn h.1 J
  · intro h
    constructor
    · intro G hG hc A hA
      by_contra he
      obtain ⟨J,hJ,hfail⟩ := projection_failure Γ hn hΓ G (Or.inr hG) hc A hA he
      exact hfail (h J hJ)
    · intro G hG hc A hA
      by_contra he
      obtain ⟨J,hJ,hfail⟩ := projection_failure Γ hn hΓ G (Or.inl hG) hc A hA he
      exact hfail (h J hJ)

end

end KKM.Subhull
