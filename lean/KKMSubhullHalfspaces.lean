import KKMSubhullAffineCoordinates
import KKMSubhullConvex

/-! Affine halfspaces as actual witnesses on the ambient subset. -/

open Set
open scoped BigOperators

namespace KKM.Subhull

noncomputable section

variable {V D ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [Nonempty ι]

private def restrictedCoordinates (U : Set V) (L : ι → V →L[ℝ] ℝ) (c : ι → ℝ) :
    ι → C(U,ℝ) :=
  fun i => ⟨fun x => L i x.1 + c i,
    ((L i).continuous.comp continuous_subtype_val).add continuous_const⟩

/-- An open counterfamily with the prescribed strict affine thresholds. -/
theorem open_affine_halfspace_witness (U : Set V) (Γ : Finset D → Set U)
    (j : ι ↪ D) (v : ι → V) (hv : AffineIndependent ℝ v)
    (e : stdSimplex ℝ ι → U) (he : ∀ p, (e p).1 = barycentric v p)
    (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hΓ : ∀ A : Finset ι, A.Nonempty → Γ (A.map j) ⊆ e '' Face A)
    (hmiss : e p ∉ Γ (Finset.univ.map j)) :
    ∃ (L : ι → V →L[ℝ] ℝ) (c : ι → ℝ) (G : D → Set U),
      (∀ d, IsOpen (G d)) ∧ Covers Γ G ∧ (∀ d ∉ range j, G d = univ) ∧
      (∀ i, G (j i) = {x | p.1 i < L i x.1 + c i}) ∧ (⋂ i, G (j i)) = ∅ := by
  obtain ⟨L,c,hs,hv⟩ := exists_affine_coordinate_extension v hv
  let coord := restrictedCoordinates U L c
  have hc (q : stdSimplex ℝ ι) (i : ι) : coord i (e q) = q.1 i := by
    change L i (e q).1 + c i = q.1 i
    rw [he,hv]
  obtain ⟨ho,hcover,hEmpty⟩ :=
    open_missing_point_with_coordinates e coord (fun x => hs x.1) hc _ p hp hΓ hmiss
  obtain ⟨G,hG,hcov,hout,hmatch⟩ :=
    extend_restricted_witness_exact Γ j IsOpen isOpen_univ _ ho hcover
  exact ⟨L,c,G,hG,hcov,hout,hmatch,by simpa only [hmatch] using hEmpty⟩

/-- A closed counterfamily with a single positive shift for all its affine thresholds. -/
theorem closed_affine_halfspace_witness (U : Set V) (Γ : Finset D → Set U)
    (j : ι ↪ D) (v : ι → V) (hv : AffineIndependent ℝ v)
    (e : stdSimplex ℝ ι → U) (he : ∀ p, (e p).1 = barycentric v p)
    (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hΓ : ∀ A : Finset ι, A.Nonempty → Γ (A.map j) ⊆ e '' Face A)
    (hne : ∀ A : Finset ι, A.Nonempty → (Γ (A.map j)).Nonempty)
    (hmiss : e p ∉ closure (Γ (Finset.univ.map j))) :
    ∃ (L : ι → V →L[ℝ] ℝ) (c : ι → ℝ) (δ : ℝ) (G : D → Set U),
      0 < δ ∧ (∀ d, IsClosed (G d)) ∧ Covers Γ G ∧ (∀ d ∉ range j, G d = univ) ∧
      (∀ i, G (j i) = {x | p.1 i + δ ≤ L i x.1 + c i}) ∧ (⋂ i, G (j i)) = ∅ := by
  obtain ⟨L,c,hs,hv⟩ := exists_affine_coordinate_extension v hv
  let coord := restrictedCoordinates U L c
  have hce : Continuous e := continuous_induced_rng.mpr (by
    convert continuous_barycentric v using 1
    exact funext he)
  have hc (q : stdSimplex ℝ ι) (i : ι) : coord i (e q) = q.1 i := by
    change L i (e q).1 + c i = q.1 i
    rw [he,hv]
  obtain ⟨δ,hδ,hclosed,hcover,hEmpty⟩ :=
    closed_missing_point_with_coordinates e hce coord (fun x => hs x.1) hc _ p hp hΓ hne hmiss
  obtain ⟨G,hG,hcov,hout,hmatch⟩ :=
    extend_restricted_witness_exact Γ j IsClosed isClosed_univ _ hclosed hcover
  exact ⟨L,c,δ,G,hδ,hG,hcov,hout,hmatch,by simpa only [hmatch] using hEmpty⟩

end

end KKM.Subhull
