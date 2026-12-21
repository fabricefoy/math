import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set

namespace Innami

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Extract a finite independent family from the original spanning set. -/
theorem exists_span_basis (s : Set E) :
    ∃ v : Fin (Module.finrank ℝ (Submodule.span ℝ s)) → Submodule.span ℝ s,
      LinearIndependent ℝ v ∧ ∀ i, (v i : E) ∈ s := by
  classical
  let V := Submodule.span ℝ s
  let t : Set V := Subtype.val ⁻¹' s
  have ht : Submodule.span ℝ t = ⊤ := Submodule.span_span_coe_preimage
  let b := Basis.ofSpan (le_of_eq ht.symm)
  letI := FiniteDimensional.fintypeBasisIndex b
  let e := (Fintype.equivFin _).trans
    (finCongr (Module.finrank_eq_card_basis b).symm)
  let c := b.reindex e
  refine ⟨c, c.linearIndependent, ?_⟩
  intro i
  have hi : c i ∈ range b := ⟨e.symm i, by simp [c]⟩
  exact (Basis.ofSpan_subset (le_of_eq ht.symm) hi : c i ∈ t)

end Innami
