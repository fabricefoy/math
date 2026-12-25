import InterpolationPublicationRate

open scoped unitInterval Classical
open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open Excursion.Publication
noncomputable section
namespace OutputAudit

-- An input, a charged join with equal parents, and a free output copy.
def op (t : I) (i : Fin 3) : Option (JoinInstruction (Fin 3)) :=
  if i = 0 then none else if i = 1 then some ⟨0,0,t⟩ else some ⟨1,0,0⟩

theorem ordered (t : I) : acyclic (op t) := by
  have step : ∀ {j i}, parent (op t) j i → j < i := by
    rintro j i ⟨w,h,hp⟩
    fin_cases i <;> simp [op] at h
    all_goals subst w; rcases hp with rfl | rfl <;> dsimp <;> decide
  have lt : ∀ {i j}, Relation.TransGen (parent (op t)) i j → i < j := by
    intro i j h
    induction h with
    | single s => exact step s
    | tail _ s ih => exact lt_trans ih (step s)
  exact fun i h => (lt_irrefl i) (lt h)

variable {M : Type} [MetricSpace M] {S : Set M} {x : M}

def copyProgram (hx : x ∈ S) (t : I) : Program dist S (Fin 3) where
  op := op t
  val := fun _ => x
  out := 2
  dag := ordered t
  inputs := fun _ _ => hx
  run := by intros; simp

theorem copied_output (hx : x ∈ S) (t : I) (ht : t ≠ 0) (ht' : t ≠ 1)
    (g : Interpolation M) (compile : Compiles g S) :
    ∃ L : Finset (Fin (Fintype.card (Fin 3))), ∃ T : Excursion.Witness.Tape _ L,
      ∃ z : Fin (Fintype.card (Fin 3)) → M, ∃ out,
      T.Realizes g z ∧ (∀ i ∉ L, z i ∈ S) ∧ z out = x ∧ L.card = 1 := by
  have cost : (copyProgram hx t).cost = 1 := by
    have hs : Finset.univ.filter (Excursion.Publication.interior (op t)) = ({1} : Finset (Fin 3)) := by
      ext i
      fin_cases i <;> simp [Excursion.Publication.interior,op,ht,ht']
    change (Finset.univ.filter (Excursion.Publication.interior (op t))).card = 1
    rw [hs, Finset.card_singleton]
  obtain ⟨L,T,z,out,r,inputs,value,size⟩ := compile (copyProgram hx t)
  exact ⟨L,T,z,out,r,inputs,value,size.trans cost⟩

#print axioms copied_output
end OutputAudit
