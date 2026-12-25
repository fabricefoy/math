import InterpolationPublicationRate
open scoped unitInterval
open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open Excursion.Witness
open Excursion.Publication
open scoped Classical
noncomputable section
def loopOp (_ : Fin 1) : Option (JoinInstruction (Fin 1)) := some ⟨0,0,0⟩

example : ¬ acyclic loopOp := by
  intro H
  exact H 0 (Relation.TransGen.single ⟨⟨0,0,0⟩,rfl,Or.inl rfl⟩)

def pairOp (t : I) (i : Fin 3) : Option (JoinInstruction (Fin 3)) :=
  if i = 0 then none else some ⟨0,0,t⟩

example (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Finset.univ.filter (Excursion.Publication.interior (pairOp t)) = ({1,2} : Finset (Fin 3)) := by
  ext i
  fin_cases i <;> simp [Excursion.Publication.interior,pairOp,h0,h1]

example : Finset.univ.filter (Excursion.Publication.interior (pairOp 0)) = ∅ := by
  ext i
  fin_cases i <;> simp [Excursion.Publication.interior,pairOp]

example : Finset.univ.filter (Excursion.Publication.interior (pairOp 1)) = ∅ := by
  ext i
  fin_cases i <;> simp [Excursion.Publication.interior,pairOp]

#check @Excursion.Publication.programs
#check @Excursion.Publication.attained
#check @Excursion.Publication.reusable_bound
