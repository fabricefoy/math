namespace KKM

universe u v

def Covers {Label : Type u} {Point : Type v}
    (hull : List Label → Point → Prop) (value : Label → Point → Prop) : Prop :=
  ∀ labels, labels ≠ [] → ∀ point, hull labels point →
    ∃ label, label ∈ labels ∧ value label point

/-- Lists represent finite label sets when the hull depends only on membership. -/
def envelope {Label : Type u} {Point : Type v}
    (hull : List Label → Point → Prop) (labels : List Label) (point : Point) : Prop :=
  ∃ sublabels : List Label, sublabels ≠ [] ∧
    (∀ label ∈ sublabels, label ∈ labels) ∧ hull sublabels point

theorem covers_envelope_iff {Label : Type u} {Point : Type v}
    (hull : List Label → Point → Prop) (value : Label → Point → Prop) :
    Covers (envelope hull) value ↔ Covers hull value := by
  constructor
  · intro covers labels nonempty point inside
    exact covers labels nonempty point
      ⟨labels, nonempty, fun _ member => member, inside⟩
  · intro covers labels _ point inside
    obtain ⟨sublabels, nonempty, subset, inHull⟩ := inside
    obtain ⟨label, member, inValue⟩ := covers sublabels nonempty point inHull
    exact ⟨label, subset label member, inValue⟩

#print axioms covers_envelope_iff

end KKM
