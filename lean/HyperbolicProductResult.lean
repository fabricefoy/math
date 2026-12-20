import HyperbolicProductRigidity

open Set
open scoped unitInterval
open KKM.HullStageDescent
open KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanKlein

namespace KKM.HyperbolicProduct
noncomputable section

/-- The isosceles obstruction in the determinant-one sheet with its genuine
L² product distance. The height normalization is invertible even when the
apex is above the base rather than below it. -/
theorem isosceles_product_hull (A B C : Sheet) {u v : ℝ}
    (hBC : B ≠ C) (hIso : chordLength A.val C.val = chordLength A.val B.val)
    (hNondegenerate : A.val ≠ baseChord B.val C.val (1/2)) (huv : u ≠ v) :
    let S : Set Product := {((A,u) : Product), ((B,v) : Product), ((C,v) : Product)}
    ¬ IsClosed (hull (fun P Q (t : I) => productChord P Q t) S) ∧
      IsCompact (closure (hull (fun P Q (t : I) => productChord P Q t) S)) := by
  let S : Set Product := {((A,u) : Product), ((B,v) : Product), ((C,v) : Product)}
  have hS : S.Finite := ((finite_singleton _).insert _).insert _
  have he : embed '' S = ({(A.val,u),(B.val,v),(C.val,v)} : Set Point) := by
    simp only [S, image_insert_eq, image_singleton]
    rfl
  have hn := isosceles_chart_nonclosed_of_normalized normalized_nonclosed
    A.property.1 B.property.1 C.property.1 A.property.2 B.property.2 C.property.2
    (fun h => hBC (Subtype.ext h)) hIso hNondegenerate huv
  refine ⟨?_,compact_product_hull_closure_of_finite hS⟩
  intro h
  apply hn
  rw [← he]
  exact (isClosed_product_hull_iff hS).mp h

#print axioms isosceles_product_hull

end
end KKM.HyperbolicProduct
