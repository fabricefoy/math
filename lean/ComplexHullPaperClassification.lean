import ComplexHyperbolicPlaneTransfer
import ComplexHullInterior
import ComplexHullFiniteStages

open Set
open scoped Topology LinearAlgebra.Projectivization

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- The classification and both geometric outcomes for an ordinary
three-point hull in the complex hyperbolic plane. -/
theorem three_point_hull_classification [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (a b c : Point E) :
    let G : Set (Point E) := {a,b,c}
    let H := ordinaryGeodesicHull G
    let S : Set (Lift E) := {(unitRep a).1,(unitRep b).1,(unitRep c).1}
    let planar := InComplexLine S ∨ InTotallyRealPlane form S
    (IsClosed H ↔ planar) ∧ (IsCompact H ↔ planar) ∧
      (planar → stage chordFraction G 2 = H) ∧
      (¬ planar → ¬ IsClosed H ∧ IsCompact (closure H) ∧ (interior (closure H)).Nonempty) := by
  intro G H S planar
  have hC : IsClosed H ↔ planar := three_point_hull_isClosed_iff hd a b c
  have hK : IsCompact H ↔ planar := three_point_hull_isCompact_iff hd a b c
  refine ⟨hC,hK,fun hp => (stage_eq_ordinaryHull_iff hd a b c 2 le_rfl).mpr hp,?_⟩
  intro hp
  have hint := (first_interior_stage_three hd a b c
    (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h))).2
  have hsub : stage chordFraction G 3 ⊆ closure H := by
    change stage chordFraction G 3 ⊆ closure (ordinaryGeodesicHull G)
    rw [← chordFraction_hull_eq_ordinary]
    exact (subset_iUnion _ 3).trans subset_closure
  exact ⟨fun hc => hp (hC.mp hc),ordinaryHull_closure_isCompact (by simp [G]),
    hint.mono (interior_mono hsub)⟩

/-- The all-triples classification specializes to arbitrarily large
isosceles triangles in every finite complex dimension at least two. -/
theorem isosceles_hull_compact_iff_planar [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) (a b c : Point E) (_h : chDist a b = chDist a c) :
    IsCompact (ordinaryGeodesicHull {a,b,c}) ↔
      InComplexLine ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift E)) ∨
      InTotallyRealHyperbolicPlane ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift E)) :=
  three_point_hull_isCompact_iff_ambient hd a b c

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- The corresponding classification in the short-convex CP² trap,
including stage-two attainment and the nonplanar interior. -/
theorem three_point_hull_classification [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (a b c o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({a,b,c} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    let G : Set (ℙ ℂ E) := {a,b,c}
    let H := hull chordInterp G
    let S : Set E := {(unitRep a : E),(unitRep b : E),(unitRep c : E)}
    let planar := InComplexLine S ∨ InTotallyRealPlane firstSlotForm S
    (IsClosed H ↔ planar) ∧ (IsCompact H ↔ planar) ∧
      (planar → stage chordInterp G 2 = H) ∧
      (¬ planar → ¬ IsClosed H ∧ IsCompact (closure H) ∧ (interior (closure H)).Nonempty) := by
  intro G H S planar
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hC : IsClosed H ↔ planar := three_point_hull_isClosed_iff hd a b c o hr hball hG
  have hK : IsCompact H ↔ planar := three_point_hull_isCompact_iff hd a b c o hr hball hG
  refine ⟨hC,hK,fun hp => (stage_eq_ordinaryHull_iff hd a b c o hr hball hG 2 le_rfl).mpr hp,?_⟩
  intro hp
  have hint := (first_interior_stage_three hd a b c o hr hball hG
    (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h))).2
  have hsub : stage chordInterp G 3 ⊆ closure H :=
    (show stage chordInterp G 3 ⊆ H from subset_iUnion _ 3).trans subset_closure
  exact ⟨fun hc => hp (hC.mp hc),
    (projective_isCompact (E := E)).of_isClosed_subset isClosed_closure (subset_univ _),
    hint.mono (interior_mono hsub)⟩

end KKM.FubiniStudy

#print axioms KKM.ComplexHyperbolic.three_point_hull_classification
#print axioms KKM.ComplexHyperbolic.isosceles_hull_compact_iff_planar
#print axioms KKM.FubiniStudy.three_point_hull_classification
