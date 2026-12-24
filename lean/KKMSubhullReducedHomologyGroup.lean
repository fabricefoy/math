import KKMSubhullReducedChains

/-! The quotient of reduced integral cycles by singular boundaries. -/

open CategoryTheory CategoryTheory.Preadditive
open KKM.CellularComparison KKM.FoldedAnnulus

namespace KKM.Subhull

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

private def singularCycleSubmodule (X : TopCat.{0}) : (n : ℕ) → Submodule ℤ (Chain X n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (boundaryLinear X n)

private theorem mem_singularCycleSubmodule {X : TopCat.{0}} {n : ℕ} (c : Chain X n) :
    c ∈ singularCycleSubmodule X n ↔ SingularCycle X n c := by
  cases n with
  | zero => simp [singularCycleSubmodule,SingularCycle]
  | succ n => exact LinearMap.mem_ker

def reducedCycles (X : TopCat.{0}) (n : ℕ) : Submodule ℤ (Chain X n) :=
  singularCycleSubmodule X n ⊓
    (LinearMap.range (boundaryLinear (TopCat.of Unit) n)).comap (pushLinear (toPoint X) n)

theorem mem_reducedCycles {X : TopCat.{0}} {n : ℕ} (c : Chain X n) :
    c ∈ reducedCycles X n ↔ ReducedCycle X n c := by
  change (_ ∧ _) ↔ _
  exact (mem_singularCycleSubmodule c).and Iff.rfl

def reducedBoundaries (X : TopCat.{0}) (n : ℕ) : Submodule ℤ (reducedCycles X n) :=
  (LinearMap.range (boundaryLinear X n)).comap (reducedCycles X n).subtype

/-- The reduced singular group, using the kernel-of-the-map-to-a-point convention. -/
abbrev ReducedSingularGroup (X : TopCat.{0}) (n : ℕ) :=
  (reducedCycles X n) ⧸ reducedBoundaries X n

theorem reducedSingularVanishing_iff_subsingleton (X : TopCat.{0}) (n : ℕ) :
    ReducedSingularVanishing X n ↔ Subsingleton (ReducedSingularGroup X n) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    suffices hz : ∀ c : ReducedSingularGroup X n, c = 0 by rw [hz a,hz b]
    intro c
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h z.1 ((mem_reducedCycles z.1).mp z.2))
  · intro h c hc
    let z : reducedCycles X n := ⟨c,(mem_reducedCycles _).mpr hc⟩
    exact (Submodule.Quotient.mk_eq_zero (reducedBoundaries X n)).mp
      (h.elim (Submodule.Quotient.mk z) 0)

/-- An integral cycle detected with value one gives a split copy of the integers. -/
theorem reducedSingular_split_integers_of_detection {X : TopCat.{0}} {n : ℕ}
    (c : Chain X n) (hc : ReducedCycle X n c) (φ : Chain X n →ₗ[ℤ] ℤ)
    (hφ : φ c = 1) (hb : ∀ b : Chain X (n+1), φ (boundary b) = 0) :
    ∃ (i : ℤ →ₗ[ℤ] ReducedSingularGroup X n) (r : ReducedSingularGroup X n →ₗ[ℤ] ℤ),
      r.comp i = LinearMap.id := by
  let z : reducedCycles X n := ⟨c,(mem_reducedCycles _).mpr hc⟩
  let q := reducedBoundaries X n
  have hker : q ≤ LinearMap.ker (φ.comp (reducedCycles X n).subtype) := by
    intro w hw
    obtain ⟨b,hb'⟩ : ∃ b, boundary b = w.1 := hw
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,Submodule.subtype_apply,← hb']; exact hb b)
  let r := q.liftQ (φ.comp (reducedCycles X n).subtype) hker
  refine ⟨LinearMap.toSpanSingleton ℤ _ (Submodule.Quotient.mk z),r,?_⟩
  apply LinearMap.ext
  intro t
  change r (t • Submodule.Quotient.mk z) = t
  rw [map_smul]
  change t • φ c = t
  rw [hφ]
  simp

theorem reducedSingular_boundary_splits_integers (n : ℕ) {X : TopCat.{0}}
    (i : TopCat.of (singularBoundary n) ⟶ X) (r : X ⟶ TopCat.of (singularBoundary n))
    (hr : i ≫ r = 𝟙 _) :
    ∃ (j : ℤ →ₗ[ℤ] ReducedSingularGroup X n) (s : ReducedSingularGroup X n →ₗ[ℤ] ℤ),
      s.comp j = LinearMap.id := by
  obtain ⟨c,φ,hc,hφ,hb⟩ := reduced_obstruction_of_boundary_retract n i r hr
  exact reducedSingular_split_integers_of_detection c hc φ hφ hb

end

end KKM.Subhull
