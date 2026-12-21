import EinsteinRadialHull
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set
open scoped InnerProductSpace

namespace KKM.EinsteinStationaryAdaptedFrame

open CoordinateMetricJet
open EinsteinRadialHull (ec dot_ec)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Complete a prescribed ordered orthonormal pair without changing either
    of its two vectors. The two slots may be chosen in advance. -/
theorem exists_pair_frame {v w : Coords I} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hvw : v ⬝ᵥ w = 0) {i j : I} (hij : i ≠ j) :
    ∃ L : Coords I ≃L[ℝ] Coords I,
      (∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b) ∧ L (axis i) = v ∧ L (axis j) = w := by
  let s : Set I := {i,j}
  let f (k : I) : EuclideanSpace ℝ I := if k = i then ec v else ec w
  have ho : Orthonormal ℝ (s.restrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    have h₁ : a = i ∨ a = j := by simpa [s] using ha
    have h₂ : b = i ∨ b = j := by simpa [s] using hb
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp only [Set.restrict_apply,f,if_pos rfl,if_neg (Ne.symm hij),Subtype.ext_iff,
        ← dot_ec,hv,hw,hvw,dotProduct_comm w v,hij,Ne.symm hij,ite_true,ite_false]
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [EuclideanSpace,WithLp,Module.finrank_pi])
  let L := (ec (ι := I)).trans (B.repr.symm.toContinuousLinearEquiv.trans (ec (ι := I)).symm)
  have hbasis (k : I) : L (axis k) = ec.symm (B k) := by
    change ec.symm (B.repr.symm (ec (axis k))) = _
    have h : ec (axis k) = EuclideanSpace.single k 1 := rfl
    rw [h,B.repr_symm_single]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a b
    rw [dot_ec,dot_ec]
    change ⟪ec (ec.symm (B.repr.symm (ec a))),ec (ec.symm (B.repr.symm (ec b)))⟫_ℝ = _
    simp only [ContinuousLinearEquiv.apply_symm_apply,LinearIsometryEquiv.inner_map_map]
  · rw [hbasis]
    have hh := hB i (by simp [s])
    change B i = f i at hh
    rw [hh]
    simp [f]
  · rw [hbasis]
    have hh := hB j (by simp [s])
    change B j = f j at hh
    rw [hh]
    simp [f,Ne.symm hij]

end KKM.EinsteinStationaryAdaptedFrame
