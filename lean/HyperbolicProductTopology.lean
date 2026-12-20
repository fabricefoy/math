import HyperbolicProductCompact

open Set Matrix KKM.MatrixPowerMeanCurvature KKM.MatrixPowerMeanChord KKM.HullStageDescent
open scoped UpperHalfPlane unitInterval

namespace KKM.HyperbolicProduct
noncomputable section

theorem isometry_toUpper : Isometry toUpper := by
  apply Isometry.of_dist_eq
  intro P Q
  rfl

theorem continuous_sheet_val : Continuous (fun P : Sheet => P.val) := by
  have h : Continuous (fun z : ℍ => halfPlaneMatrix z.re z.im) := by
    have hr := UpperHalfPlane.continuous_re
    have hi := UpperHalfPlane.continuous_im
    have hn : ∀ z : ℍ, z.im ≠ 0 := fun z => z.im_ne_zero
    have h00 := ((hr.pow 2).add (hi.pow 2)).div hi hn
    have h01 := hr.div hi hn
    have h11 := hi.inv₀ hn
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h01
    · exact h11
  have he : (fun P : Sheet => P.val) =
      (fun z : ℍ => halfPlaneMatrix z.re z.im) ∘ toUpper := by
    funext P
    exact (matrix_toUpper P).symm
  rw [he]
  exact h.comp isometry_toUpper.continuous

theorem continuous_embed : Continuous embed := by
  change Continuous ((fun z : Sheet × ℝ => (z.1.val,z.2)) ∘
    (WithLp.equiv 2 (Sheet × ℝ)))
  exact ((continuous_sheet_val.comp continuous_fst).prodMk continuous_snd).comp
    (WithLp.prod_continuous_equiv 2 Sheet ℝ)

/-- For finite generators, compact trapping and continuity identify closedness
in the product with closedness of the corresponding matrix hull. -/
theorem isClosed_product_hull_iff {S : Set Product} (hS : S.Finite) :
    IsClosed (hull (fun P Q (t : I) => productChord P Q t) S) ↔
      IsClosed (hull (chord 0) (embed '' S)) := by
  constructor
  · intro h
    have hc := compact_product_hull_closure_of_finite hS
    rw [h.closure_eq] at hc
    rw [← product_hull_image]
    exact (hc.image continuous_embed).isClosed
  · intro h
    have hh := h.preimage continuous_embed
    rw [← product_hull_image, Set.preimage_image_eq _ embed_injective] at hh
    exact hh

#print axioms continuous_sheet_val
#print axioms continuous_embed
#print axioms isClosed_product_hull_iff

end
end KKM.HyperbolicProduct
