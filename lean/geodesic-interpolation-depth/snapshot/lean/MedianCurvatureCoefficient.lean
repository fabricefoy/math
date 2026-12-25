import Mathlib.Analysis.InnerProductSpace.Basic

/-! Coefficient of the signed squared-distance median defect. -/

open scoped InnerProductSpace

namespace KKM.MedianCurvatureCoefficient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cubic difference of the two median points gives the sectional
coefficient of the proposed estimator. Here A models R(u,v). -/
theorem defect_coefficient (A : E →ₗ[ℝ] E) (u v : E)
    (hskew : ∀ x y, ⟪A x, y⟫_ℝ = -⟪A y, x⟫_ℝ) :
    -6 * ⟪(1 / 3 : ℝ) • (u + v), (1 / 54 : ℝ) • A (u - (2 : ℝ) • v)⟫_ℝ =
      ⟪A v, u⟫_ℝ / 9 := by
  have hu : ⟪u, A u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    linarith only [hskew u u]
  have hv : ⟪v, A v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    linarith only [hskew v v]
  have hm : ⟪v, A u⟫_ℝ = -⟪A v, u⟫_ℝ := (real_inner_comm _ _).trans (hskew _ _)
  have hn : ⟪u, A v⟫_ℝ = ⟪A v, u⟫_ℝ := real_inner_comm _ _
  rw [real_inner_smul_left, real_inner_smul_right, map_sub, map_smul, inner_add_left]
  simp only [inner_sub_right, real_inner_smul_right, hu, hv, hm, hn]
  ring

end KKM.MedianCurvatureCoefficient

#print axioms KKM.MedianCurvatureCoefficient.defect_coefficient
