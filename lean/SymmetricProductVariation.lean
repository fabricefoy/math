import SymmetricProductCurvatureAlgebra
import Mathlib.Analysis.InnerProductSpace.Projection

/-! First variation of the Jacobi operator at a Lie triple system. -/
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductVariation

open KKM.SymmetricProductCurvatureAlgebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : Curvature E) (W : Submodule ℝ E)

/-- The Jacobi operator of a tangent vector preserves the tangent slice and
its orthogonal complement. -/
theorem jacobi_preserves_slice
    (hw : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, T.R x y z ∈ W)
    {v : E} (hv : v ∈ W) :
    (∀ w ∈ W, T.J v w ∈ W) ∧ (∀ n ∈ Wᗮ, T.J v n ∈ Wᗮ) := by
  have h (w : E) (hw' : w ∈ W) : T.J v w ∈ W := hw w hw' v hv v hv
  refine ⟨h,?_⟩
  intro n hn
  rw [Submodule.mem_orthogonal]
  intro w hw'
  rw [← T.J_symmetric v w n]
  exact Submodule.inner_right_of_mem_orthogonal (h w hw') hn

/-- The mixed block of the derivative of J(v) vanishes in a normal
direction. This is the algebraic input for differentiating the Jacobi
solution in the normal direction. -/
theorem jacobi_variation_orthogonal
    (hw : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, T.R x y z ∈ W)
    {v w z n : E} (hv : v ∈ W) (hw' : w ∈ W) (hz : z ∈ W) (hn : n ∈ Wᗮ) :
    ⟪T.R w n v + T.R w v n,z⟫_ℝ = 0 := by
  have h₁ : ⟪T.R w n v,z⟫_ℝ = 0 := by
    rw [T.pair w n v z]
    exact Submodule.inner_right_of_mem_orthogonal (hw v hv z hz w hw') hn
  have h₂ : ⟪T.R w v n,z⟫_ℝ = 0 := by
    rw [T.metric]
    rw [Submodule.inner_left_of_mem_orthogonal (hw w hw' v hv z hz) hn,neg_zero]
  rw [inner_add_left,h₁,h₂,add_zero]

/-- Actual scalar derivative of the Jacobi pairing in a normal direction. -/
theorem jacobi_pairing_derivative_zero
    (hw : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, T.R x y z ∈ W)
    {v w z n : E} (hv : v ∈ W) (hw' : w ∈ W) (hz : z ∈ W) (hn : n ∈ Wᗮ) :
    HasDerivAt (fun t : ℝ => ⟪T.R w (v + t • n) (v + t • n),z⟫_ℝ) 0 0 := by
  have h₀ : ⟪T.R w n v + T.R w v n,z⟫_ℝ = 0 :=
    jacobi_variation_orthogonal T W hw hv hw' hz hn
  have he (t : ℝ) : ⟪T.R w (v + t • n) (v + t • n),z⟫_ℝ =
      ⟪T.R w v v,z⟫_ℝ + t^2 * ⟪T.R w n n,z⟫_ℝ := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      inner_add_left,real_inner_smul_left] at *
    linear_combination t * h₀
  have hd : HasDerivAt (fun t : ℝ => ⟪T.R w v v,z⟫_ℝ +
      t^2 * ⟪T.R w n n,z⟫_ℝ) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) ⟪T.R w v v,z⟫_ℝ).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const ⟪T.R w n n,z⟫_ℝ) using 1 <;> simp
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)

#print axioms jacobi_preserves_slice
#print axioms jacobi_variation_orthogonal
#print axioms jacobi_pairing_derivative_zero
end KKM.SymmetricProductVariation
