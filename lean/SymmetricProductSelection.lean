import SymmetricProductCurvatureAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selecting a most negatively curved plane in a finite-dimensional space. -/
open Set Metric
open scoped InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem linear_term_zero (a b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a * t^2 + b * t) : b = 0 := by
  have hm : IsLocalMin (fun t : ℝ => a * t^2 + b * t) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using h t
  have hd : HasDerivAt (fun t : ℝ => a * t^2 + b * t) b 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul a).add
      ((hasDerivAt_id (0 : ℝ)).const_mul b) using 1 <;> simp
  exact hm.hasDerivAt_eq_zero hd

/-- Equality in a lower bound for a symmetric quadratic form gives an
actual eigenvector, without a choice of eigenbasis. -/
theorem eigen_of_min (J : E →ₗ[ℝ] E) (μ : ℝ) (u : E)
    (hs : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ)
    (hl : ∀ x, μ * ⟪x,x⟫_ℝ ≤ ⟪J x,x⟫_ℝ)
    (he : ⟪J u,u⟫_ℝ = μ * ⟪u,u⟫_ℝ) : J u = μ • u := by
  have hb (w : E) : ⟪J u,w⟫_ℝ = μ * ⟪u,w⟫_ℝ := by
    have hp (t : ℝ) :
        0 ≤ (⟪J w,w⟫_ℝ - μ * ⟪w,w⟫_ℝ) * t^2 +
          (2 * (⟪J u,w⟫_ℝ - μ * ⟪u,w⟫_ℝ)) * t := by
      have hh := hl (u + t • w)
      have hsym : ⟪J w,u⟫_ℝ = ⟪J u,w⟫_ℝ := by
        rw [hs, real_inner_comm]
      have hwu : ⟪w,u⟫_ℝ = ⟪u,w⟫_ℝ := real_inner_comm _ _
      simp only [map_add,map_smul,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,he,hsym,hwu] at hh
      nlinarith only [hh]
    have hh := linear_term_zero _ _ hp
    linarith only [hh]
  have hz : ⟪J u - μ • u,J u - μ • u⟫_ℝ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,hb,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

#print axioms eigen_of_min

section
variable [FiniteDimensional ℝ E]

private def liftBilinear :
    (E →ₗ[ℝ] E →ₗ[ℝ] E) →ₗ[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap :
    (E →ₗ[ℝ] E →L[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E →L[ℝ] E).toLinearMap.comp
    (LinearMap.compRight
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).toLinearMap)

private def liftTrilinear (R : KKM.SymmetricProductCurvatureAlgebra.Tensor E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap ((LinearMap.compRight (liftBilinear (E := E))) R)

private theorem continuous_sectional
    (R : KKM.SymmetricProductCurvatureAlgebra.Tensor E) :
    Continuous (fun p : E × E => ⟪R p.1 p.2 p.2,p.1⟫_ℝ) := by
  have hc : Continuous (fun p : E × E => liftTrilinear R p.1 p.2 p.2) :=
    ((((liftTrilinear R).continuous.comp continuous_fst).clm_apply
      continuous_snd).clm_apply continuous_snd)
  exact hc.inner continuous_fst

/-- The minimum of sectional curvature is attained on the product of unit
spheres. The two vectors need not initially be chosen orthogonal. -/
theorem exists_sectional_min
    (R : KKM.SymmetricProductCurvatureAlgebra.Tensor E)
    (hne : ∃ u h : E, ‖u‖ = 1 ∧ ‖h‖ = 1 ∧ ⟪R u h h,u⟫_ℝ < 0) :
    ∃ u h : E, ‖u‖ = 1 ∧ ‖h‖ = 1 ∧
      ⟪R u h h,u⟫_ℝ < 0 ∧
      ∀ x y : E, ⟪R u h h,u⟫_ℝ * ⟪x,x⟫_ℝ * ⟪y,y⟫_ℝ ≤ ⟪R x y y,x⟫_ℝ := by
  obtain ⟨u₀,h₀,hu₀,hh₀,hneg⟩ := hne
  let S := sphere (0 : E) 1
  have mem (x : E) : x ∈ S ↔ ‖x‖ = 1 := by
    simp [S, Metric.mem_sphere, dist_zero_right]
  have hs : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hn : (S ×ˢ S).Nonempty := ⟨(u₀,h₀), (mem _).mpr hu₀, (mem _).mpr hh₀⟩
  obtain ⟨p,hp,hm⟩ := hs.exists_isMinOn hn (continuous_sectional R).continuousOn
  have hu : ‖p.1‖ = 1 := (mem _).mp hp.1
  have hh : ‖p.2‖ = 1 := (mem _).mp hp.2
  have hlt : ⟪R p.1 p.2 p.2,p.1⟫_ℝ < 0 :=
    lt_of_le_of_lt (hm (show (u₀,h₀) ∈ S ×ˢ S from ⟨(mem _).mpr hu₀,(mem _).mpr hh₀⟩)) hneg
  refine ⟨p.1,p.2,hu,hh,hlt,?_⟩
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have nx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have normed (z : E) (hz : 0 < ‖z‖) : ‖(‖z‖)⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hz.ne']
  have he := hm (show ((‖x‖)⁻¹ • x,(‖y‖)⁻¹ • y) ∈ S ×ˢ S from
    ⟨(mem _).mpr (normed x nx), (mem _).mpr (normed y ny)⟩)
  change ⟪R p.1 p.2 p.2,p.1⟫_ℝ ≤
    ⟪R ((‖x‖)⁻¹ • x) ((‖y‖)⁻¹ • y) ((‖y‖)⁻¹ • y), (‖x‖)⁻¹ • x⟫_ℝ at he
  have heq : ⟪R ((‖x‖)⁻¹ • x) ((‖y‖)⁻¹ • y) ((‖y‖)⁻¹ • y),
      (‖x‖)⁻¹ • x⟫_ℝ = ⟪R x y y,x⟫_ℝ / (‖x‖^2 * ‖y‖^2) := by
    simp only [map_smul,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right,div_eq_mul_inv,mul_inv_rev,pow_two]
    ring
  rw [heq] at he
  have he' := (le_div_iff₀ (mul_pos (sq_pos_of_pos nx) (sq_pos_of_pos ny))).mp he
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  nlinarith only [he']

end
#print axioms eigen_of_min
#print axioms exists_sectional_min
end KKM.SymmetricProductSelection
