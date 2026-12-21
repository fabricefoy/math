import SymmetricProductFlow

open Set
open scoped Topology InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem block_eq (B : E →L[ℝ] E) :
    block B = (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) -
      (ContinuousLinearMap.inr ℝ E E).comp
        (B.comp (ContinuousLinearMap.fst ℝ E E)) := by
  ext x <;> simp [block]

/-- Differentiability in the constant Jacobi operator, using the operator
exponential of the first-order system. -/
theorem endpoint_differentiable : Differentiable ℝ (endpoint : (E →L[ℝ] E) → E →L[ℝ] E) := by
  have hb : Differentiable ℝ (block : (E →L[ℝ] E) → (E × E) →L[ℝ] E × E) := by
    simp_rw [show (block : (E →L[ℝ] E) → _) = fun B =>
      (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) -
        (ContinuousLinearMap.inr ℝ E E).comp (B.comp (ContinuousLinearMap.fst ℝ E E)) from
          funext block_eq]
    fun_prop
  have he : Differentiable ℝ
      (NormedSpace.exp ℝ : ((E × E) →L[ℝ] E × E) → ((E × E) →L[ℝ] E × E)) :=
    fun x => (NormedSpace.exp_analytic x).differentiableAt
  unfold endpoint
  fun_prop

section Hilbert
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The Jacobi endpoint commutes with an intertwining map. -/
theorem endpoint_intertwine (B C S : F →L[ℝ] F)
    (hc : ∀ x, S (B x) = C (S x)) (w : F) :
    S (endpoint B w) = endpoint C (S w) := by
  obtain ⟨y,dy,hy0,hdy0,hy,hy1⟩ := endpoint_solution B w
  obtain ⟨z,dz,hz0,hdz0,hz,hz1⟩ := endpoint_solution C (S w)
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (S ∘ y) ((S ∘ dy) t) (Icc 0 1) t ∧
      HasDerivWithinAt (S ∘ dy) (-(C ((S ∘ y) t))) (Icc 0 1) t := by
    refine ⟨S.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht).1,?_⟩
    simpa only [Function.comp_apply,map_neg,hc] using
      S.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht).2
  have he := RadialJacobiIsometry.jacobi_ivp_compare C hs hz
    (show (S ∘ y) 0 = z 0 ∧ (S ∘ dy) 0 = dz 0 by
      simp only [Function.comp_apply,hy0,hdy0,hz0,hdz0,map_zero,and_self])
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  exact (congrArg S hy1).trans (he.trans hz1.symm)

end Hilbert
#print axioms endpoint_intertwine
#print axioms endpoint_differentiable
end KKM.SymmetricProductFlow
