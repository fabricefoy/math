import SymmetricProductCross
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A constant-coefficient Jacobi flow in the parallel frame. -/
open Set
open scoped Topology InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductFlow

open RadialJacobiIsometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- The first-order Jacobi generator. -/
def block (B : E →L[ℝ] E) : (E × E) →L[ℝ] E × E :=
  (ContinuousLinearMap.snd ℝ E E).prod (-(B.comp (ContinuousLinearMap.fst ℝ E E)))

/-- The endpoint of the Jacobi field with zero initial value and given
initial derivative. -/
def endpoint (B : E →L[ℝ] E) : E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp
    ((NormedSpace.exp ℝ (block B)).comp (ContinuousLinearMap.inr ℝ E E))

private theorem phase_deriv (B : E →L[ℝ] E) (w : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • block B) (0,w))
      (block B (NormedSpace.exp ℝ (t • block B) (0,w))) t := by
  have h := (hasDerivAt_exp_smul_const' (block B) t).clm_apply
    (hasDerivAt_const t (0,w))
  simpa only [ContinuousLinearMap.mul_apply,map_zero,add_zero] using h

/-- The exponential of the block generator solves the Jacobi IVP. -/
theorem endpoint_solution (B : E →L[ℝ] E) (w : E) :
    ∃ y dy : ℝ → E, y 0 = 0 ∧ dy 0 = w ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
        HasDerivWithinAt dy (-(B (y t))) (Icc 0 1) t) ∧ endpoint B w = y 1 := by
  let q := fun t : ℝ => NormedSpace.exp ℝ (t • block B) (0,w)
  let y := fun t => (q t).1
  let dy := fun t => (q t).2
  have hq (t : ℝ) : HasDerivAt q (block B (q t)) t := phase_deriv B w t
  refine ⟨y,dy,?_,?_,?_,?_⟩
  · simp [y,q]
  · simp [dy,q]
  · intro t ht
    have h₁ := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hq t)
    have h₂ := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hq t)
    exact ⟨by simpa [y,dy,block,Function.comp_def] using h₁.hasDerivWithinAt (s := Icc 0 1),
      by simpa [y,dy,block,Function.comp_def] using h₂.hasDerivWithinAt (s := Icc 0 1)⟩
  · simp [endpoint,y,q]

#print axioms endpoint_solution

end KKM.SymmetricProductFlow
