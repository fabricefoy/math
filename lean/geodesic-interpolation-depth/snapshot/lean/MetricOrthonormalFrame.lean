import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! An orthonormal linear frame for a positive metric at a point. -/

open scoped InnerProductSpace

namespace KKM.CurvedNormalChart

private def MetricInnerCopy (E : Type*) := E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Choose the model's linear frame so that pullback of the given positive
bilinear form is its original inner product. -/
theorem exists_metric_frame (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hp : ∀ v ≠ 0, 0 < B v v) :
    ∃ e : E ≃L[ℝ] E, ∀ v w, B (e v) (e w) = ⟪v,w⟫_ℝ := by
  let F := MetricInnerCopy E
  letI : AddCommGroup F := inferInstanceAs (AddCommGroup E)
  letI : Module ℝ F := inferInstanceAs (Module ℝ E)
  letI : InnerProductSpace.Core ℝ F :=
    { inner := fun v w => B v w
      conj_inner_symm := fun v w => by change B w v = B v w; exact hs w v
      re_inner_nonneg := fun v => by
        change 0 ≤ B v v
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (hp v hv).le
      add_left := fun a b c => by simp
      smul_left := fun a b r => by change B (r • a) b = r * B a b; simp
      definite := fun v hv => by
        by_contra hne
        exact (hp v hne).ne' hv }
  letI : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℝ F := inferInstanceAs (FiniteDimensional ℝ E)
  let o := stdOrthonormalBasis ℝ E
  let b := stdOrthonormalBasis ℝ F
  let L : E ≃ₗᵢ[ℝ] F := o.repr.trans b.repr.symm
  let e := (show E ≃ₗ[ℝ] E from L.toLinearEquiv).toContinuousLinearEquiv
  exact ⟨e, fun v w => L.inner_map_map v w⟩

end KKM.CurvedNormalChart
