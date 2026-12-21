import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive parameter cube is open and accumulates at the origin. -/
theorem positive_cube (d : ℕ) {r : ℝ} (hr : 0 < r) :
    IsOpen (Set.univ.pi (fun _ : Fin d => Ioo 0 r)) ∧
    (0 : Fin d → ℝ) ∈ closure (Set.univ.pi (fun _ : Fin d => Ioo 0 r)) := by
  refine ⟨isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo), ?_⟩
  rw [mem_closure_pi]
  intro i hi
  rw [closure_Ioo (ne_of_lt hr)]
  exact ⟨le_rfl, hr.le⟩

/-- Linearization of the successive equal-weight interpolation at zero. -/
noncomputable def seedLinear {d : ℕ} (v : Fin d → E) :
    (Fin d → ℝ) →L[ℝ] E :=
  (d : ℝ)⁻¹ • ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

theorem seedLinear_apply {d : ℕ} (v : Fin d → E) (t : Fin d → ℝ) :
    seedLinear v t = (d : ℝ)⁻¹ • ∑ i, t i • v i := by
  simp [seedLinear, ContinuousLinearMap.sum_apply, Finset.smul_sum]

theorem seedLinear_injective {d : ℕ} (hd : d ≠ 0) {v : Fin d → E}
    (hv : LinearIndependent ℝ v) : Function.Injective (seedLinear v) := by
  intro a b hab
  rw [seedLinear_apply, seedLinear_apply] at hab
  have hsum : (∑ i, a i • v i) = ∑ i, b i • v i :=
    (smul_right_injective E (inv_ne_zero (Nat.cast_ne_zero.mpr hd : (d : ℝ) ≠ 0))) hab
  apply hv.fintypeLinearCombination_injective
  simpa only [Fintype.linearCombination_apply] using hsum

end Innami
