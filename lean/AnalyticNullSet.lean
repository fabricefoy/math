import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace KKM.AnalyticNullSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A scalar analytic function on a real vector space that is nonzero
    somewhere has a null zero set for Haar measure. -/
theorem ae_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hf : ∀ x, AnalyticAt ℝ f x) {u : E} (hu : f u ≠ 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 := by
  let ray (z : E) (t : ℝ) := u + t • (z-u)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hray (z : E) : AnalyticOnNhd ℝ (fun t => f (ray z t)) (univ : Set ℝ) := by
    intro t _
    have h : AnalyticAt ℝ (ray z) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hf (ray z t)).comp h
  have h₁ (z : E) : ∀ᵐ t : ℝ ∂volume, f (ray z t) ≠ 0 := by
    rcases (hray z).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact False.elim (hu (by simpa only [ray,zero_smul,add_zero,Pi.zero_apply] using h (mem_univ (0:ℝ))))
    · have h' := ae_restrict_le_codiscreteWithin (μ := volume) (U := (univ : Set ℝ)) MeasurableSet.univ
      rw [Measure.restrict_univ] at h'
      exact h' h
  have hm : MeasurableSet {p : E × ℝ | f (ray p.1 p.2) ≠ 0} := by
    have h : Continuous (fun p : E × ℝ => f (ray p.1 p.2)) :=
      hc.comp (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
    exact (isClosed_singleton.preimage h).isOpen_compl.measurableSet
  have h₂ : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, f (ray x t) ≠ 0 := (ae_ae_comm hm).mp (Filter.Eventually.of_forall h₁)
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff,setOf_eq_eq_singleton] using
      (measure_singleton (0:ℝ) : (volume : Measure ℝ) {(0 : ℝ)} = 0)
  obtain ⟨t,ht,hte⟩ := (hne.and h₂).exists
  have hn : μ {z | f (ray z t) = 0} = 0 := by simpa only [ae_iff,not_ne_iff] using hte
  have hi : AffineMap.homothety u t '' {z | f (ray z t) = 0} = {x | f x = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      simpa [ray,AffineMap.homothety_apply,add_comm] using hz
    · intro x hx
      let z := u + t⁻¹ • (x-u)
      have hz : ray z t = x := by
        dsimp only [ray,z]
        rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ht,one_smul,add_sub_cancel]
      exact ⟨z,by simpa only [mem_setOf_eq,hz] using hx,
        by simpa [ray,AffineMap.homothety_apply,add_comm] using hz⟩
  rw [ae_iff]
  simp only [not_ne_iff,← hi,addHaar_image_homothety,hn,mul_zero]

end KKM.AnalyticNullSet
