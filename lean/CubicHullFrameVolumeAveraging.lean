import CubicHullFrameVolume
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Set
open scoped ENNReal

namespace CubicHullFrameVolume

/-- A right-invariant probability on a group averages any transitive measurable
action to the unique invariant probability on its orbit. -/
theorem invariant_probability_eq_orbit
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    (ρ : Measure G) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (a : G → X → X) (x₀ : X)
    (ha : Measurable (fun z : G × X => a z.1 z.2))
    (hm : ∀ h : G, Measurable (fun g : G => g * h))
    (hr : ∀ h : G, ρ.map (fun g => g * h) = ρ)
    (hc : ∀ g h x, a (g * h) x = a g (a h x))
    (ht : ∀ x, ∃ h, a h x₀ = x)
    (hi : ∀ g, μ.map (a g) = μ) :
    μ = ρ.map (fun g => a g x₀) := by
  apply Measure.ext
  intro s hs
  let D : Set (G × X) := (fun z => a z.1 z.2) ⁻¹' s
  have hD : MeasurableSet D := ha hs
  have hl (g : G) : μ (Prod.mk g ⁻¹' D) = μ s := by
    have hg : Measurable (a g) := ha.comp (measurable_const.prodMk measurable_id)
    exact (Measure.map_apply hg hs).symm.trans (congrArg (fun m : Measure X => m s) (hi g))
  have hh : MeasurableSet ((fun g : G => (g, x₀)) ⁻¹' D) :=
    (measurable_id.prodMk measurable_const) hD
  have hr' (x : X) : ρ ((fun g => (g, x)) ⁻¹' D) = ρ ((fun g => (g, x₀)) ⁻¹' D) := by
    obtain ⟨h, rfl⟩ := ht x
    have he : ((fun g => (g, a h x₀)) ⁻¹' D) =
        (fun g : G => g * h) ⁻¹' ((fun g => (g, x₀)) ⁻¹' D) := by
      ext g
      exact (congrArg (fun y => y ∈ s) (hc g h x₀)).symm.to_iff
    rw [he, ← Measure.map_apply (hm h) hh, hr]
  have he := (Measure.prod_apply (μ := ρ) (ν := μ) hD).symm.trans
    (Measure.prod_apply_symm (μ := ρ) (ν := μ) hD)
  simp_rw [hl] at he
  simp_rw [hr'] at he
  simp only [lintegral_const, measure_univ, mul_one] at he
  have hf : Measurable (fun g => a g x₀) :=
    ha.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hf hs]
  exact he

#print axioms invariant_probability_eq_orbit
end CubicHullFrameVolume
