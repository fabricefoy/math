import AffineSecondStageThicknessShortStage
import SprayContentAffine
import CubicHullAffinePaper

open Set Filter
open scoped Topology ContDiff ENNReal

namespace KKM.SprayContent3

open ShortGeodesicChart CubicHullTheorem CubicHullHeightLimit CoordinateCurvature
open CovariantJacobi SprayProjectiveReparametrization
open private separating_covector from CubicHullAffinePaper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [ProperSpace E]

/-- The prescribed affine normal-coordinate triple has second-stage content
at least cr⁵ whenever either curvature vector is transverse to its plane. -/
theorem affine_content_lower_of_transverse {Γ : Symbols E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ a b, Γ x a b = Γ x b a)
    (hrad : ∀ᶠ x in 𝓝 (0:E), Γ x x x = 0)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hcurv : riemann Γ 0 a b a ∉ Submodule.span ℝ ({a,b} : Set E) ∨
      riemann Γ 0 a b b ∉ Submodule.span ℝ ({a,b} : Set E)) :
    ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c*r^5) ≤ content (shortStage g (radialGenerators r a b) 2) := by
  have hν : ∃ ν : E →L[ℝ] ℝ, ν a = 0 ∧ ν b = 0 ∧
      (ν (riemann Γ 0 a b a) ≠ 0 ∨ ν (riemann Γ 0 a b b) ≠ 0) := by
    rcases hcurv with h | h
    · obtain ⟨ν,hνa,hνb,hν⟩ := separating_covector a b ha hb h
      exact ⟨ν,hνa,hνb,Or.inl hν⟩
    · obtain ⟨ν,hνa,hνb,hν⟩ := separating_covector a b ha hb h
      exact ⟨ν,hνa,hνb,Or.inr hν⟩
  obtain ⟨ν,hνa,hνb,hν⟩ := hν
  let d := generatorCoordinates a b ν
  obtain ⟨hxa,hya,hxb,hyb,hna,hnb,hplane⟩ := generatorCoordinates_spec a b ν ha hb
  exact AffineSecondStageThickness.affine_shortStage_content_lower g d hΓ hzero
    hs hrad a b hxa hya hxb hyb hna hnb hνa hνb hplane hν

theorem affine_thickness_detects_curvature : AffineThicknessDetectsCurvature E := by
  intro Γ g hΓ hzero hs hrad a b ha hb htrans
  obtain ⟨c,hc,h⟩ := affine_content_lower_of_transverse g hΓ hzero hs hrad a b ha hb (Or.inr htrans)
  filter_upwards [h,self_mem_nhdsWithin] with r hr hpos
  have hpos' : 0 < r := hpos
  exact ne_of_gt ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le hr)

#print axioms affine_content_lower_of_transverse
#print axioms affine_thickness_detects_curvature

end KKM.SprayContent3
