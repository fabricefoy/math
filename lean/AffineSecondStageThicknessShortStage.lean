import AffineSecondStageThicknessLower
import SprayProjectiveReparametrization

noncomputable section
open Set Filter
open scoped Topology
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart SprayProjectiveReparametrization AffineHullTrapping HullStageDescent
open CubicHullHeightLimit CoordinateCurvature

/-- Restricting the allowed short chords to a neighborhood can only shrink
the finite stages. The fallback point is already in the preceding stage. -/
theorem neighborhood_stage_subset_shortStage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E × E → E} {p : E} (g : ShortExponential A p)
    (D S : Set E) (n : ℕ) : stage (neighborhoodInterp g D) S n ⊆ shortStage g S n := by
  classical
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro x hx
    rcases hx with hx | ⟨a,ha,b,hb,t,ht⟩
    · exact Or.inl (ih hx)
    · have ha' := ih ha
      have hb' := ih hb
      by_cases h : (a,b) ∈ g.segmentDomain ∧ MapsTo (g.segment (a,b)) (Icc 0 1) D
      · have he : neighborhoodInterp g D a b t = g.segment (a,b) t := by
          simp only [neighborhoodInterp, if_pos h]
        exact Or.inr ⟨a,ha',b,hb',t,by
          simpa only [if_pos h.1, he] using ht⟩
      · have he : neighborhoodInterp g D a b t = a := by
          simp only [neighborhoodInterp, if_neg h]
        rw [he] at ht
        exact Or.inl (ht ▸ ha')

/-- The same content bound for the unrestricted short second stage. -/
theorem affine_shortStage_content_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0)
    (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    (hcurv : c.height (riemann Γ 0 a b a) ≠ 0 ∨ c.height (riemann Γ 0 a b b) ≠ 0) :
    ∃ k > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (k*r^5) ≤
      SprayContent3.content (shortStage g (radialGenerators r a b) 2) := by
  obtain ⟨k,hk,h⟩ := affine_second_stage_content_lower g c hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hha hhb hplane hcurv (D := univ) univ_mem
  refine ⟨k,hk,h.mono ?_⟩
  intro r hr
  exact hr.trans (SprayContent3.content_mono
    (neighborhood_stage_subset_shortStage g univ (radialGenerators r a b) 2))

#print axioms neighborhood_stage_subset_shortStage
#print axioms affine_shortStage_content_lower
end KKM.AffineSecondStageThickness
