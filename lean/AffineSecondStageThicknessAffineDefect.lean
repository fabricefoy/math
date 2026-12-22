import AffineSecondStageThicknessDefect

noncomputable section
open Filter Set Metric
open scoped Topology NNReal
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart SprayChordDefect

/-- In affine normal coordinates the normalized chord defect is quadratically
small in the joint Lipschitz norm, with no exclusion of coincident endpoints. -/
theorem eventually_affine_scaledDefect {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ ab ∈ closedBall (0 : E × E) R, ∀ cd ∈ closedBall (0 : E × E) R,
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
          dist (scaledDefect g r ab t) (scaledDefect g r cd u) ≤
            C * r^2 * (dist ab cd + dist t u) := by
  obtain ⟨ρ,hρ,K,B,hA,hK,hB⟩ := affine_acceleration_bounds hΓ hzero
  exact eventually_scaledDefect_le g hA hρ hK 2 hB hR

#print axioms eventually_affine_scaledDefect
end KKM.AffineSecondStageThickness
