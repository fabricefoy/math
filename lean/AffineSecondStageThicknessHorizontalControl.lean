import AffineSecondStageThicknessBarycentric

noncomputable section
open Set Metric Filter
open scoped Topology
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart QuarticFinslerThickness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Horizontal error, estimated as the projection of actual minus flat. -/
theorem eventually_horizontal_control [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (p : E →L[ℝ] Plane) (x y z : E) {l h : ℝ} (hl : 1/3 < l) (hh : h < 2/3) :
    ∃ ρ > 0, ∃ H ≥ 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc l h,
      (∀ w ∈ closedBall centroidPlane ρ,
        ‖p (scaledJoinError g x y z r (edgeTimes w t))‖ ≤ H*r^2) ∧
      (∀ w ∈ closedBall centroidPlane ρ, ∀ w' ∈ closedBall centroidPlane ρ,
        dist (p (scaledJoinError g x y z r (edgeTimes w t)))
          (p (scaledJoinError g x y z r (edgeTimes w' t))) ≤ H*r^2*dist w w') := by
  obtain ⟨ρ,hρ,K,hK,ht⟩ := exists_edgeTimes_bounds hl hh
  obtain ⟨C,hC,hC'⟩ := eventually_scaledJoinError_le g hΓ hzero x y z
  let H := ‖p‖*C*max 1 K
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h1 : ‖p‖*C ≤ H := by
    dsimp [H]
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hC) (le_max_left ..)
  have h2 : ‖p‖*C*K ≤ H := by
    dsimp [H]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (mul_nonneg (norm_nonneg _) hC)
  refine ⟨ρ,hρ,H,hH,?_⟩
  filter_upwards [hC'] with r hr t ht'
  obtain ⟨hmem,hdist⟩ := ht t ht'
  constructor
  · intro w hw
    calc
      _ ≤ ‖p‖ * ‖scaledJoinError g x y z r (edgeTimes w t)‖ := p.le_opNorm _
      _ ≤ ‖p‖ * (C*r^2) := mul_le_mul_of_nonneg_left (hr.1 _ (hmem w hw)) (norm_nonneg _)
      _ = (‖p‖*C)*r^2 := by ring
      _ ≤ H*r^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · intro w hw w' hw'
    have hp (a b : E) : dist (p a) (p b) ≤ ‖p‖*dist a b := by
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact p.le_opNorm _
    calc
      _ ≤ ‖p‖ * dist (scaledJoinError g x y z r (edgeTimes w t))
          (scaledJoinError g x y z r (edgeTimes w' t)) := hp _ _
      _ ≤ ‖p‖ * (C*r^2*dist (edgeTimes w t) (edgeTimes w' t)) :=
        mul_le_mul_of_nonneg_left (hr.2 _ (hmem w hw) _ (hmem w' hw')) (norm_nonneg _)
      _ ≤ ‖p‖ * (C*r^2*(K*dist w w')) := by gcongr; exact hdist w w'
      _ = (‖p‖*C*K)*r^2*dist w w' := by ring
      _ ≤ H*r^2*dist w w' := by gcongr

#print axioms eventually_horizontal_control
end KKM.AffineSecondStageThickness
