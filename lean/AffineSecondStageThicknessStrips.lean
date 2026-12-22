import AffineSecondStageThicknessBox

open Filter Set Metric
open scoped Topology

namespace KKM.AffineSecondStageThickness

/-- Two distinct limiting heights yield common uniform strips on a small ball. -/
theorem eventually_height_strips {X : Type*} [PseudoMetricSpace X] {c : X}
    {F G : ℝ × X → ℝ} {f g : ℝ} (hfg : g < f)
    (hF : Tendsto F ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 c) (𝓝 f))
    (hG : Tendsto G ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 c) (𝓝 g)) :
    ∃ ρ > 0, ∃ d u : ℝ, d < u ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ w ∈ closedBall c ρ, G (r,w) ≤ d ∧ u ≤ F (r,w) := by
  let d := (2*g+f)/3
  let u := (g+2*f)/3
  have hd : g < d := by dsimp [d]; linarith
  have hu : u < f := by dsimp [u]; linarith
  have h := (hG.eventually (Iio_mem_nhds hd)).and (hF.eventually (Ioi_mem_nhds hu))
  obtain ⟨U, hU, V, hV, hUV⟩ := (Filter.eventually_prod_iff.mp h)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ρ/2, half_pos hρ, d, u, by dsimp [d,u]; linarith, ?_⟩
  filter_upwards [hU] with r hr w hw
  have hh := hUV hr (hρV (closedBall_subset_ball (half_lt_self hρ) hw))
  exact ⟨hh.1.le, hh.2.le⟩

#print axioms eventually_height_strips
end KKM.AffineSecondStageThickness
