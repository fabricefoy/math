import SprayStageTwoParam
import AffineSecondStageThicknessAffineDefect

noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart SprayChordDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Difference between actual and flat two-edge joins, at unit scale. -/
def scaledJoinError {A : E × E → E} (g : ShortExponential A 0)
    (x y z : E) (r : ℝ) (q : Fin 3 → ℝ) : E :=
  r⁻¹ • (twoJoin g.segment (r • z,r • x) (r • z,r • y) q -
    twoJoin affine (r • z,r • x) (r • z,r • y) q)

omit [CompleteSpace E] in
private theorem scaled_pair_mem (x y : E) {R r : ℝ} (hr : 0 ≤ r)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    (r • x,r • y) ∈ closedBall (0 : E × E) (R*r) := by
  simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx hr],
    by nlinarith [mul_le_mul_of_nonneg_left hy hr]⟩

/-- The actual two-join error is uniformly quadratically small and Lipschitz
in all three affine times. -/
theorem eventually_scaledJoinError_le [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) (x y z : E) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ q ∈ Cube, ‖scaledJoinError g x y z r q‖ ≤ H*r^2) ∧
      (∀ (q : Fin 3 → ℝ), q ∈ Cube → ∀ q' : Fin 3 → ℝ, q' ∈ Cube →
        dist (scaledJoinError g x y z r q) (scaledJoinError g x y z r q') ≤
          H*r^2*dist q q') := by
  obtain ⟨ρ,hρ,K,B,hA,hK,hB⟩ := affine_acceleration_bounds hΓ hzero
  let R₀ := max ‖z‖ (max ‖x‖ ‖y‖) + 1
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hz : ‖z‖ ≤ R₀ := (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  have hx : ‖x‖ ≤ R₀ := (le_max_of_le_right (le_max_left ..)).trans (le_add_of_nonneg_right zero_le_one)
  have hy : ‖y‖ ≤ R₀ := (le_max_of_le_right (le_max_right ..)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨L,C,h₀⟩ := eventually_chord_defect_le g hA hρ hK 2 hB hR₀
  let R := max R₀ ((L : ℝ)*R₀) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR₁ : R₀ ≤ R := (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  have hR₂ : (L : ℝ)*R₀ ≤ R := (le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨L',C',h₁⟩ := eventually_chord_defect_le g hA hρ hK 2 hB hR
  let H := (C' : ℝ)*(4+2*R+C')
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H, hH, ?_⟩
  filter_upwards [h₀,h₁,self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with r hr₀ hr₁ hr hr1
  have hrp : 0 < r := hr
  have ha₀ := scaled_pair_mem z x hrp.le hz hx
  have hb₀ := scaled_pair_mem z y hrp.le hz hy
  have ha : (r • z,r • x) ∈ closedBall (0 : E × E) (R*r) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hR₁ hrp.le) ha₀
  have hb : (r • z,r • y) ∈ closedBall (0 : E × E) (R*r) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hR₁ hrp.le) hb₀
  have hi (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖g.segment (r • z,r • x) t‖ ≤ R*r ∧ ‖g.segment (r • z,r • y) t‖ ≤ R*r :=
    ⟨((hr₀ _ ha₀).2.1 t ht).trans (by gcongr),
     ((hr₀ _ hb₀).2.1 t ht).trans (by gcongr)⟩
  have hd := twoJoin_lipschitz g (k := 2) hrp hr1.le hR C'.coe_nonneg ha hb hi
    (fun ab hab => (hr₁ ab hab).1) (fun ab hab => (hr₁ ab hab).2.2)
  have hl (q) (hq : q ∈ Cube) (q') (hq' : q' ∈ Cube) :
      dist (scaledJoinError g x y z r q) (scaledJoinError g x y z r q') ≤ H*r^2*dist q q' := by
    rw [scaledJoinError, scaledJoinError, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrp)]
    have hh := (hd q hq q' hq').2
    dsimp only [H]
    calc
      _ ≤ r⁻¹ * ((C' : ℝ)*(4+2*R+C')*r^(2+1)*dist q q') := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨?_, hl⟩
  have h0 : (0 : Fin 3 → ℝ) ∈ Cube := by simp [Cube]
  have he : scaledJoinError g x y z r 0 = 0 := by
    have hd0 := (hr₁ _ (scaled_pair_mem z z hrp.le (hz.trans hR₁) (hz.trans hR₁))).1
    simp [scaledJoinError, twoJoin, g.segment_zero (hr₁ _ ha).1,
      g.segment_zero (hr₁ _ hb).1, g.segment_zero hd0, affine]
  intro q hq
  have hh := hl q hq 0 h0
  rw [he, dist_zero_right] at hh
  exact hh.trans (by
    have hq' : dist q (0 : Fin 3 → ℝ) ≤ 1 := by
      rw [dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq.1 i)]; exact hq.2 i)
    exact mul_le_of_le_one_right (by positivity) hq')

#print axioms eventually_scaledJoinError_le
end KKM.AffineSecondStageThickness
