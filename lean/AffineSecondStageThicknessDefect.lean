import SprayChordDefectBounds
import AffineSecondStageThicknessBox

open Set Metric Filter
open scoped Topology NNReal

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart SprayChordDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : E × E → E}

/-- The defect in unit-scale coordinates, including its value at coincident endpoints. -/
noncomputable def scaledDefect (g : ShortExponential A 0) (r : ℝ) (ab : E × E) (t : ℝ) : E :=
  r⁻¹ • defect g (r • ab) t

/-- Normalizing the physical chord estimate yields a vanishing Lipschitz
constant on a fixed endpoint ball. -/
theorem eventually_scaledDefect_le (g : ShortExponential A 0) (hA : A 0 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {K B : ℝ≥0}
    (hK : LipschitzOnWith K (spray A) (ball 0 ρ)) (k : ℕ)
    (hB : ∀ s ∈ Ioc 0 ρ, LipschitzOnWith (B * (Real.toNNReal s)^k) A (closedBall 0 s))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ ab ∈ closedBall (0 : E × E) R, ∀ cd ∈ closedBall (0 : E × E) R,
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
          dist (scaledDefect g r ab t) (scaledDefect g r cd u) ≤
            C * r^k * (dist ab cd + dist t u) := by
  obtain ⟨L,C,h⟩ := eventually_chord_defect_le g hA hρ hK k hB hR
  refine ⟨C, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  have hb (ab : E × E) (hab : ab ∈ closedBall 0 R) : r • ab ∈ closedBall 0 (R*r) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    have : ‖ab‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hab
    nlinarith
  intro ab hab cd hcd t ht u hu
  have hh := (hr (r • ab) (hb ab hab)).2.2 (r • cd) (hb cd hcd) t ht u hu
  have hd : dist (r • ab) (r • cd) = r * dist ab cd := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← dist_eq_norm]
  have hd' : dist (scaledDefect g r ab t) (scaledDefect g r cd u) =
      r⁻¹ * dist (defect g (r • ab) t) (defect g (r • cd) u) := by
    rw [scaledDefect, scaledDefect, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← dist_eq_norm]
  rw [hd] at hh
  rw [hd']
  calc
    _ ≤ r⁻¹ * (C * (r^k * (r * dist ab cd) + r^(k+1) * dist t u)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)
    _ = _ := by rw [pow_succ]; field_simp; ring

#print axioms eventually_scaledDefect_le
end KKM.AffineSecondStageThickness
