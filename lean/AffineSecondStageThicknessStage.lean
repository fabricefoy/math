import AffineSecondStageThicknessProfile
import AffineSecondStageThicknessContent

/-! Uniform localization of the actual two-edge family. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart ShortHullTrapping AffineHullTrapping HullStageDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- All the flat joins have the same centroid, independently of join time. -/
theorem edge_flat_centroid (x y z : E) {t : ℝ}
    (ht : t ∈ Icc (1/3 : ℝ) (2/3)) :
    let P := z + edgeFractionX t • (x-z)
    let Q := z + edgeFractionY t • (y-z)
    P + t • (Q-P) = z + (1/3 : ℝ) • (x-z) + (1/3 : ℝ) • (y-z) := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht1 : 1-t ≠ 0 := by linarith [ht.2]
  have hx : (1-t) * edgeFractionX t = 1/3 := by
    unfold edgeFractionX
    field_simp
    ring
  have hy : t * edgeFractionY t = 1/3 := by
    unfold edgeFractionY
    field_simp
    ring
  dsimp only
  calc
    _ = z + ((1-t) * edgeFractionX t) • (x-z) +
        (t * edgeFractionY t) • (y-z) := by module
    _ = _ := by rw [hx, hy]

/-- One trap works for the entire scaled family, including both edges and
all join times. The stage uses the actual short segment, not flat chords. -/
theorem eventually_edgeJoin_mem_stage [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContinuousAt Γ 0) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) (x y z : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s u t : ℝ, s ∈ Icc 0 1 → u ∈ Icc 0 1 → t ∈ Icc 0 1 →
      edgeJoin g (r • x) (r • y) (r • z) s u t ∈
        stage (neighborhoodInterp g U) {r • x, r • y, r • z} 2 := by
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨R, hR, htrap⟩ := exists_coordinateBalls_trapping e g hΓ
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  let d := min R (ε/2)
  have hd : 0 < d := lt_min hR (half_pos hε)
  let B := coordinateBall e (0 : E) d
  have hBU : B ⊆ U := by
    intro v hv
    have hv' : v ∈ closedBall (0 : E) d := hv
    exact hεU (closedBall_subset_ball (lt_of_le_of_lt (min_le_right ..) (by linarith)) hv')
  have hB : CommonTrap g g B := by
    intro ab ha hb
    obtain ⟨hab, hh⟩ := htrap d (min_le_left ..) ab ha hb
    exact ⟨hab, hab, fun t ht => ⟨hh t ht, rfl⟩⟩
  have hv (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, r • v ∈ B := by
    have hc : ContinuousAt (fun r : ℝ => r • v) 0 := continuousAt_id.smul continuousAt_const
    have hm : closedBall (0 : E) d ∈ 𝓝 ((fun r : ℝ => r • v) 0) := by
      simpa using (closedBall_mem_nhds (0 : E) hd)
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually hm
  filter_upwards [hv x, hv y, hv z] with r hx hy hz s u t hs hu ht
  exact edgeJoin_mem_stage g hB hBU hx hy hz hs hu ht

end KKM.AffineSecondStageThickness
