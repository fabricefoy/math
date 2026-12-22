import AffineSecondStageThicknessJoint
import AffineSecondStageThicknessTimes
import AffineSecondStageThicknessStage

noncomputable section
open Filter Set
open scoped Topology
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart CubicHullChordAsymptotic CubicHullHeightLimit
  QuarticFinslerThickness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Physical height in cubic units for the variable two-edge family. -/
def rawEdgeHeight {A : E × E → E} (g : ShortExponential A 0)
    (l : E →L[ℝ] ℝ) (x y z : E) (t : ℝ) (rw : ℝ × Plane) : ℝ :=
  cubicHeight l rw.1 (rw.1⁻¹ • edgeJoin g (rw.1 • x) (rw.1 • y) (rw.1 • z)
    (rw.2.1/(1-t)) (rw.2.2/t) t)

/-- Joint convergence at the centroid, with the horizontal coordinates
allowed to vary. This is the input for uniform height strips. -/
theorem rawEdgeHeight_limit {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0)
    (c : Coordinates E) (U V : ℝ) (x y z : E)
    (hx : c.height x = 0) (hy : c.height y = 0) (hz : c.height z = 0)
    {t : ℝ} (ht : t ∈ Ioo (1/3 : ℝ) (2/3)) :
    let W := z + (1/3 : ℝ) • (x-z) + (1/3 : ℝ) • (y-z)
    Tendsto (rawEdgeHeight g c.height x y z t)
      ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 centroidPlane)
      (𝓝 (edgeProfile c (fderiv ℝ Γ 0) U V x y z t + (V-U)*c.x W*c.y W)) := by
  let F := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 centroidPlane
  have hr : Tendsto (Prod.fst : ℝ × Plane → ℝ) F (𝓝[>] 0) := tendsto_fst
  have hw : Tendsto (Prod.snd : ℝ × Plane → Plane) F (𝓝 centroidPlane) := tendsto_snd
  have hs : Tendsto (fun v : ℝ × Plane => v.2.1/(1-t)) F (𝓝 ((1/3)/(1-t))) :=
    (((continuous_fst.tendsto _).comp hw).div_const _)
  have hu : Tendsto (fun v : ℝ × Plane => v.2.2/t) F (𝓝 ((1/3)/t)) :=
    (((continuous_snd.tendsto _).comp hw).div_const _)
  have hsEq : (1/3 : ℝ)/(1-t) = edgeFractionX t := by
    unfold edgeFractionX
    have : 1-t ≠ 0 := by linarith [ht.2]
    field_simp
  have huEq : (1/3 : ℝ)/t = edgeFractionY t := by
    unfold edgeFractionY
    have : t ≠ 0 := by linarith [ht.1]
    field_simp
  have hs' : ∀ᶠ v : ℝ × Plane in F, v.2.1/(1-t) ∈ Icc (0 : ℝ) 1 := by
    apply hs.eventually
    apply Icc_mem_nhds
    · have : 0 < 1-t := by linarith [ht.2]
      positivity
    · apply (div_lt_iff₀ (by linarith [ht.2] : 0 < 1-t)).2
      linarith [ht.2]
  have hu' : ∀ᶠ v : ℝ × Plane in F, v.2.2/t ∈ Icc (0 : ℝ) 1 := by
    apply hu.eventually
    apply Icc_mem_nhds
    · have : 0 < t := by linarith [ht.1]
      positivity
    · apply (div_lt_iff₀ (by linarith [ht.1] : 0 < t)).2
      linarith [ht.1]
  have ht' : ∀ᶠ _ in F, t ∈ Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall (fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h := (edgeJoin_joint_limits g hΓ hzero hRad c.height hr hs' hs hu' hu ht'
    tendsto_const_nhds x y z hx hy hz).2
  rw [hsEq, huEq] at h
  have he := edge_flat_centroid x y z (Ioo_subset_Icc_self ht)
  change Tendsto _ F _
  convert h using 1
  congr 1
  unfold edgeProfile
  dsimp only
  rw [he]
  ring

#print axioms rawEdgeHeight_limit
end KKM.AffineSecondStageThickness
