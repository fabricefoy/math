import AffineSecondStageThicknessHorizontalControl
import AffineSecondStageThicknessHeight
import AffineSecondStageThicknessStrips

noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart QuarticFinslerThickness SprayChordDefect CubicHullHeightLimit
  CubicHullChordAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem continuousOn_edgeTimes {l h : ℝ} (hl : 0 < l) (hh : h < 1) :
    ContinuousOn (fun v : Plane × ℝ => edgeTimes v.1 v.2) (univ ×ˢ Icc l h) := by
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · change ContinuousOn (fun v : Plane × ℝ => v.1.1 / (1-v.2)) _
    exact (continuous_fst.fst.continuousOn).div
      ((continuous_const.sub continuous_snd).continuousOn) (by
        intro v hv; exact ne_of_gt (by linarith [hv.2.2]))
  · change ContinuousOn (fun v : Plane × ℝ => v.1.2 / v.2) _
    exact continuous_fst.snd.continuousOn.div continuous_snd.continuousOn (by
      intro v hv; exact ne_of_gt (hl.trans_le hv.2.1))
  · change ContinuousOn (fun v : Plane × ℝ => v.2) _
    exact continuous_snd.continuousOn

/-- Continuity of the true join on the whole time cube, including its faces. -/
theorem eventually_twoJoin_continuousOn [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) (x y z : E) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ContinuousOn (twoJoin g.segment (r • z,r • x) (r • z,r • y)) Cube := by
  obtain ⟨H,hH,h⟩ := eventually_scaledJoinError_le g hΓ hzero x y z
  filter_upwards [h,self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  have he : LipschitzOnWith (Real.toNNReal (H*r^2)) (scaledJoinError g x y z r) Cube := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq q' hq'
    simpa only [Real.coe_toNNReal _ (mul_nonneg hH (sq_nonneg _))] using hr.2 q hq q' hq'
  have hf : Continuous (twoJoin affine (r • z,r • x) (r • z,r • y)) := by
    unfold twoJoin affine
    fun_prop
  have hs : ContinuousOn (fun q => r • scaledJoinError g x y z r q +
      twoJoin affine (r • z,r • x) (r • z,r • y) q) Cube :=
    (continuousOn_const.smul he.continuousOn).add hf.continuousOn
  apply hs.congr
  intro q hq
  dsimp only [scaledJoinError]
  rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  abel

/-- Horizontal and cubic vertical coordinates of an actual join. -/
def normalizedProjection (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ) (z : E)
    (r : ℝ) (X : E) : Plane × ℝ :=
  (r⁻¹ • p X - p z, cubicHeight l r (r⁻¹ • X))

def normalizedFamily {A : E × E → E} (g : ShortExponential A 0)
    (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ) (x y z : E) (r : ℝ)
    (v : Plane × ℝ) : Plane × ℝ :=
  normalizedProjection p l z r (edgeJoin g (r • x) (r • y) (r • z)
    (v.1.1/(1-v.2)) (v.1.2/v.2) v.2)

theorem normalizedFamily_horizontal {A : E × E → E} (g : ShortExponential A 0)
    (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ) (x y z : E)
    (hx : p (x-z) = (1,0)) (hy : p (y-z) = (0,1))
    {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) (ht' : 1-t ≠ 0) (w : Plane) :
    (normalizedFamily g p l x y z r (w,t)).1 - w =
      p (scaledJoinError g x y z r (edgeTimes w t)) := by
  have h := horizontal_error_eq g p x y z hx hy w ht ht' hr
  dsimp only [normalizedFamily, normalizedProjection]
  rw [← h]
  abel

theorem eventually_normalizedFamily_continuousOn [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ) (x y z : E)
    {lo hi : ℝ} (hl : 1/3 < lo) (hh : hi < 2/3) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ t ∈ Icc lo hi, ∀ w ∈ closedBall centroidPlane ρ, edgeTimes w t ∈ Cube) →
      ContinuousOn (normalizedFamily g p l x y z r) (closedBall centroidPlane ρ ×ˢ Icc lo hi) := by
  filter_upwards [eventually_twoJoin_continuousOn g hΓ hzero x y z] with r hr ρ hρ hmem
  have ht := (continuousOn_edgeTimes (by linarith : 0 < lo) (by linarith : hi < 1)).mono
    (show closedBall centroidPlane ρ ×ˢ Icc lo hi ⊆ univ ×ˢ Icc lo hi from
      fun _ hv => ⟨mem_univ _, hv.2⟩)
  have ha := hr.comp ht (fun v hv => hmem v.2 hv.2 v.1 hv.1)
  have hn : ContinuousOn (fun v : Plane × ℝ => r⁻¹ •
      twoJoin g.segment (r • z,r • x) (r • z,r • y) (edgeTimes v.1 v.2))
      (closedBall centroidPlane ρ ×ˢ Icc lo hi) := continuousOn_const.smul ha
  have hp := (p.continuous.comp_continuousOn hn).sub (continuousOn_const (c := p z))
  have hl' : ContinuousOn (fun v : Plane × ℝ => (r^2)⁻¹ *
      l (r⁻¹ • twoJoin g.segment (r • z,r • x) (r • z,r • y) (edgeTimes v.1 v.2)))
      (closedBall centroidPlane ρ ×ˢ Icc lo hi) := continuousOn_const.mul
        (l.continuous.comp_continuousOn hn)
  have hf : ContinuousOn (fun v : Plane × ℝ =>
      (p (r⁻¹ • twoJoin g.segment (r • z,r • x) (r • z,r • y) (edgeTimes v.1 v.2)) - p z,
       (r^2)⁻¹ * l (r⁻¹ • twoJoin g.segment (r • z,r • x) (r • z,r • y) (edgeTimes v.1 v.2))))
      (closedBall centroidPlane ρ ×ˢ Icc lo hi) := hp.prodMk hl'
  apply hf.congr
  intro v hv
  simp [normalizedFamily, normalizedProjection, cubicHeight, twoJoin, edgeTimes, edgeJoin]

#print axioms eventually_twoJoin_continuousOn
#print axioms normalizedFamily_horizontal
#print axioms eventually_normalizedFamily_continuousOn
end KKM.AffineSecondStageThickness
