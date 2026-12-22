import AffineSecondStageThicknessBoxAssembly
import AffineSecondStageThicknessPhysicalBox
import AffineSecondStageThicknessFrame
import AffineSecondStageThicknessProfile

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart CubicHullHeightLimit CubicHullChordAsymptotic
  CoordinateCurvature AffineHullTrapping HullStageDescent

/-- The actual affine second stage has positive three-dimensional Hausdorff
content of order at least r⁵. No projected box or inversion is assumed. -/
theorem affine_second_stage_content_lower {E : Type*} [NormedAddCommGroup E]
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
    (hcurv : c.height (riemann Γ 0 a b a) ≠ 0 ∨ c.height (riemann Γ 0 a b b) ≠ 0)
    {D : Set E} (hD : D ∈ 𝓝 (0 : E)) :
    ∃ k > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (k*r^5) ≤
      SprayContent3.content (stage (neighborhoodInterp g D) {0,r • a,r • b} 2) := by
  obtain ⟨x,y,z,hxyz,s,hs,t,ht,δ,hδ,hd⟩ := exists_interior_edge_height_gap g c hΓ
    hzero hSym hRad a b hxa hya hxb hyb hna hnb hha hhb hplane hcurv
  have hz' (w : E) (hw : w ∈ ({x,y,z} : Set E)) : c.height w = 0 := by
    rw [hxyz] at hw
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hw :
      w = 0 ∨ w = a ∨ w = b) with rfl | rfl | rfl
    · exact map_zero _
    · exact hha
    · exact hhb
  have hx := hz' x (by simp)
  have hy := hz' y (by simp)
  have hz := hz' z (by simp)
  have hR := differentiated_radial_identity (hΓ.differentiableAt (by norm_num)) hzero hRad
  let U := c.height (riemann Γ 0 a b a) / 3
  let V := c.height (riemann Γ 0 a b b) / 3
  have hlim := ((edgeProfile_limits g hΓ hzero hR c U V x y z hx hy hz
      (Ioo_subset_Icc_self hs)).sub
    (edgeProfile_limits g hΓ hzero hR c U V x y z hx hy hz (Ioo_subset_Icc_self ht))).abs
  have hle : δ ≤ |edgeProfile c (fderiv ℝ Γ 0) U V x y z s -
      edgeProfile c (fderiv ℝ Γ 0) U V x y z t| := ge_of_tendsto hlim hd
  have hne : edgeProfile c (fderiv ℝ Γ 0) U V x y z s ≠
      edgeProfile c (fderiv ℝ Γ 0) U V x y z t := by
    intro he
    rw [he, sub_self, abs_zero] at hle
    linarith
  obtain ⟨p,hpx,hpy⟩ := exists_edge_projection c a b x y z hxa hya hxb hyb hxyz
  have hset (r : ℝ) : ({r • x,r • y,r • z} : Set E) = {0,r • a,r • b} := by
    have h := congrArg (fun S : Set E => (fun w => r • w) '' S) hxyz
    simpa only [image_insert_eq, image_singleton, smul_zero] using h
  have hgo (v w : ℝ) (hv : v ∈ Ioo (1/3 : ℝ) (2/3))
      (hw : w ∈ Ioo (1/3 : ℝ) (2/3)) (hvw : v ≤ w)
      (hne' : edgeProfile c (fderiv ℝ Γ 0) U V x y z v ≠
        edgeProfile c (fderiv ℝ Γ 0) U V x y z w) :
      ∃ k > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (k*r^5) ≤
        SprayContent3.content (stage (neighborhoodInterp g D) {0,r • a,r • b} 2) := by
    let W := z + (1/3 : ℝ) • (x-z) + (1/3 : ℝ) • (y-z)
    have hf := rawEdgeHeight_limit g hΓ hzero hR c U V x y z hx hy hz hv
    have hg := rawEdgeHeight_limit g hΓ hzero hR c U V x y z hx hy hz hw
    have hneq : edgeProfile c (fderiv ℝ Γ 0) U V x y z v + (V-U)*c.x W*c.y W ≠
        edgeProfile c (fderiv ℝ Γ 0) U V x y z w + (V-U)*c.x W*c.y W :=
      fun he => hne' (add_right_cancel he)
    obtain ⟨R,hR',d,u,hdu,hpr⟩ := eventually_normalized_stage_prism g hΓ hzero p c.height
      x y z hpx hpy hv hw hvw hneq hf hg hD
    obtain ⟨k,hk,hk'⟩ := content_lower_of_normalized_prisms p c.height z hR' hdu hpr
    exact ⟨k,hk,hk'.mono (fun r hr => by simpa only [hset] using hr)⟩
  rcases le_total s t with hst | hts
  · exact hgo s t hs ht hst hne
  · exact hgo t s ht hs hts hne.symm

#print axioms affine_second_stage_content_lower
end KKM.AffineSecondStageThickness
