import MovingVelocityVariation
import RegularHullContact

open Set Filter
open scoped Topology InnerProductSpace
namespace MovingNormalizedContact
open KKM.ManifoldLength KKM.ShortGeodesicChart

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- The squared-distance differential at the initial point, in an affine
    frame normalized there. The input velocity is the terminal velocity of
    the segment run from the center to the contact. -/
theorem first_variation_in_frame (A : MetricAtlas ι E M) (i : ι)
    (a b : E) (L : E ≃L[ℝ] E) (ν u : E) (r : ℝ)
    (hL : ∀ v w, (A.metric i).g a (L v) (L w) = ⟪v,w⟫_ℝ)
    (hu : u = (-r) • L ν)
    (hF : HasFDerivAt (fun w => dist ((A.chart i).symm b) ((A.chart i).symm w)^2)
      ((2 : ℝ) • (A.metric i).g a u) a) :
    HasFDerivAt
      (fun v => dist ((A.chart i).symm (a + L v)) ((A.chart i).symm b)^2)
      ((-2 * r) • innerSL ℝ ν) 0 := by
  have ha : HasFDerivAt (fun v : E => a + L v) (L : E →L[ℝ] E) 0 := by
    simpa using (L.hasFDerivAt (x := (0 : E))).const_add a
  have hF' : HasFDerivAt
      (fun w => dist ((A.chart i).symm b) ((A.chart i).symm w)^2)
      ((2 : ℝ) • (A.metric i).g a u) ((fun v : E => a + L v) 0) := by
    simpa using hF
  have h := hF'.comp 0 ha
  have he : (((2 : ℝ) • (A.metric i).g a u).comp (L : E →L[ℝ] E)) =
      (-2 * r) • innerSL ℝ ν := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, innerSL_apply]
    rw [hu, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change 2 * (-r * (A.metric i).g a (L ν) (L v)) = _
    rw [hL]
    ring
  rw [he] at h
  simpa only [Function.comp_def, dist_comm] using h

end MovingNormalizedContact

#print axioms MovingNormalizedContact.first_variation_in_frame
