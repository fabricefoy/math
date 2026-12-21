import MovingActualFrameContact
import MovingGatedFrame

open Set Filter
open scoped Topology
namespace MovingFrameDerivatives
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization MovingAffineArcs MovingAffineNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Conjugating the endpoint and logarithm by the normalized affine frame
    preserves their identity derivatives at the origin. -/
theorem origin_derivatives {A : E × E → E} {p : E} (g : ShortExponential A p)
    (L : E ≃L[ℝ] E) (a : E)
    (he : HasFDerivAt (fun v => g.endpoint (a,v)) (ContinuousLinearMap.id ℝ E) 0)
    (hl : HasFDerivAt (pairLog g a) (ContinuousLinearMap.id ℝ E) a) :
    HasFDerivAt (frameExp g L a) (ContinuousLinearMap.id ℝ E) 0 ∧
      HasFDerivAt (frameLog g L a 0) (ContinuousLinearMap.id ℝ E) 0 := by
  have he' : HasFDerivAt (fun v => g.endpoint (a,v)) (ContinuousLinearMap.id ℝ E) (L 0) := by
    simpa using he
  have hl' : HasFDerivAt (pairLog g a) (ContinuousLinearMap.id ℝ E) (a + L 0) := by
    simpa using hl
  have hL : HasFDerivAt (fun v : E => a + L v) (L : E →L[ℝ] E) 0 := by
    simpa using L.toContinuousLinearMap.hasFDerivAt.const_add a
  constructor
  · have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp 0
      ((he'.comp 0 L.toContinuousLinearMap.hasFDerivAt).sub_const a)
    have hc : (L.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ E).comp L.toContinuousLinearMap)) =
        ContinuousLinearMap.id ℝ E := by ext x; simp
    rw [hc] at h
    exact h
  · have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp 0
      (hl'.comp 0 hL)
    have hc : (L.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ E).comp L.toContinuousLinearMap)) =
        ContinuousLinearMap.id ℝ E := by ext x; simp
    rw [hc] at h
    change HasFDerivAt (fun x => L.symm (pairLog g (a + L 0) (a + L x))) _ 0
    simp only [map_zero, add_zero]
    exact h

end MovingFrameDerivatives

#print axioms MovingFrameDerivatives.origin_derivatives
