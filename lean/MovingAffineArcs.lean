import MovingGeodesicArcs
import ShortSegmentMinimization

open Set Filter
open scoped Topology
namespace MovingAffineArcs
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.TangentChord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def frameLog {A : E × E → E} {p : E} (g : ShortExponential A p)
    (L : E ≃L[ℝ] E) (a v w : E) : E :=
  L.symm (pairLog g (a + L v) (a + L w))

/-- In the affine frame, each supplied short segment is an arc realizing
    the actual initial logarithm. -/
theorem frameLog_mem_arc {A : E × E → E} {p : E} (g : ShortExponential A p)
    (L : E ≃L[ℝ] E) (a v w : E) (S : Set E)
    (hsrc : g.endpointChart.symm (a + L v, a + L w) ∈ g.source)
    (hinit : (g.endpointChart.symm (a + L v, a + L w)).1 = a + L v)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1,
      (g.path (g.endpointChart.symm (a + L v, a + L w)) t).1 ∈
        (fun z => a + L z) '' S) :
    frameLog g L a v w ∈ arcVelocities S v := by
  let z := g.endpointChart.symm (a + L v, a + L w)
  let γ := fun t => L.symm ((g.path z t).1 - a)
  have h0 : γ 0 = v := by
    dsimp [γ]
    rw [g.initial _ hsrc, hinit]
    simp
  have hd : HasDerivWithinAt γ (frameLog g L a v w) (Icc 0 1) 0 := by
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 0
      (g.follows z hsrc 0 (by simp))
    have h' := L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt 0
      (h.sub_const a)
    simpa [γ, z, frameLog, pairLog, Function.comp_def, spray, g.initial _ hsrc] using h'
  have hm : MapsTo γ (Icc 0 1) S := by
    intro t ht
    obtain ⟨u, hu, he⟩ := hstay t ht
    change L.symm ((g.path z t).1 - a) ∈ S
    rw [← he]
    simpa using hu
  simpa only [h0] using MovingGeodesicArcs.velocity_mem_arc hd hm

end MovingAffineArcs

#print axioms MovingAffineArcs.frameLog_mem_arc
