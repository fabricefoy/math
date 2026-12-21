import MovingAffineArcs
import MovingFrameVariation

open Set Filter
open scoped Topology
namespace MovingAffineNormal
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization MovingAffineArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def frameExp {A : E × E → E} {p : E} (g : ShortExponential A p)
    (L : E ≃L[ℝ] E) (a v : E) : E :=
  L.symm (g.endpoint (a, L v) - a)

theorem frameLog_continuousAt {A : E × E → E} {p : E} (g : ShortExponential A p)
    (L : E ≃L[ℝ] E) (a v w : E)
    (ht : (a + L v, a + L w) ∈ g.endpointChart.target) :
    ContinuousAt (fun z => frameLog g L a z w) v := by
  have h := (g.endpointChart.continuousOn_symm _ ht).continuousAt
    (g.endpointChart.open_target.mem_nhds ht)
  have hh : ContinuousAt (fun z : E => (a + L z, a + L w)) v :=
    ((continuous_const.add L.continuous).prodMk continuous_const).continuousAt
  have hh' : ContinuousAt (fun z : E => g.endpointChart.symm (a + L z, a + L w)) v :=
    h.comp_of_eq hh rfl
  simpa only [frameLog, pairLog, Function.comp_def] using
    L.symm.continuous.continuousAt.comp (continuous_snd.continuousAt.comp hh')

/-- Radial membership follows from the same short segment and its affine
    rescaling, without a second choice of geodesic. -/
theorem frame_radial {A : E × E → E} {p : E} (g : ShortExponential A p)
    (L : E ≃L[ℝ] E) (a : E) {S : Set E} {w : E}
    (hres : ∀ t ∈ Icc (0 : ℝ) 1,
      g.endpoint (a, t • pairLog g a (a + L w)) =
        (g.path (g.endpointChart.symm (a, a + L w)) t).1)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1,
      (g.path (g.endpointChart.symm (a, a + L w)) t).1 ∈
        (fun z => a + L z) '' S)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    frameExp g L a (t • frameLog g L a 0 w) ∈ S := by
  obtain ⟨z, hz, he⟩ := hstay t ht
  have he' : g.endpoint (a, t • pairLog g a (a + L w)) = a + L z :=
    (hres t ht).trans he.symm
  simp only [frameExp, frameLog, map_zero, add_zero, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [he', add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  exact hz

end MovingAffineNormal

#print axioms MovingAffineNormal.frameLog_continuousAt
#print axioms MovingAffineNormal.frame_radial
