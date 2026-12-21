import InnamiRest

open Set Filter
open scoped Topology
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.HullInterpolation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1600000 in
/-- The logarithm with its first endpoint fixed has identity derivative on
    the diagonal, uniformly near the marked point. -/
theorem eventually_log_rest {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∀ᶠ y in 𝓝 p, HasStrictFDerivAt (pairLog g y) (ContinuousLinearMap.id ℝ E) y := by
  have hr := eventually_endpoint_rest g hV hq
  have hl : ContDiffAt ℝ 1 (fun z : E × E => pairLog g z.1 z.2) (p, p) :=
    contDiffAt_snd.comp _ (endpointInverse_contDiffAt g hV)
  have hd := eventually_pairLog_diagonal g
  have hi := eventually_pairLog_inverse g
  obtain ⟨U, hU, V, hV', huv⟩ := mem_nhds_prod_iff.mp hi
  have hld : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 (fun z : E × E => pairLog g z.1 z.2) (y, y) :=
    (continuousAt_id.prodMk continuousAt_id).tendsto.eventually (hl.eventually (by norm_num))
  filter_upwards [hr, hd, hU, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV'), hld]
    with y hyr hyd hyU hyV hyL
  have hs : HasStrictFDerivAt (fun q : E => (y, q)) (ContinuousLinearMap.inr ℝ E E) y := by
    convert (hasStrictFDerivAt_const y y).prodMk (hasStrictFDerivAt_id y) using 1
  have hlog : HasStrictFDerivAt (pairLog g y)
      ((fderiv ℝ (fun z : E × E => pairLog g z.1 z.2) (y, y)).comp
        (ContinuousLinearMap.inr ℝ E E)) y :=
    (hyL.hasStrictFDerivAt le_rfl).comp y hs
  have he : HasStrictFDerivAt (fun q => g.endpoint (y, pairLog g y q))
      ((ContinuousLinearMap.id ℝ E).comp
        ((fderiv ℝ (fun z : E × E => pairLog g z.1 z.2) (y, y)).comp
          (ContinuousLinearMap.inr ℝ E E))) y := by
    have hr' : HasStrictFDerivAt (fun v => g.endpoint (y, v))
        (ContinuousLinearMap.id ℝ E) (pairLog g y y) := by rw [hyd.1]; exact hyr
    exact hr'.comp y hlog
  have heq : (fun q => g.endpoint (y, pairLog g y q)) =ᶠ[𝓝 y] id := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hyV] with q hq'
    exact huv (show (y, q) ∈ U ×ˢ V from ⟨hyU, hq'⟩)
  have hD := (he.hasFDerivAt.congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_id y)
  have hD' : ((fderiv ℝ (fun z : E × E => pairLog g z.1 z.2) (y, y)).comp
      (ContinuousLinearMap.inr ℝ E E)) = ContinuousLinearMap.id ℝ E := by
    simpa using hD
  simpa only [hD'] using hlog

end Innami
