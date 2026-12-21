import MovingRestDerivative
import ShortSegmentMinimization

open Set Filter
open scoped Topology
namespace MovingLogDerivative
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.VariationalFlow KKM.GaussLemma

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- The inverse velocity at the diagonal has identity derivative at every
    sufficiently close base point. -/
theorem eventually_log_rest_derivative {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : m.domain ∈ 𝓝 p) :
    ∀ᶠ a in 𝓝 p, HasFDerivAt (pairLog g a) (ContinuousLinearMap.id ℝ E) a := by
  have hd := MovingRestDerivative.eventually_endpoint_rest_derivative g hΓ hdom
  have hi := (KKM.HullInterpolation.endpointInverse_contDiffAt g
    (christoffel_spray_contDiffAt hΓ)).eventually (by norm_num)
  have hr : ∀ᶠ a in 𝓝 p, (a,a) ∈ g.endpointChart.target ∧
      (a,(0 : E)) ∈ g.endpointChart.source ∩ g.source ∧
      ContDiffAt ℝ 1 g.endpointChart.symm (a,a) := by
    have hc : Continuous (fun a : E => (a,a)) := continuous_id.prodMk continuous_id
    have hc' : Continuous (fun a : E => (a,(0 : E))) := continuous_id.prodMk continuous_const
    exact ((hc.tendsto p).eventually
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).and
      (((hc'.tendsto p).eventually
        (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
          (g.source_open.mem_nhds g.rest_mem))).and ((hc.tendsto p).eventually hi))
  filter_upwards [hd, hr] with a he ha
  obtain ⟨ht, hs, hsm⟩ := ha
  have hdiag : (a,a) ∈ g.segmentDomain := ⟨⟨ht, by
    have hh : g.endpointChart.symm (a,a) = (a,0) := by
      have hstat : g.endpoint (a,0) = a := by
        rw [ShortExponential.endpoint, g.stationary a hs.2 1 (by simp)]
      have hpair : g.endpointChart (a,0) = (a,a) := by
        rw [g.endpointChart_apply, hstat]
      rw [← hpair, g.endpointChart.left_inv hs.1]
    change g.endpointChart.symm (a,a) ∈ g.source
    rw [hh]; exact hs.2⟩, hs⟩
  have hz := pairLog_self g hdiag
  have hl : HasFDerivAt (pairLog g a) (fderiv ℝ (pairLog g a) a) a := by
    have hc : ContDiffAt ℝ 1 (pairLog g a) a :=
      contDiffAt_snd.comp _ (hsm.comp _ (contDiffAt_const.prodMk contDiffAt_id))
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  have he' : HasFDerivAt (fun v => g.endpoint (a,v)) (ContinuousLinearMap.id ℝ E)
      (pairLog g a a) := hz.symm ▸ he
  have hcomp := he'.comp a hl
  have heq : (fun x : E => g.endpoint (a, pairLog g a x)) =ᶠ[𝓝 a] id := by
    have hc : Continuous (fun x : E => (a,x)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto a).eventually (g.endpointChart.open_target.mem_nhds ht)] with x hx
    have hh := congrArg Prod.snd (g.endpointChart.right_inv hx)
    change g.endpoint (g.endpointChart.symm (a,x)) = x at hh
    have hpz : (a, pairLog g a x) = g.endpointChart.symm (a,x) :=
      Prod.ext (g.inverse_initial_position hx).symm rfl
    change g.endpoint (a, pairLog g a x) = x
    rw [hpz]
    exact hh
  have hid : fderiv ℝ (pairLog g a) a = ContinuousLinearMap.id ℝ E := by
    have h := (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id a)
    simpa using h
  rwa [hid] at hl

end MovingLogDerivative

#print axioms MovingLogDerivative.eventually_log_rest_derivative
