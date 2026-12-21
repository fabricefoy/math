import MovingAffineNormal
import MovingRadialVelocity

open Set Filter
open scoped Topology
namespace MovingRestDerivative
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.VariationalFlow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- The velocity derivative at rest is identity at every nearby base,
    obtained by comparing the rescaled segment with the ODE at time zero. -/
theorem eventually_endpoint_rest_derivative {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : m.domain ∈ 𝓝 p) :
    ∀ᶠ a in 𝓝 p, HasFDerivAt (fun v => g.endpoint (a,v))
      (ContinuousLinearMap.id ℝ E) 0 := by
  have hq (x v : E) (s : ℝ) : christoffelAcceleration m.Γ (x, s • v) =
      s^2 • christoffelAcceleration m.Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  obtain ⟨V, hVo, hV, D, _, hD⟩ := shortExponential_pair_gauss g hΓ hdom
  have hL : ∃ K, ∃ S ∈ 𝓝 (p,(0 : E)),
      LipschitzOnWith K (spray (christoffelAcceleration m.Γ)) S :=
    (((christoffel_spray_contDiffAt hΓ).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  have hres : ∀ᶠ z in 𝓝 (p,(0 : E)), ∀ t ∈ Icc (0 : ℝ) 1,
      g.endpoint (z.1,t • z.2) = (g.path z t).1 :=
    MovingRadialVelocity.eventually_rescale g hq hL
  have hnear : ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ V ∧ z ∈ g.source ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.endpoint (z.1,t • z.2) = (g.path z t).1 :=
    (show ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ V from hVo.mem_nhds hV).and
      ((show ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ g.source from g.source_open.mem_nhds g.rest_mem).and hres)
  have ha : ∀ᶠ a in 𝓝 p, (a,(0 : E)) ∈ V ∧
      ∀ᶠ v in 𝓝 (0 : E), (a,v) ∈ g.source ∧
        ∀ t ∈ Icc (0 : ℝ) 1, g.endpoint (a,t • v) = (g.path (a,v) t).1 := by
    have hc : Continuous (fun a : E => (a,(0 : E))) := continuous_id.prodMk continuous_const
    have hh := (hc.tendsto p).eventually (eventually_eventually_nhds.mpr hnear)
    filter_upwards [hh] with a ha
    have hv := (continuous_const.prodMk continuous_id : Continuous
      (fun v : E => (a,v))).tendsto 0
    exact ⟨(ha.self_of_nhds).1, (hv.eventually ha).mono fun v h => h.2⟩
  filter_upwards [ha] with a ha
  have hd := (hD (a,0) ha.1).1
  have heq : (D (a,0) : E → E) =ᶠ[𝓝 0] id := by
    filter_upwards [ha.2] with v hv
    have harg : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hd' : HasFDerivAt (fun v => g.endpoint (a,v)) (D (a,0)) ((0 : ℝ) • v) := by
      simpa using hd
    have h₁ := (hd'.comp_hasDerivAt 0 harg).hasDerivWithinAt (s := Icc 0 1)
    have h₂ := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 0
      (g.follows (a,v) hv.1 0 (by simp)))
    have h₂' : HasDerivWithinAt (fun t => (g.path (a,v) t).1) v (Icc 0 1) 0 := by
      simpa [Function.comp_def, spray, g.initial _ hv.1] using h₂
    have h₁' : HasDerivWithinAt (fun t => (g.path (a,v) t).1)
        (D (a,0) v) (Icc 0 1) 0 :=
      h₁.congr (fun t ht => (hv.2 t ht).symm) (by simpa using (hv.2 0 (by simp)).symm)
    have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 0 (by simp)
    exact (h₁'.derivWithin hu).symm.trans (h₂'.derivWithin hu)
  have hDid : D (a,0) = ContinuousLinearMap.id ℝ E :=
    ( (D (a,0)).hasFDerivAt.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id 0)
  simpa only [hDid] using hd

end MovingRestDerivative

#print axioms MovingRestDerivative.eventually_endpoint_rest_derivative
