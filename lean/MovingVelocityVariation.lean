import MovingRadialVelocity

open Set Filter
open scoped Topology
namespace MovingVelocityVariation
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.VariationalFlow KKM.ShortSegmentMinimization KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 4000000 in
/-- Jointly short endpoints: the differential at the second endpoint is
    the metric dual of the terminal velocity of the minimizing segment. -/
theorem eventually_distance_derivative_velocity (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) :
    ∀ᶠ ab in 𝓝 (p,p),
      HasFDerivAt (fun w => dist ((A.chart i).symm ab.1) ((A.chart i).symm w)^2)
        ((2 : ℝ) • (A.metric i).g ab.2
          (g.path (g.endpointChart.symm ab) 1).2) ab.2 := by
  let m := A.metric i
  have hdom : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hp' : p ∈ m.domain := A.domain i ▸ hp
  obtain ⟨V, hVo, hV₀, D, _, hD⟩ := shortExponential_pair_gauss g hΓ (hdom.mem_nhds hp')
  have hq (x v : E) (s : ℝ) : christoffelAcceleration m.Γ (x, s • v) =
      s^2 • christoffelAcceleration m.Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hres := MovingRadialVelocity.eventually_rescale g hq
    (((christoffel_spray_contDiffAt hΓ).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hv : ∀ᶠ ab in 𝓝 (p,p), g.endpointChart.symm ab ∈ V ∧
      g.endpointChart.symm ab ∈ g.source ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g.endpoint ((g.endpointChart.symm ab).1,
        t • (g.endpointChart.symm ab).2) = (g.path (g.endpointChart.symm ab) t).1) := by
    have h : ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ V ∧ z ∈ g.source ∧
        (∀ t ∈ Icc (0 : ℝ) 1, g.endpoint (z.1, t • z.2) = (g.path z t).1) :=
      (show ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ V from hVo.mem_nhds hV₀).and
        ((show ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source from
          g.source_open.mem_nhds g.rest_mem).and hres)
    exact hi.tendsto.eventually (hz₀.symm ▸ h)
  have hInv := (KKM.HullInterpolation.endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)).eventually
    (by norm_num)
  have he := MovingPairEnergy.eventually_pair_distance_sq A i g hΓ hp hn
  have htgt : ∀ᶠ ab : E × E in 𝓝 (p,p), ab.1 ∈ (A.chart i).target :=
    (continuous_fst.tendsto (p,p)).eventually ((A.chart i).open_target.mem_nhds hp)
  filter_upwards [hv, hInv, he, g.endpointChart.open_target.mem_nhds
    g.endpointChart_base_mem, eventually_eventually_nhds.mpr he, htgt] with ab hV hI _ hT he' htg
  let z := g.endpointChart.symm ab
  have hz : z.1 = ab.1 := g.inverse_initial_position hT
  have hzy : g.endpoint z = ab.2 := congrArg Prod.snd (g.endpointChart.right_inv hT)
  obtain ⟨hD', hgauss⟩ := hD z hV.1
  have hvel := shortExponential_endpoint_radial g
    (show (z.1,z.2) ∈ g.source from hV.2.1) hD' hV.2.2
  have hlog : HasFDerivAt (pairLog g ab.1)
      (fderiv ℝ (pairLog g ab.1) ab.2) ab.2 := by
    have hc : ContDiffAt ℝ 1 (pairLog g ab.1) ab.2 :=
      contDiffAt_snd.comp _ (hI.comp _ (contDiffAt_const.prodMk contDiffAt_id))
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  let L := fderiv ℝ (pairLog g ab.1) ab.2
  have hcomp := hD'.comp ab.2 hlog
  have hid : (fun q : E => q) =ᶠ[𝓝 ab.2]
      (fun v => g.endpoint (z.1, v)) ∘ pairLog g ab.1 := by
    have ht := (continuous_const.prodMk continuous_id : Continuous
      (fun q : E => (ab.1,q))).continuousAt.tendsto.eventually
      (g.endpointChart.open_target.mem_nhds hT)
    filter_upwards [ht] with q hq'
    have hh := congrArg Prod.snd (g.endpointChart.right_inv hq')
    change g.endpoint (g.endpointChart.symm (ab.1,q)) = q at hh
    have hpz : (z.1, pairLog g ab.1 q) = g.endpointChart.symm (ab.1,q) := by
      apply Prod.ext
      · rw [hz, g.inverse_initial_position hq']
      · rfl
    change q = g.endpoint (z.1, pairLog g ab.1 q)
    rw [hpz]
    exact hh.symm
  have hright (w : E) : D z (L w) = w :=
    congrArg (fun K : E →L[ℝ] E => K w)
      ((hcomp.congr_of_eventuallyEq hid).unique (hasFDerivAt_id ab.2))
  have hG (w : E) : m.g ab.2 (D z z.2) w = m.g ab.1 z.2 (L w) := by
    have hh := hgauss (L w)
    rw [hzy, hright, hz] at hh
    exact hh
  have heD := ((m.g ab.1).hasFDerivAt.comp ab.2 hlog).clm_apply hlog
  have heD' : HasFDerivAt
      (fun w => m.g ab.1 (pairLog g ab.1 w) (pairLog g ab.1 w))
      ((2 : ℝ) • m.g ab.2 (D z z.2)) ab.2 := by
    convert heD using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    have hez : pairLog g ab.1 ab.2 = z.2 := by
      simp only [pairLog, z]
    have hx : ab.1 ∈ m.domain := by
      rw [← hz]
      exact A.domain i ▸ (show z.1 ∈ (A.chart i).target from hz.symm ▸ htg)
    rw [hez, hG w, m.symmetric ab.1 hx]
    ring
  have heq : (fun w => dist ((A.chart i).symm ab.1) ((A.chart i).symm w)^2) =ᶠ[𝓝 ab.2]
      (fun w => m.g ab.1 (pairLog g ab.1 w) (pairLog g ab.1 w)) := by
    have ht := (continuous_const.prodMk continuous_id : Continuous
      (fun q : E => (ab.1,q))).continuousAt.tendsto.eventually he'
    filter_upwards [ht] with q hq'
    simpa only [hd] using hq'
  have hv' : (g.path (g.endpointChart.symm ab) 1).2 = D z z.2 := hvel.symm
  rw [hv']
  exact heD'.congr_of_eventuallyEq heq

end MovingVelocityVariation

#print axioms MovingVelocityVariation.eventually_distance_derivative_velocity
