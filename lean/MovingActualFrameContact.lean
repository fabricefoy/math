import MovingReverseSegment

open Set Filter
open scoped Topology InnerProductSpace
namespace MovingActualFrameContact
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 4000000 in
/-- The inward unit vector in an actual normalized affine frame, and the
    squared-distance differential there. Both use the same short chord. -/
theorem eventually_actual_frame (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ L : E ≃L[ℝ] E,
      (∀ v w, (A.metric i).g ab.1 (L v) (L w) = ⟪v,w⟫_ℝ) →
      0 < dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2) →
      ∃ ν : E, ‖ν‖ = 1 ∧
        (g.path (g.endpointChart.symm ab) 0).2 =
          dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2) • L ν ∧
        HasFDerivAt
          (fun v => dist ((A.chart i).symm (ab.1 + L v)) ((A.chart i).symm ab.2)^2)
          ((-2 * dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2)) • innerSL ℝ ν) 0 := by
  have hq (x v : E) (s : ℝ) : christoffelAcceleration (A.metric i).Γ (x, s • v) =
      s^2 • christoffelAcceleration (A.metric i).Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hrev := MovingReverseSegment.eventually_reverse_velocity g hq
    (((KKM.VariationalFlow.christoffel_spray_contDiffAt hΓ).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hs : ∀ᶠ ab in 𝓝 (p,p), g.endpointChart.symm ab ∈ g.source :=
    hi.tendsto.eventually (hz₀.symm ▸ g.source_open.mem_nhds g.rest_mem)
  have hswap : Continuous (fun ab : E × E => (ab.2,ab.1)) :=
    continuous_snd.prodMk continuous_fst
  have hf := MovingVelocityVariation.eventually_distance_derivative_velocity A i g hΓ hp hn hd
  have hf' : ∀ᶠ ab : E × E in 𝓝 (p,p),
      HasFDerivAt (fun w => dist ((A.chart i).symm ab.2) ((A.chart i).symm w)^2)
        ((2 : ℝ) • (A.metric i).g ab.1 (g.path (g.endpointChart.symm (ab.2,ab.1)) 1).2) ab.1 :=
    (hswap.tendsto (p,p)).eventually hf
  filter_upwards [hrev, hs, hf',
    MovingPairEnergy.eventually_pair_distance_sq A i g hΓ hp hn] with ab hrv hsrc hF hlen
  intro L hL hr
  let r := dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2)
  let v := L.symm (pairLog g ab.1 ab.2)
  let ν := r⁻¹ • v
  have hvs : L v = pairLog g ab.1 ab.2 := L.apply_symm_apply _
  have hv2 : ‖v‖^2 = r^2 := by
    rw [← real_inner_self_eq_norm_sq, ← hL v v, hvs]
    rw [← hlen, ← hd]
  have hv : ‖v‖ = r := by
    have hr' : 0 < r := hr
    nlinarith only [hv2, norm_nonneg v, hr']
  have hnu : ‖ν‖ = 1 := by
    have hr' : 0 < r := hr
    simp [ν, norm_smul, Real.norm_eq_abs, abs_of_pos hr', hv, hr'.ne']
  have hLnu : r • L ν = pairLog g ab.1 ab.2 := by
    have hr' : r ≠ 0 := ne_of_gt hr
    simp [ν, map_smul, smul_smul, hr', hvs]
  have hinit : (g.path (g.endpointChart.symm ab) 0).2 = pairLog g ab.1 ab.2 := by
    rw [g.initial _ hsrc]
    rfl
  have hu : (g.path (g.endpointChart.symm (ab.2,ab.1)) 1).2 = (-r) • L ν := by
    rw [hrv, hinit, ← hLnu, neg_smul]
  refine ⟨ν, hnu, hinit.trans hLnu.symm, ?_⟩
  exact MovingNormalizedContact.first_variation_in_frame A i ab.1 ab.2 L ν
    (g.path (g.endpointChart.symm (ab.2,ab.1)) 1).2 r hL hu hF

end MovingActualFrameContact

#print axioms MovingActualFrameContact.eventually_actual_frame
