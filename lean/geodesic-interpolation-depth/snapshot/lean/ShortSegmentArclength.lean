import ShortSegmentMinimization

/-! Normalized times of short chart chords give their distance ratios. -/

open Filter Set Metric
open scoped Topology MeasureTheory

namespace KKM.ShortSegmentMinimization

open ShortGeodesicChart NormalChartLength GaussLemma AmbientChartDistance VariationalFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem length_eq_of_positions {U : Set E} {a b : E}
    (α β : ChartCurve U a b) (h : EqOn α.pos β.pos (Icc 0 1)) (B : MetricPairing E) :
    α.length B = β.length B := by
  have hv (t : ℝ) (ht : t ∈ Icc 0 1) : α.vel t = β.vel t :=
    let hd := uniqueDiffOn_Icc zero_lt_one t ht
    ((α.deriv t ht).derivWithin hd).symm.trans
      ((derivWithin_congr h (h ht)).trans ((β.deriv t ht).derivWithin hd))
  unfold ChartCurve.length
  apply intervalIntegral.integral_congr
  intro t ht
  have hi : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  change Real.sqrt (B (α.pos t) (α.vel t) (α.vel t)) =
    Real.sqrt (B (β.pos t) (β.vel t) (β.vel t))
  rw [h hi,hv t hi]

theorem eventually_distance_eq_log_of_speed_lower {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpsd : ∀ x ∈ m.domain, ∀ u, 0 ≤ m.g x u u)
    {k : ℝ} (hk : 0 < k)
    (hspeed : ∀ᶠ x in 𝓝 p, ∀ u, k * ‖u‖ ≤ Real.sqrt (m.g x u u)) :
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ m.domain) ∧
      piecewiseLengthDistance m.g m.domain ab.1 ab.2 =
        Real.sqrt (m.g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2)) := by
  filter_upwards [eventually_segment_minimizes_of_speed_lower g hΓ hdom hp hpsd hk hspeed]
    with ab ⟨γ,hseg,hγ,hL,_,_⟩
  have hs (t : ℝ) (ht : t ∈ Icc 0 1) : g.segment ab t ∈ m.domain := by rw [← hγ]; exact γ.mem ht
  let P := segmentCurve g hseg hs
  have he : EqOn γ.pos P.pos (Icc 0 1) := fun t _ => congrFun hγ t
  exact ⟨hseg,hs,hL.symm.trans ((length_eq_of_positions γ P he _).trans
    (length_segmentCurve g hseg hs))⟩

/-- Short chart chords are constant-speed for the actual piecewise
length distance, simultaneously for every pair of times in the chord. -/
theorem eventually_segment_arclength_of_speed_lower {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpsd : ∀ x ∈ m.domain, ∀ u, 0 ≤ m.g x u u)
    {k : ℝ} (hk : 0 < k)
    (hspeed : ∀ᶠ x in 𝓝 p, ∀ u, k * ‖u‖ ≤ Real.sqrt (m.g x u u)) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      piecewiseLengthDistance m.g m.domain (g.segment ab s) (g.segment ab t) =
        |t-s| * piecewiseLengthDistance m.g m.domain ab.1 ab.2 := by
  have hD := eventually_distance_eq_log_of_speed_lower g hΓ hdom hp hpsd hk hspeed
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hD
  have hquad (x v : E) (a : ℝ) : christoffelAcceleration m.Γ (x,a • v) =
      a^2 • christoffelAcceleration m.Γ (x,v) := by
    simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two]
  have haff := AffineSubchord.short_geodesic_affine_subsegments g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hrest : g.endpointChart.symm (p,p) = (p,(0 : E)) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at h
    exact h
  have hlim := ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).tendsto
  rw [hrest] at hlim
  filter_upwards [hD,hlim.eventually haff,hlim.eventually
    (g.stays_near _ (ball_mem_nhds p hR))] with ab ⟨hseg,hstay,hlen⟩ hsub hnear
  intro s hs t ht
  let γ := g.path (g.endpointChart.symm ab)
  let sub := ((γ s).1,(γ t).1)
  have hsubB : sub ∈ ball (p,p) R := by
    change max (dist (γ s).1 p) (dist (γ t).1 p) < R
    exact max_lt_iff.mpr ⟨hnear s hs,hnear t ht⟩
  obtain ⟨hseg',_,hlen'⟩ := hball hsubB
  have hsub₀ := (hsub.2 s hs t ht).2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [g.initial _ hseg'.1.2] at hsub₀
  have hv : pairLog g sub.1 sub.2 = (t-s) • (γ s).2 := by
    simpa only [pairLog,AffineSubchord.affinePhase,mul_zero,add_zero] using congrArg Prod.snd hsub₀
  have he := m.geodesic_speed_sq
    (q := fun t => (γ t).1) (u := fun t => (γ t).2) hstay
    (fun t ht => (g.follows _ hseg.1.2 t ht).fst)
    (fun t ht => (g.follows _ hseg.1.2 t ht).snd) hs
  have h0 := g.initial (g.endpointChart.symm ab) hseg.1.2
  change m.g (γ s).1 (γ s).2 (γ s).2 = m.g (γ 0).1 (γ 0).2 (γ 0).2 at he
  change γ 0 = g.endpointChart.symm ab at h0
  rw [h0,g.inverse_initial_position hseg.1.1] at he
  change piecewiseLengthDistance m.g m.domain sub.1 sub.2 =
    |t-s| * piecewiseLengthDistance m.g m.domain ab.1 ab.2
  rw [hlen',hlen,hv]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc]
  rw [← pow_two,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  exact congrArg (fun x => |t-s| * Real.sqrt x) he

theorem eventually_segment_arclength {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpsd : ∀ x ∈ m.domain, ∀ u, 0 ≤ m.g x u u)
    (hinner : ∀ u, m.g p u u = ‖u‖^2) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      piecewiseLengthDistance m.g m.domain (g.segment ab s) (g.segment ab t) =
        |t-s| * piecewiseLengthDistance m.g m.domain ab.1 ab.2 :=
  eventually_segment_arclength_of_speed_lower g hΓ hdom hp hpsd
    (by norm_num : (0 : ℝ) < 1 / 2) (eventually_metric_speed_lower hp hinner)

end KKM.ShortSegmentMinimization

#print axioms KKM.ShortSegmentMinimization.eventually_segment_arclength
