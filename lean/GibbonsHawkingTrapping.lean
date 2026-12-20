import GibbonsHawkingContact
import ShortHullTrapping
import ShortSegmentMinimization
import CurvedNormalChart

/-! Compact local hulls for the prescribed Gibbons–Hawking triples. -/

open Filter Metric Set
open scoped Topology

namespace KKM.GibbonsHawkingFamily

open ShortGeodesicChart HullInterpolation ShortHullTrapping GibbonsHawkingCubic

set_option maxRecDepth 2048 in
/-- At small radius the closed short-geodesic hull is compact, contained
in any prescribed origin neighborhood, and closed under the chart segments. -/
theorem prescribed_triple_compact_trapping (H : QuadraticPart) (T : CubicJet)
    (c : ℝ) (g : ShortExponential
      (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ B : Set X, IsCompact B ∧ B ⊆ U ∧ ∀ᶠ r : ℝ in 𝓝 0,
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      let Q := closure (shortHull g G)
      Q ⊆ B ∧ IsCompact Q ∧
        ∀ ab : X × X, ab.1 ∈ Q → ab.2 ∈ Q →
          ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q := by
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have h0 : 0 < (monopole H T).potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  have hΓ : ContinuousAt (metricChristoffel (metric H T)) (0 : X) :=
    (metricChristoffel_contDiffAt_succ (n := 0) ((monopole H T).metric_posDef h0)
      (fun i j => (monopole H T).metric_smooth_at (ne_of_gt h0) i j _)).continuousAt
  obtain ⟨R, hR, htrap⟩ := exists_coordinateBalls_trapping e g hΓ
  have heu : e.symm ⁻¹' U ∈ 𝓝 (e (0 : X)) := by
    have h := (e.symm.continuous.continuousAt (x := e (0 : X))).tendsto
    rw [e.symm_apply_apply] at h
    exact h.eventually hU
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp heu
  let d := min R (ρ / 2)
  have hd : 0 < d := lt_min hR (half_pos hρ)
  let B := coordinateBall e 0 d
  have hBU : B ⊆ U := by
    intro x hx
    have hball : e x ∈ ball (e 0) ρ := lt_of_le_of_lt hx
      ((min_le_right R (ρ / 2)).trans_lt (half_lt_self hρ))
    have h := hρsub hball
    simpa only [mem_preimage, e.symm_apply_apply] using h
  refine ⟨B, coordinateBall_compact e 0 d, hBU, ?_⟩
  have hBN : B ∈ 𝓝 (0 : X) :=
    e.continuous.continuousAt.tendsto.eventually (closedBall_mem_nhds _ hd)
  have hneg : Continuous (fun r : ℝ => (-r) • baseDirection) := by fun_prop
  have hpos : Continuous (fun r : ℝ => r • baseDirection) := by fun_prop
  have ha : Continuous (fun r : ℝ => r • apexDirection c) := by fun_prop
  have hneglim : Tendsto (fun r : ℝ => (-r) • baseDirection) (𝓝 0) (𝓝 (0 : X)) := by
    simpa using (hneg.continuousAt (x := 0)).tendsto
  have hposlim : Tendsto (fun r : ℝ => r • baseDirection) (𝓝 0) (𝓝 (0 : X)) := by
    simpa using (hpos.continuousAt (x := 0)).tendsto
  have halim : Tendsto (fun r : ℝ => r • apexDirection c) (𝓝 0) (𝓝 (0 : X)) := by
    simpa using (ha.continuousAt (x := 0)).tendsto
  have hend : Tendsto (fun v : X => g.endpoint (0, v)) (𝓝 0) (𝓝 (0 : X)) := by
    simpa only [g.endpoint_at_rest] using g.endpoint_velocity_deriv.continuousAt.tendsto
  filter_upwards [hneglim.eventually hBN, hposlim.eventually hBN,
    (hend.comp halim).eventually hBN] with r hnr hpr har
  dsimp only
  apply compact_closed_shortHull e g _ (htrap d (min_le_left R (ρ / 2)))
  intro x hx
  rcases hx with (rfl | rfl | rfl)
  · exact hnr
  · exact hpr
  · exact har

open CurvedNormalChart GaussLemma NormalChartLength AmbientChartDistance ShortSegmentMinimization
open scoped InnerProductSpace

private abbrev XE := EuclideanSpace ℝ (Fin 4)

private noncomputable def toCoordinates : XE ≃L[ℝ] X :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private def positiveDomain (H : QuadraticPart) (T : CubicJet) : Set X :=
  {x | 0 < (monopole H T).potential x}

private theorem positiveDomain_open (H : QuadraticPart) (T : CubicJet) : IsOpen (positiveDomain H T) :=
  isOpen_lt continuous_const (monopole H T).potential_smooth.continuous

private theorem family_posDef (H : QuadraticPart) (T : CubicJet) :
    ∀ x ∈ positiveDomain H T, (metric H T x).PosDef :=
  fun _ hx => (monopole H T).metric_posDef hx

private theorem family_differentiable (H : QuadraticPart) (T : CubicJet) :
    ∀ x ∈ positiveDomain H T, ∀ i j, DifferentiableAt ℝ (fun y => metric H T y i j) x :=
  fun _ hx i j => ((monopole H T).metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl

/-- The same Gibbons–Hawking matrix metric, in Euclidean coordinate types
for integration of ambient curve lengths. -/
noncomputable def euclideanFamilyConnection (H : QuadraticPart) (T : CubicJet) :
    MetricConnection XE :=
  euclideanCoordinateConnection (metric H T) (positiveDomain H T) (positiveDomain_open H T)
    (family_posDef H T) (family_differentiable H T)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
/-- For all nearby endpoint pairs, the original coordinate segment minimizes
length among piecewise C¹ ambient competitors in the positive metric domain. -/
theorem eventually_family_segment_minimizes (H : QuadraticPart) (T : CubicJet)
    (s : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    let m := euclideanFamilyConnection H T
    let e := toCoordinates
    ∀ᶠ ab in 𝓝 ((0 : X), (0 : X)), ∃ γ : ChartCurve m.domain (e.symm ab.1) (e.symm ab.2),
      ab ∈ s.segmentDomain ∧ EqOn (fun t => e (γ.pos t)) (s.segment ab) (Icc 0 (1 : ℝ)) ∧
        γ.length m.g = piecewiseLengthDistance m.g m.domain (e.symm ab.1) (e.symm ab.2) ∧
        ∀ W : ChartCurve m.domain (e.symm ab.1) (e.symm ab.2),
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
            (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
          W.length m.g = piecewiseLengthDistance m.g m.domain (e.symm ab.1) (e.symm ab.2) →
          EqOn (fun t => e (W.pos t)) (s.segment ab) (Icc 0 (1 : ℝ)) := by
  let m := euclideanFamilyConnection H T
  let e := toCoordinates
  let p : XE := e.symm (0 : X)
  have hp0 : (0 : X) ∈ positiveDomain H T := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  have hp : e p ∈ positiveDomain H T := by simpa only [p, e.apply_symm_apply] using hp0
  have h3 : ∀ i j, ContDiffAt ℝ 3 (fun x => metric H T x i j) (e p) :=
    fun i j => (monopole H T).metric_smooth_at (ne_of_gt hp) i j 3
  have hunit : metric H T (e p) = 1 := by simpa only [p, e.apply_symm_apply] using metric_zero H T
  obtain ⟨hΓ, hdom, hp', hpos, hinner⟩ := euclideanCoordinateConnection_normal_hypotheses
    (positiveDomain_open H T) (family_posDef H T) (family_differentiable H T) hp h3 hunit
  obtain ⟨j⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num :
    (1 : WithTop ℕ∞) ≤ 2))
  have hΓ₀ : ContDiffAt ℝ 1 (metricChristoffel (metric H T)) (0 : X) :=
    metricChristoffel_contDiffAt_succ (family_posDef H T _ hp0)
      (fun i j => (monopole H T).metric_smooth_at (ne_of_gt hp0) i j _)
  have hagree := euclidean_short_segments_agree (positiveDomain_open H T)
    (family_posDef H T) (family_differentiable H T) hΓ₀ s j
  have hmin := eventually_segment_minimizes j hΓ hdom hp' hpos
    (fun v => (hinner v v).trans (real_inner_self_eq_norm_sq v))
  have he : Continuous (fun ab : X × X => (e.symm ab.1, e.symm ab.2)) :=
    (e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)
  have helim : Tendsto (fun ab : X × X => (e.symm ab.1, e.symm ab.2))
      (𝓝 ((0 : X), (0 : X))) (𝓝 (p, p)) :=
    he.continuousAt.tendsto
  filter_upwards [hagree, helim.eventually hmin] with ab hab hm
  obtain ⟨γ, _, hγ, hlen, _, huniq⟩ := hm
  have hposγ : EqOn (fun t => e (γ.pos t)) (s.segment ab) (Icc 0 (1 : ℝ)) :=
    fun t ht => by rw [hγ]; exact hab.2.2 t ht
  refine ⟨γ, hab.1, hposγ, hlen, fun W hW hWlen t ht => ?_⟩
  have hWγ := huniq W hW (hWlen.trans hlen.symm) ht
  exact (congrArg e hWγ).trans (hposγ ht)

set_option maxRecDepth 2048 in
/-- One ambient length comparison applies to every pair of points of
each sufficiently small prescribed closed hull. -/
theorem prescribed_hull_ambient_minimizing (H : QuadraticPart) (T : CubicJet) (c : ℝ)
    (s : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    let m := euclideanFamilyConnection H T
    let e := toCoordinates
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set X := {(-r) • baseDirection, r • baseDirection, s.endpoint (0, r • apexDirection c)}
      let Q := closure (shortHull s G)
      IsCompact Q ∧ ∀ a ∈ Q, ∀ b ∈ Q,
        ∃ γ : ChartCurve m.domain (e.symm a) (e.symm b),
          (a, b) ∈ s.segmentDomain ∧ EqOn (fun t => e (γ.pos t)) (s.segment (a, b)) (Icc 0 (1 : ℝ)) ∧
            γ.length m.g = piecewiseLengthDistance m.g m.domain (e.symm a) (e.symm b) ∧
            ∀ W : ChartCurve m.domain (e.symm a) (e.symm b),
              (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
                (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
              W.length m.g = piecewiseLengthDistance m.g m.domain (e.symm a) (e.symm b) →
              EqOn (fun t => e (W.pos t)) (s.segment (a, b)) (Icc 0 (1 : ℝ)) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_family_segment_minimizes H T s)
  obtain ⟨B, _, hB, htrap⟩ := prescribed_triple_compact_trapping H T c s (ball_mem_nhds _ hε)
  filter_upwards [htrap.filter_mono nhdsWithin_le_nhds] with r hr
  refine ⟨hr.2.1, fun a ha b hb => ?_⟩
  have hab : (a, b) ∈ ball ((0 : X), (0 : X)) ε := by
    change max (dist a (0 : X)) (dist b (0 : X)) < ε
    exact max_lt_iff.mpr ⟨hB (hr.1 ha), hB (hr.1 hb)⟩
  exact hsub hab

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.prescribed_triple_compact_trapping

#print axioms KKM.GibbonsHawkingFamily.eventually_family_segment_minimizes
#print axioms KKM.GibbonsHawkingFamily.prescribed_hull_ambient_minimizing
