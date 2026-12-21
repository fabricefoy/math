import RadialEquality
import FrameRefinement
import MovingBallContainment

open Set Filter
open scoped Topology InnerProductSpace
namespace MovingVariation
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.NormalChartLength KKM.ManifoldLength KKM.ShortSegmentMinimization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The terminal velocity in the normal distance derivative is the velocity
    of the very same ODE solution, as read from the radial curve. -/
theorem terminal_velocity {p q : E} {A : E × E → E}
    (g : ShortExponential A p) (c : Data E) (hq : q ∈ c.target)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1,
      (c.radialCurve hq).pos t = (g.path (p, c.log q) t).1)
    (hs : (p, c.log q) ∈ g.source) :
    c.dexp (c.log q) (c.log q) = (g.path (p, c.log q) 1).2 := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _ h1
  have hpath : HasDerivWithinAt (fun t => (g.path (p, c.log q) t).1)
      (g.path (p, c.log q) 1).2 (Icc 0 1) 1 := by
    simpa [Function.comp_def, spray] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 1 (g.follows _ hs 1 h1)
  have hrad : HasDerivWithinAt (fun t => (g.path (p, c.log q) t).1)
      (c.dexp (c.log q) (c.log q)) (Icc 0 1) 1 := by
    have h := (c.radialCurve hq).deriv 1 h1
    have he : EqOn (fun t => (g.path (p, c.log q) t).1) (c.radialCurve hq).pos (Icc 0 1) :=
      fun t ht => (hr t ht).symm
    simpa [Data.radialCurve] using h.congr he (he h1)
  exact (hrad.derivWithin hu).symm.trans (hpath.derivWithin hu)

/-- Reversing the same phase path gives the geodesic with opposite velocity. -/
theorem reverse_phase {A : E × E → E} {p : E} (g : ShortExponential A p)
    {z : E × E} (hz : z ∈ g.source)
    (hq : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k^2 • A (x, v)) :
    KKM.AffineSubchord.affinePhase (g.path z) 1 0 0 =
        ((g.path z 1).1, -(g.path z 1).2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (KKM.AffineSubchord.affinePhase (g.path z) 1 0)
          (spray A (KKM.AffineSubchord.affinePhase (g.path z) 1 0 t)) (Icc 0 1) t := by
  refine ⟨?_, KKM.AffineSubchord.affine_path_derivative hq (g.follows z hz)
    (by simp) (by simp)⟩
  simp [KKM.AffineSubchord.affinePhase]

/-- Chain the reversed-velocity covector with the moving center. -/
theorem moving_squared_distance {M ι : Type} [TopologicalSpace M]
    (A : MetricAtlas ι E M) (i : ι) (p : M) {y u : E}
    {γ : ℝ → E} {s T : ℝ} {X : E → E} (hy : γ s = y)
    (hF : HasFDerivAt (fun w => A.pathLengthDistance p ((A.chart i).symm w) ^ 2)
      ((-2 : ℝ) • (A.metric i).g y u) y)
    (hγ : HasDerivAt γ (T • X y) s) :
    HasDerivAt (fun t => A.pathLengthDistance p ((A.chart i).symm (γ t)) ^ 2)
      ((-2 : ℝ) * T * (A.metric i).g y u (X y)) s := by
  subst y
  simpa [Function.comp_def, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    hF.comp_hasDerivAt s hγ

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [FiniteDimensional ℝ E]

set_option maxHeartbeats 2400000 in
/-- One short trap: the ambient squared path distance has the first
    variation given by the initial velocity of the reversed, minimizing chord. -/
theorem exists_ambient_reversed_variation (A : MetricAtlas ι E M) (i : ι)
    {z : E} (hz : z ∈ (A.chart i).target)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ z)
    (hn : ∀ v : E, (A.metric i).g z v v = ‖v‖^2)
    (hp : ∀ v w : E, (A.metric i).g z v w = ⟪v, w⟫_ℝ) :
    ∃ (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) z) (c : Data E),
      c.center = z ∧ c.g = (A.metric i).g ∧ c.exp = (fun v => g.endpoint (z, v)) ∧
      ∀ᶠ y in 𝓝 z, ∃ C : AffineChord A ((A.chart i).symm z) ((A.chart i).symm y),
        C.Minimizing ∧ EqOn C.pos ((A.chart i).symm ∘ fun t =>
          (g.path (z, c.log y) t).1) times ∧
        HasFDerivAt (fun w => A.pathLengthDistance ((A.chart i).symm z) ((A.chart i).symm w) ^ 2)
          ((-2 : ℝ) • (A.metric i).g y (-(g.path (z, c.log y) 1).2)) y ∧
        KKM.AffineSubchord.affinePhase (g.path (z, c.log y)) 1 0 0 =
          (y, -(g.path (z, c.log y) 1).2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (KKM.AffineSubchord.affinePhase (g.path (z, c.log y)) 1 0)
            (spray (christoffelAcceleration (A.metric i).Γ)
              (KKM.AffineSubchord.affinePhase (g.path (z, c.log y)) 1 0 t)) (Icc 0 1) t := by
  open RadialEquality KKM.CurvedNormalChart KKM.AmbientChartDistance in
  have hdom : IsOpen (A.metric i).domain := by
    rw [A.domain i]
    exact (A.chart i).open_target
  have hpos : ∀ y ∈ (A.metric i).domain, ∀ v, 0 ≤ (A.metric i).g y v v := by
    intro y hy v
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i y (A.domain i ▸ hy) v hv).le
  obtain ⟨g, c, hc, hg, hex, hrad, he⟩ :=
    exists_ambient_normalChart hΓ hdom (A.domain i ▸ hz) hpos hp
  have he' := he
  rw [hc] at he'
  have hcT : c.center ∈ c.target := by
    rw [← c.exp_zero]
    exact c.exp_maps (Metric.mem_ball_self c.radius_pos)
  have hl0 : c.log z = 0 := by
    rw [← hc, ← c.exp_zero, c.left_inv (Metric.mem_ball_self c.radius_pos)]
  have hlc : ContinuousAt c.log z := by
    rw [← hc]
    exact (c.log_deriv _ hcT).continuousAt
  have hs : ∀ᶠ y in 𝓝 z, (z, c.log y) ∈ g.endpointChart.source ∧
      (z, c.log y) ∈ g.source := by
    have ht : Filter.Tendsto (fun y : E => (z, c.log y)) (𝓝 z) (𝓝 (z, c.log z)) :=
      (continuousAt_const.prodMk hlc).tendsto
    rw [hl0] at ht
    have hs₀ : ∀ᶠ w in 𝓝 (z, (0 : E)), w ∈ g.endpointChart.source ∧ w ∈ g.source :=
      inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (g.source_open.mem_nhds g.rest_mem)
    exact ht.eventually hs₀
  have hab := eventually_ambient_chords (A := A) g hΓ hz hn
  have hpair : ∀ᶠ y in 𝓝 z, (z, y) ∈ {ab | ab.1 ∈ (A.chart i).target ∧ ab.2 ∈ (A.chart i).target ∧
      ∃ C : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
        C.Minimizing ∧ EqOn C.pos ((A.chart i).symm ∘ g.segment ab) times ∧
        (∃ J : ChartCurve (A.metric i).domain ab.1 ab.2,
          ChartMinimizing (A.metric i) J ∧ EqOn C.pos ((A.chart i).symm ∘ J.pos) times) ∧
        (∀ W : ChartCurve (A.metric i).domain ab.1 ab.2,
          ChartMinimizing (A.metric i) W → EqOn C.pos ((A.chart i).symm ∘ W.pos) times) ∧
        ∀ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times} :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hab
  have hdist : ∀ᶠ y in 𝓝 z,
      A.pathLengthDistance ((A.chart i).symm z) ((A.chart i).symm y) =
        piecewiseLengthDistance c.g (A.metric i).domain z y := by
    filter_upwards [hpair] with y hy
    obtain ⟨_, hy', C, hC, _, ⟨J, hJ, hCJ⟩, _⟩ := hy
    exact (pathDistance_eq_chart A i hz hy' C hC J hJ.1 hCJ).trans
      (by rw [hg])
  refine ⟨g, c, hc, hg, hex, ?_⟩
  filter_upwards [he', hs, hpair, eventually_eventually_nhds.mpr hdist] with y hy hsy hyP hd
  obtain ⟨_, hy', C, hC, hposC, _, _⟩ := hyP
  have heq : g.endpointChart (z, c.log y) = (z, y) := by
    rw [g.endpointChart_apply, ← congrFun hex (c.log y), c.right_inv hy.1]
  have hi : g.endpointChart.symm (z, y) = (z, c.log y) := by
    rw [← heq, g.endpointChart.left_inv hsy.1]
  have hseg : EqOn C.pos ((A.chart i).symm ∘ fun t => (g.path (z, c.log y) t).1) times := by
    change EqOn C.pos ((A.chart i).symm ∘ fun t => (g.path (g.endpointChart.symm (z, y)) t).1) times at hposC
    rwa [hi] at hposC
  have hv := terminal_velocity g c hy.1 (hrad y hy.1) hsy.2
  have hd' := (hy.2.2.congr_of_eventuallyEq (hd.mono fun w hw =>
    congrArg (fun d : ℝ => d ^ 2) hw))
  refine ⟨C, hC, hseg, ?_, ?_⟩
  · rw [hg, hv] at hd'
    simpa [map_neg, smul_neg] using hd'
  · have hquad : ∀ x v : E, ∀ s : ℝ,
        christoffelAcceleration (A.metric i).Γ (x, s • v) =
          s^2 • christoffelAcceleration (A.metric i).Γ (x, v) := by
      intro x v s
      simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
        smul_smul, ← smul_neg, pow_two]
    have hrev := reverse_phase g hsy.2 hquad
    have hpos : (g.path (z, c.log y) 1).1 = y :=
      (hrad y hy.1 1 (by simp)).symm.trans (c.radialCurve hy.1).finish
    exact ⟨by rw [hrev.1, hpos], hrev.2⟩

end MovingVariation
