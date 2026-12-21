import TrappedLength
import InterpolationRauch
import CubicHullConjectures
import NormalMetricCoordinates
import SmoothLeviCivita

open Set Filter
open scoped Topology InnerProductSpace ContDiff
open KKM ManifoldLength GaussLemma

namespace AmbientTrapped

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M]

/-- Small ambient balls lie in the chart, and the radial distance
identity holds throughout them. -/
theorem eventually_ball_radial (A : MetricAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (A.chart i).source)
    (hrad : ∀ᶠ x in 𝓝 p, dist p x = ‖A.chart i x‖) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ x, dist p x ≤ r →
      x ∈ (A.chart i).source ∧ dist p x = ‖A.chart i x‖ := by
  have h : {x : M | x ∈ (A.chart i).source ∧ dist p x = ‖A.chart i x‖} ∈ 𝓝 p :=
    inter_mem ((A.chart i).open_source.mem_nhds hp) hrad
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr x hx
  exact hsub (show x ∈ Metric.ball p R from (by simpa [dist_comm] using hx.trans_lt hr))

/-- Every chart-affine unit-speed arc in a sufficiently small closed
ambient ball has the asserted parameter length. No minimizing condition
is imposed. The radial equality is local, for this chart at the center. -/
theorem length_in_ambient_ball (A : MetricAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (A.chart i).source) (hc : A.chart i p = 0)
    (hn : ∀ v : E, (A.metric i).g 0 v v = ‖v‖ ^ 2)
    (hΓ : ContinuousAt (A.metric i).Γ 0)
    (hrad : ∀ᶠ x in 𝓝 p, dist p x = ‖A.chart i x‖) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} (γ : ℝ → M) (u : ℝ → E), 0 ≤ s →
      (∀ t ∈ Icc 0 s, dist p (γ t) ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt (fun z => A.chart i (γ z)) (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u
        (-((A.metric i).Γ (A.chart i (γ t)) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, (A.metric i).g (A.chart i (γ t)) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  have h0 : (0 : E) ∈ (A.metric i).domain :=
    (A.domain i).symm ▸ hc ▸ (A.chart i).map_source hp
  filter_upwards [TrappedLength.length_le (A.metric i) h0 hn hΓ,
    eventually_ball_radial A i p hp hrad] with r hr hb s γ u hs hγ hq hu hv
  apply hr hs _ hq hu hv
  intro t ht
  simpa only [sub_zero] using ((hb _ (hγ t ht)).2.symm.le.trans (hγ t ht))

/-- Version in terms of the atlas path-length distance. Compatibility
with the ambient metric supplies the small-ball localization. -/
theorem length_in_path_ball (A : MetricAtlas ι E M) (i : ι) (p : M)
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hp : p ∈ (A.chart i).source) (hc : A.chart i p = 0)
    (hn : ∀ v : E, (A.metric i).g 0 v v = ‖v‖ ^ 2)
    (hΓ : ContinuousAt (A.metric i).Γ 0)
    (hrad : ∀ᶠ x in 𝓝 p, A.pathLengthDistance p x = ‖A.chart i x‖) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} (γ : ℝ → M) (u : ℝ → E), 0 ≤ s →
      (∀ t ∈ Icc 0 s, A.pathLengthDistance p (γ t) ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt (fun z => A.chart i (γ z)) (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u
        (-((A.metric i).Γ (A.chart i (γ t)) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, (A.metric i).g (A.chart i (γ t)) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  have hrad' : ∀ᶠ x in 𝓝 p, dist p x = ‖A.chart i x‖ :=
    hrad.mono fun x hx => (hd p x).trans hx
  filter_upwards [length_in_ambient_ball A i p hp hc hn hΓ hrad'] with r hr s γ u hs hγ hq hu hv
  apply hr γ u hs _ hq hu hv
  exact fun t ht => (hd p (γ t)).le.trans (hγ t ht)

/-- In a global normal atlas the radial equality follows from the
path-length compatibility, rather than being a local hypothesis. -/
theorem length_in_global_normal_ball (A : MetricAtlas ι E M) (i : ι)
    (H : KKM.InterpolationRauch.NormalAtlasData A i) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} (γ : ℝ → M) (u : ℝ → E), 0 ≤ s →
      (∀ t ∈ Icc 0 s, dist ((A.chart i).symm 0) (γ t) ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt (fun z => A.chart i (γ z)) (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u
        (-((A.metric i).Γ (A.chart i (γ t)) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, (A.metric i).g (A.chart i (γ t)) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  have h0 : (0 : E) ∈ (A.chart i).target := by simp [H.target]
  have hp := (A.chart i).map_target h0
  have hc := (A.chart i).right_inv h0
  have hn (v : E) : (A.metric i).g 0 v v = ‖v‖ ^ 2 :=
    (H.metricZero v v).trans (real_inner_self_eq_norm_sq v)
  have hr : ∀ᶠ x in 𝓝 ((A.chart i).symm 0),
      dist ((A.chart i).symm 0) x = ‖A.chart i x‖ :=
    Eventually.of_forall fun x => (H.radialDistance x).symm
  exact length_in_ambient_ball A i _ hp hc hn H.smoothSymbols.continuous.continuousAt hr

section SmoothChart

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Derive normalized exponential coordinates in the manifold from
the smooth metric, with the connection and radial identity on the
pulled-back metric. -/
theorem exists_normal_chart (A : SmoothRiemannianAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (A.chart i).source) :
    ∃ (q : PartialHomeomorph E E)
      (hsub : q.target ⊆ (A.toMetricAtlas.metric i).domain)
      (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
      (hi : ∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y),
      0 ∈ q.source ∧ q 0 = A.chart i p ∧
      let C := (A.chart i).trans q.symm
      p ∈ C.source ∧ C p = 0 ∧
      (∀ a b, ((A.toMetricAtlas.metric i).pullback q hsub hq hi).g 0 a b = ⟪a,b⟫_ℝ) ∧
      (((A.toMetricAtlas.metric i).pullback q hsub hq hi).Γ 0 = 0) ∧
      ∀ᶠ x in 𝓝 (0 : E), ((A.toMetricAtlas.metric i).pullback q hsub hq hi).Γ x x x = 0 := by
  let m := A.toMetricAtlas.metric i
  have hdom : IsOpen m.domain := by
    change IsOpen (A.toMetricAtlas.metric i).domain
    rw [A.toMetricAtlas.domain i]
    exact (A.chart i).open_target
  have hpos : ∀ x ∈ m.domain, ∀ v : E, v ≠ 0 → 0 < m.g x v v := by
    intro x hx v hv
    exact A.toMetricAtlas.positive i x ((A.toMetricAtlas.domain i) ▸ hx) v hv
  have hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x := by
    intro x hx
    apply m.christoffel_smooth hdom _ hpos x hx
    intro y hy
    change ContDiffAt ℝ ∞ (A.g i) y
    exact A.g_smooth i y ((A.toMetricAtlas.domain i) ▸ hy)
  obtain ⟨q, hsub, hq, hi, h0, hqp, hg, hz, hr⟩ :=
    CurvedNormalChart.exists_normal_metric_coordinates hdom
      ((A.toMetricAtlas.domain i).symm ▸ (A.chart i).map_source hp) hΓ hpos
  refine ⟨q, hsub, hq, hi, h0, hqp, ?_, ?_, hg, hz, hr⟩
  · rw [PartialHomeomorph.trans_source]
    refine ⟨hp, ?_⟩
    change A.chart i p ∈ q.target
    rw [← hqp]
    exact q.map_source h0
  · change q.symm (A.chart i p) = 0
    rw [← hqp, q.left_inv h0]

end SmoothChart

/-- The inverse chart transports the speed of an arbitrary curve;
this uses the metric pullback, not any minimizing assumption. -/
theorem pullback_speed (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    {x : E} (hx : x ∈ q.target) (v : E) :
    (m.pullback q hsub hq hi).g (q.symm x) (fderiv ℝ q.symm x v)
      (fderiv ℝ q.symm x v) = m.g x v v := by
  have h₁ := ((hq _ (q.map_target hx)).differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((hi _ hx).differentiableAt (by decide)).hasFDerivAt
  have he' : ∀ᶠ y in 𝓝 x, y ∈ q.target := q.open_target.mem_nhds hx
  have he : (q : E → E) ∘ q.symm =ᶠ[𝓝 x] id :=
    he'.mono fun _ hy => q.right_inv hy
  have hd := ((h₁.comp x h₂).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have hv : fderiv ℝ q (q.symm x) (fderiv ℝ q.symm x v) = v :=
    congrArg (fun L : E →L[ℝ] E => L v) hd
  rw [MetricConnection.pullback_metric_apply, q.right_inv hx, hv]

theorem inverse_chart_velocity {q : PartialHomeomorph E E}
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    {c : ℝ → E} {v : E} {S : Set ℝ} {t : ℝ}
    (ht : c t ∈ q.target) (hc : HasDerivWithinAt c v S t) :
    HasDerivWithinAt (q.symm ∘ c) (fderiv ℝ q.symm (c t) v) S t :=
  ((hi _ ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt t hc

end AmbientTrapped
