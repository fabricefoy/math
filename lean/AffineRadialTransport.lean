import RadialEquality
import MinimizingStageTransfer
import CubicHullNormalAtlas

open Set Filter
open KKM KKM.GaussLemma KKM.ManifoldLength KKM.NormalChartLength KKM.AmbientChartDistance
open scoped Topology InnerProductSpace ContDiff

namespace AffineRadialTransport

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coordinate change satisfying the metric connection law transports
an affine parametrization, with its speed unchanged. -/
theorem push_affine (m n : MetricConnection E) (hU : IsOpen m.domain)
    (q : E → E) (hq : ContDiffOn ℝ 2 q m.domain) (hm : MapsTo q m.domain n.domain)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    (hlaw : ∀ x ∈ m.domain, ∀ v w,
      fderiv ℝ (fderiv ℝ q) x v w +
        n.Γ (q x) (fderiv ℝ q x v) (fderiv ℝ q x w) = fderiv ℝ q x (m.Γ x v w))
    {a b : E} (γ : ChartCurve m.domain a b) (ha : IsAffine m γ)
    (hs : ∀ t ∈ times, m.g (γ.pos t) (γ.vel t) (γ.vel t) = 1) :
    IsAffine n (MinimizingStageTransfer.pushCurve hU q
      (hq.of_le (by norm_num)) hm γ) ∧
    ∀ t ∈ times, n.g (q (γ.pos t)) (fderiv ℝ q (γ.pos t) (γ.vel t))
      (fderiv ℝ q (γ.pos t) (γ.vel t)) = 1 := by
  constructor
  · intro t ht
    have hq' := hq.contDiffAt (hU.mem_nhds (γ.mem ht))
    have hh := ((hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t (γ.deriv t ht)
    have hv := hh.clm_apply (ha t ht)
    change HasDerivWithinAt (fun s => fderiv ℝ q (γ.pos s) (γ.vel s)) _ _ _
    convert hv using 1
    change -(n.Γ (q (γ.pos t)) (fderiv ℝ q (γ.pos t) (γ.vel t))
      (fderiv ℝ q (γ.pos t) (γ.vel t))) = _
    have hl := hlaw _ (γ.mem ht) (γ.vel t) (γ.vel t)
    simp only [Function.comp_apply, map_neg] at *
    rw [← hl]
    abel
  · intro t ht
    exact (hg _ (γ.mem ht) _ _).symm.trans (hs t ht)

/-- Restrict the domain of a metric connection without changing its jets. -/
def restrict (m : MetricConnection E) (U : Set E) (h : U ⊆ m.domain) :
    MetricConnection E where
  domain := U
  g := m.g
  Γ := m.Γ
  dg := m.dg
  deriv x hx := m.deriv x (h hx)
  symmetric x hx := m.symmetric x (h hx)
  torsion_free x hx := m.torsion_free x (h hx)
  compatible x hx := m.compatible x (h hx)

/-- The inverse chart is an isometry on its open target. -/
theorem inverse_pairing (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    {x : E} (hx : x ∈ q.target) (v w : E) :
    (m.pullback q hsub hq hi).g (q.symm x) (fderiv ℝ q.symm x v)
      (fderiv ℝ q.symm x w) = m.g x v w := by
  have h₁ := ((hq _ (q.map_target hx)).differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((hi _ hx).differentiableAt (by decide)).hasFDerivAt
  have he : (q : E → E) ∘ q.symm =ᶠ[𝓝 x] id := by
    have hh : ∀ᶠ y in 𝓝 x, y ∈ q.target := q.open_target.mem_nhds hx
    exact hh.mono fun _ hy => q.right_inv hy
  have hd := ((h₁.comp x h₂).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have hv (u : E) : fderiv ℝ q (q.symm x) (fderiv ℝ q.symm x u) = u :=
    congrArg (fun L : E →L[ℝ] E => L u) hd
  rw [MetricConnection.pullback_metric_apply, q.right_inv hx, hv, hv]

/-- Hessian law for the inverse of a metric pullback chart. -/
theorem inverse_law (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    (hp : ∀ x ∈ q.source, ∀ v ≠ 0, 0 < (m.pullback q hsub hq hi).g x v v) :
    ∀ x ∈ q.target, ∀ v w, fderiv ℝ (fderiv ℝ (q.symm : E → E)) x v w +
      (m.pullback q hsub hq hi).Γ (q.symm x) (fderiv ℝ q.symm x v)
        (fderiv ℝ q.symm x w) =
      fderiv ℝ q.symm x (m.Γ x v w) := by
  let m' := restrict m q.target hsub
  let n := m.pullback q hsub hq hi
  have hJ : ∀ x ∈ q.target, Function.Surjective (fderiv ℝ q.symm x) := by
    intro x hx v
    refine ⟨fderiv ℝ q (q.symm x) v, ?_⟩
    have h₁ := ((hi _ hx).differentiableAt (by decide)).hasFDerivAt
    have h₂ := ((hq _ (q.map_target hx)).differentiableAt (by decide)).hasFDerivAt
    have he : (q.symm : E → E) ∘ q =ᶠ[𝓝 (q.symm x)] id := by
      have hh : ∀ᶠ y in 𝓝 (q.symm x), y ∈ q.source :=
        q.open_source.mem_nhds (q.map_target hx)
      exact hh.mono fun _ hy => q.left_inv hy
    rw [← q.right_inv hx] at h₁
    have hd := ((h₁.comp (q.symm x) h₂).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id (q.symm x))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      q.right_inv hx] using congrArg (fun L : E →L[ℝ] E => L v) hd
  have hg : ∀ x ∈ q.target, ∀ v w, m'.g x v w =
      n.g (q.symm x) (fderiv ℝ q.symm x v) (fderiv ℝ q.symm x w) :=
    fun _ hx v w => (inverse_pairing m q hsub hq hi hx v w).symm
  exact MinimizingStageTransfer.metric_connection_law m' n q.open_target q.symm
    (fun x hx => ((hi x hx).of_le (by decide)).contDiffWithinAt)
    (fun _ hx => q.map_target hx) hJ hp hg

/-- The inverse coordinate change transports the affine equation and speed
on curves contained in the chart target. -/
theorem inverse_affine (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    (hp : ∀ x ∈ q.source, ∀ v ≠ 0, 0 < (m.pullback q hsub hq hi).g x v v)
    {a b : E} (γ : ChartCurve q.target a b)
    (ha : IsAffine (restrict m q.target hsub) γ)
    (hs : ∀ t ∈ times, m.g (γ.pos t) (γ.vel t) (γ.vel t) = 1) :
    let n := m.pullback q hsub hq hi
    let δ := MinimizingStageTransfer.pushCurve q.open_target q.symm
      (fun x hx => ((hi x hx).of_le (by decide)).contDiffWithinAt)
      (fun _ hx => q.map_target hx) γ
    IsAffine n δ ∧ ∀ t ∈ times, n.g (δ.pos t) (δ.vel t) (δ.vel t) = 1 := by
  let m' := restrict m q.target hsub
  let n := m.pullback q hsub hq hi
  have hJ : ∀ x ∈ q.target, Function.Surjective (fderiv ℝ q.symm x) := by
    intro x hx v
    refine ⟨fderiv ℝ q (q.symm x) v, ?_⟩
    have h₁ := ((hi _ hx).differentiableAt (by decide)).hasFDerivAt
    have h₂ := ((hq _ (q.map_target hx)).differentiableAt (by decide)).hasFDerivAt
    have he : (q.symm : E → E) ∘ q =ᶠ[𝓝 (q.symm x)] id := by
      have hh : ∀ᶠ y in 𝓝 (q.symm x), y ∈ q.source :=
        q.open_source.mem_nhds (q.map_target hx)
      exact hh.mono fun _ hy => q.left_inv hy
    rw [← q.right_inv hx] at h₁
    have hd := ((h₁.comp (q.symm x) h₂).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id (q.symm x))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      q.right_inv hx] using congrArg (fun L : E →L[ℝ] E => L v) hd
  have hg : ∀ x ∈ q.target, ∀ v w, m'.g x v w =
      n.g (q.symm x) (fderiv ℝ q.symm x v) (fderiv ℝ q.symm x w) :=
    fun _ hx v w => (inverse_pairing m q hsub hq hi hx v w).symm
  have hl := MinimizingStageTransfer.metric_connection_law m' n q.open_target q.symm
    (fun x hx => ((hi x hx).of_le (by decide)).contDiffWithinAt)
    (fun _ hx => q.map_target hx) hJ hp hg
  have hh := push_affine m' n q.open_target q.symm
    (fun x hx => ((hi x hx).of_le (by decide)).contDiffWithinAt)
    (fun _ hx => q.map_target hx) hg hl γ ha hs
  exact ⟨hh.1, hh.2⟩

/-- Transport the velocity and acceleration on an arbitrary time set.
No minimizing hypothesis is used. -/
theorem inverse_derivs (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    (hp : ∀ x ∈ q.source, ∀ v ≠ 0, 0 < (m.pullback q hsub hq hi).g x v v)
    {x u : ℝ → E} {S : Set ℝ} {t : ℝ} (ht : x t ∈ q.target)
    (hx : HasDerivWithinAt x (u t) S t)
    (hu : HasDerivWithinAt u (-(m.Γ (x t) (u t) (u t))) S t) :
    HasDerivWithinAt (q.symm ∘ x) (fderiv ℝ q.symm (x t) (u t)) S t ∧
    HasDerivWithinAt (fun s => fderiv ℝ q.symm (x s) (u s))
      (-((m.pullback q hsub hq hi).Γ (q.symm (x t))
        (fderiv ℝ q.symm (x t) (u t)) (fderiv ℝ q.symm (x t) (u t)))) S t := by
  have hq' := hi _ ht
  have hd := ((hq'.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have hv := hd.clm_apply hu
  refine ⟨(hq'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt t hx, ?_⟩
  have hl := inverse_law m q hsub hq hi hp _ ht (u t) (u t)
  convert hv using 1
  simp only [Function.comp_apply, map_neg] at *
  rw [← hl]
  abel

/-- The length estimate in original coordinates, using the radial
coordinate norm as the ball bound. -/
theorem length_in_radial_coordinates (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 4 q.symm x)
    (hp : ∀ x ∈ q.source, ∀ v ≠ 0, 0 < (m.pullback q hsub hq hi).g x v v)
    (h0 : 0 ∈ q.source)
    (hd : HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0)
    (hn : ∀ v, m.g (q 0) v v = ‖v‖ ^ 2)
    (hΓ : ContinuousAt (m.pullback q hsub hq hi).Γ 0) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} (x u : ℝ → E), 0 ≤ s →
      (∀ t ∈ Icc 0 s, x t ∈ q.target ∧ ‖q.symm (x t)‖ ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt x (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u
        (-(m.Γ (x t) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, m.g (x t) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  let n := m.pullback q hsub hq hi
  have hn' : ∀ v, n.g 0 v v = ‖v‖ ^ 2 := by
    intro v
    change (m.pullback q hsub hq hi).g 0 v v = _
    rw [MetricConnection.pullback_metric_apply, hd.fderiv]
    exact hn v
  filter_upwards [TrappedLength.length_le n h0 hn' hΓ] with r hr s x u hs hb hx hu hv
  apply hr (q := q.symm ∘ x) (u := fun t => fderiv ℝ q.symm (x t) (u t)) hs
  · intro t ht
    simpa only [Function.comp_apply, sub_zero] using (hb t ht).2
  · exact fun t ht => (inverse_derivs m q hsub hq hi hp (hb t ht).1
      (hx t ht) (hu t ht)).1
  · exact fun t ht => (inverse_derivs m q hsub hq hi hp (hb t ht).1
      (hx t ht) (hu t ht)).2
  · exact fun t ht => (inverse_pairing m q hsub hq hi (hb t ht).1 _ _).trans (hv t ht)

/-- Small ambient balls in a normalized smooth chart satisfy the length
bound. The hypotheses describe the affine equation in the original chart;
no minimizing assumption is imposed on the arc. -/
theorem length_in_ambient_ball {M ι : Type} [MetricSpace M]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (A : MetricAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (A.chart i).source)
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hn : ∀ v w, (A.metric i).g (A.chart i p) v w = ⟪v, w⟫_ℝ)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} (γ : ℝ → M) (u : ℝ → E), 0 ≤ s →
      (∀ t ∈ Icc 0 s, dist p (γ t) ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt (fun z => A.chart i (γ z)) (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u
        (-((A.metric i).Γ (A.chart i (γ t)) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, (A.metric i).g (A.chart i (γ t)) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  let m := A.metric i
  have hz := (A.chart i).map_source hp
  have hn' (v : E) : m.g (A.chart i p) v v = ‖v‖ ^ 2 :=
    (hn v v).trans (real_inner_self_eq_norm_sq v)
  have hΓ' : ContDiffAt ℝ 2 m.Γ (A.chart i p) :=
    (hΓ _ (A.domain i ▸ hz)).of_le (by decide)
  obtain ⟨q, h0, hq0, hsub, hq, hi, hD, hr⟩ :=
    RadialEquality.exists_radial_coordinates A i hz hΓ' hn' hn hΓ
  have hr' : ∀ᶠ v in 𝓝 (0 : E),
      A.pathLengthDistance p ((A.chart i).symm (q v)) = ‖v‖ := by
    simpa only [(A.chart i).left_inv hp] using hr
  have hb := RadialEquality.eventually_ball_in_radial_chart A i p hp hd q h0 hq0 hr'
  have hpos : ∀ x ∈ q.source, ∀ v ≠ 0, 0 < (m.pullback q hsub hq hi).g x v v :=
    fun x hx v hv => m.pullback_positive q hsub hq hi
      (fun x hx => A.positive i x (A.domain i ▸ hx)) hx hv
  have hc : ContinuousAt (m.pullback q hsub hq hi).Γ 0 :=
    (m.pullback_connection_regular q hsub hq hi
      (fun x hx => (hΓ x hx).of_le (by decide)) h0).continuousAt
  have hn0 : ∀ v, m.g (q 0) v v = ‖v‖ ^ 2 := by rw [hq0]; exact hn'
  filter_upwards [length_in_radial_coordinates m q hsub hq hi hpos h0 hD hn0 hc, hb]
    with r hl hbr s γ u hs hγ hx hu hv
  apply hl (fun t => A.chart i (γ t)) u hs _ hx hu hv
  intro t ht
  obtain ⟨hmem, he⟩ := hbr (γ t) (hγ t ht)
  exact ⟨hmem.2, by
    change ‖((A.chart i).trans q.symm) (γ t)‖ ≤ r
    rw [← he]
    exact hγ t ht⟩

/-- An arbitrary marked point admits an orthonormal linear frame in its
original metric coordinates. -/
theorem exists_frame_at {M ι : Type} [TopologicalSpace M]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (A.chart i).source) :
    ∃ L : E ≃L[ℝ] E, ∀ v w,
      (A.metric i).g (A.chart i p) (L v) (L w) = ⟪v, w⟫_ℝ := by
  have hz : A.chart i p ∈ (A.metric i).domain := A.domain i ▸ (A.chart i).map_source hp
  exact CurvedNormalChart.exists_metric_frame ((A.metric i).g (A.chart i p))
    ((A.metric i).symmetric _ hz) (fun v hv => A.positive i _ ((A.chart i).map_source hp) v hv)

#print axioms exists_frame_at
#print axioms length_in_ambient_ball
#print axioms inverse_law
#print axioms inverse_derivs
#print axioms length_in_radial_coordinates
#print axioms push_affine
#print axioms inverse_pairing
#print axioms inverse_affine

end AffineRadialTransport
