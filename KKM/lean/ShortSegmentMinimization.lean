import ShortHullTrapping
import AmbientChartDistance

/-! Uniform length comparison for endpoint-selected Christoffel segments. -/

open Filter Metric MeasureTheory Set
open scoped Topology

namespace KKM.ShortSegmentMinimization

open ShortGeodesicChart VariationalFlow GaussLemma NormalChartLength AmbientChartDistance HullInterpolation

section PairLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The initial velocity recovered by the local two-endpoint chart. -/
noncomputable def pairLog {A : E × E → E} {p : E} (g : ShortExponential A p) (x y : E) : E :=
  (g.endpointChart.symm (x, y)).2

end PairLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pairLog_self {A : E × E → E} {p : E} (g : ShortExponential A p)
    {x : E} (hx : (x, x) ∈ g.segmentDomain) : pairLog g x x = 0 := by
  have hh := g.endpointChart.left_inv hx.2.1
  rw [g.endpointChart_apply, ShortExponential.endpoint, g.stationary x hx.2.2 1 (by simp)] at hh
  exact congrArg Prod.snd hh

set_option maxHeartbeats 1000000 in
/-- In one common neighborhood of the center, the squared radial energy
from any nearby point has the Gauss derivative. -/
theorem exists_radialEnergy_neighborhood {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain) :
    ∃ R > (0 : ℝ), closedBall p R ⊆ m.domain ∧
    ∀ x ∈ closedBall p R, ∃ radial : E → E, ContinuousOn radial (closedBall p R) ∧
      ∀ y ∈ closedBall p R,
        (x, y) ∈ g.segmentDomain ∧
        let energy := fun q => m.g x (pairLog g x q) (pairLog g x q)
        HasFDerivAt energy ((2 : ℝ) • m.g y (radial y)) y ∧
          m.g y (radial y) (radial y) = energy y := by
  obtain ⟨V, hVo, hv₀, D, hDc, hD⟩ := shortExponential_pair_gauss g hΓ (hdom.mem_nhds hp)
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p, p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hiv : ∀ᶠ ab in 𝓝 (p, p), g.endpointChart.symm ab ∈ V := by
    apply hi.tendsto.eventually
    exact hz₀.symm ▸ hVo.mem_nhds hv₀
  have hId := (endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)).eventually
    (by norm_num)
  have hgd : ∀ᶠ ab in 𝓝 (p, p), ab ∈ g.segmentDomain :=
    g.segmentDomain_open.mem_nhds g.segmentDomain_base
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hgd.and (hiv.and hId))
  obtain ⟨σ, hσ, hσsub⟩ := Metric.mem_nhds_iff.mp (hdom.mem_nhds hp)
  let R := min (ρ / 2) (σ / 2)
  have hRρ : R < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hB : closedBall p R ⊆ m.domain :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hσ))).trans hσsub
  refine ⟨R, lt_min (half_pos hρ) (half_pos hσ), hB, ?_⟩
  intro x hx
  have hab (y : E) (hy : y ∈ closedBall p R) :
      (x, y) ∈ g.segmentDomain ∧ g.endpointChart.symm (x, y) ∈ V ∧
        ContDiffAt ℝ 1 g.endpointChart.symm (x, y) := by
    apply hρsub
    change max (dist x p) (dist y p) < ρ
    exact (max_le_iff.mpr ⟨hx, hy⟩).trans_lt hRρ
  let z (y : E) := g.endpointChart.symm (x, y)
  let radial (y : E) := D (z y) (z y).2
  have hzc : ContinuousOn z (closedBall p R) :=
    g.endpointChart.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => (hab y hy).1.1.1)
  refine ⟨radial, (hDc.comp hzc fun y hy => (hab y hy).2.1).clm_apply
    (continuous_snd.comp_continuousOn hzc), ?_⟩
  intro y hy
  obtain ⟨hdomxy, hzV, hlog⟩ := hab y hy
  have hz : (z y).1 = x := g.inverse_initial_position hdomxy.1.1
  have hzy : g.endpoint (z y) = y := congrArg Prod.snd (g.endpointChart.right_inv hdomxy.1.1)
  let log := pairLog g x
  let DL := fderiv ℝ log y
  have hDL : HasFDerivAt log DL y := by
    have hc : ContDiffAt ℝ 1 log y :=
      contDiffAt_snd.comp y (hlog.comp y (contDiffAt_const.prodMk contDiffAt_id))
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨hen, hgauss⟩ := hD _ hzV
  rw [hz] at hen hgauss
  have hcomp := hen.comp y hDL
  have heq : (fun q : E => q) =ᶠ[𝓝 y] (fun v => g.endpoint (x, v)) ∘ log := by
    have hpair : Continuous (fun q : E => (x, q)) := continuous_const.prodMk continuous_id
    have ht := hpair.continuousAt.tendsto.eventually
      (g.endpointChart.open_target.mem_nhds hdomxy.1.1)
    filter_upwards [ht] with q hq
    have he := congrArg Prod.snd (g.endpointChart.right_inv hq)
    change g.endpoint (g.endpointChart.symm (x, q)) = q at he
    have hpair : (x, (g.endpointChart.symm (x, q)).2) = g.endpointChart.symm (x, q) :=
      Prod.ext (g.inverse_initial_position hq).symm rfl
    change q = g.endpoint (x, (g.endpointChart.symm (x, q)).2)
    rw [hpair]
    exact he.symm
  have hid := (hcomp.congr_of_eventuallyEq heq).unique (hasFDerivAt_id y)
  have hright (w : E) : D (z y) (DL w) = w :=
    congrArg (fun L : E →L[ℝ] E => L w) hid
  have hGauss (w : E) : m.g y (radial y) w = m.g x (log y) (DL w) := by
    have h := hgauss (DL w)
    rw [hzy, hright] at h
    exact h
  refine ⟨hdomxy, ?_, ?_⟩
  · have h := ((m.g x).hasFDerivAt.comp y hDL).clm_apply hDL
    convert h using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    rw [hGauss w, m.symmetric x (hB hx) (DL w) (log y)]
    ring
  · have h := hgauss (log y)
    rw [hzy] at h
    exact h

/-- The endpoint-selected segment, with its velocity from the same ODE. -/
noncomputable def segmentCurve {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) {ab : E × E}
    (hab : ab ∈ g.segmentDomain)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ m.domain) :
    ChartCurve m.domain ab.1 ab.2 :=
  { pos := g.segment ab
    vel := fun t => (g.path (g.endpointChart.symm ab) t).2
    start := g.segment_zero hab
    finish := g.segment_one hab
    mem := hstay
    deriv := fun t ht => (g.follows _ hab.1.2 t ht).fst
    vel_cont := continuous_snd.comp_continuousOn
      (fun t ht => (g.follows _ hab.1.2 t ht).continuousWithinAt) }

theorem length_segmentCurve {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) {ab : E × E}
    (hab : ab ∈ g.segmentDomain)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ m.domain) :
    (segmentCurve g hab hstay).length m.g =
      Real.sqrt (m.g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2)) := by
  let γ := g.path (g.endpointChart.symm ab)
  have hconst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      m.g (γ t).1 (γ t).2 (γ t).2 = m.g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2) := by
    have h := m.geodesic_speed_sq (q := fun t => (γ t).1) (u := fun t => (γ t).2) hstay
      (fun t ht => (g.follows _ hab.1.2 t ht).fst)
      (fun t ht => (g.follows _ hab.1.2 t ht).snd) ht
    have h0 : γ 0 = g.endpointChart.symm ab := g.initial _ hab.1.2
    change m.g (γ t).1 (γ t).2 (γ t).2 = m.g (γ 0).1 (γ 0).2 (γ 0).2 at h
    rw [h0, g.inverse_initial_position hab.1.1] at h
    exact h
  unfold ChartCurve.length
  rw [show (∫ t in (0 : ℝ)..1, Real.sqrt (m.g ((segmentCurve g hab hstay).pos t)
      ((segmentCurve g hab hstay).vel t) ((segmentCurve g hab hstay).vel t))) =
      ∫ _ in (0 : ℝ)..1, Real.sqrt (m.g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2)) by
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg Real.sqrt (hconst t (by simpa [uIcc_of_le zero_le_one] using ht))]
  simp

omit [CompleteSpace E] in
theorem eventually_metric_speed_lower {m : MetricConnection E} {p : E}
    (hp : p ∈ m.domain) (hinner : ∀ v : E, m.g p v v = ‖v‖ ^ 2) :
    ∀ᶠ x in 𝓝 p, ∀ v, (1 / 2 : ℝ) * ‖v‖ ≤ Real.sqrt (m.g x v v) := by
  have hn : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ => ‖B‖) :=
    @continuous_norm (E →L[ℝ] E →L[ℝ] ℝ) inferInstance
  have hg : ContinuousAt m.g p := HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E)
    (F := E →L[ℝ] E →L[ℝ] ℝ) (m.deriv _ hp)
  have hc : ContinuousAt (fun x => ‖m.g x - m.g p‖) p :=
    hn.continuousAt.comp (hg.sub continuousAt_const)
  have h := hc.tendsto.eventually (Iio_mem_nhds (a := ‖m.g p - m.g p‖)
    (show ‖m.g p - m.g p‖ < (1 / 2 : ℝ) by rw [sub_self, @norm_zero (E →L[ℝ] E →L[ℝ] ℝ) inferInstance]; norm_num))
  filter_upwards [h] with x hx v
  have hv := (m.g x - m.g p).le_opNorm₂ v v
  simp only [ContinuousLinearMap.sub_apply, hinner, Real.norm_eq_abs, ← pow_two,
    ← mul_assoc] at hv
  have hm := mul_le_mul_of_nonneg_right (le_of_lt hx) (sq_nonneg ‖v‖)
  have hlow := (abs_le.mp hv).1
  have hpos : 0 ≤ m.g x v v := by nlinarith only [hm, hlow, sq_nonneg ‖v‖]
  rw [← Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) * ‖v‖ by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith only [hm, hlow, sq_nonneg ‖v‖])

set_option maxHeartbeats 2000000 in
/-- A single endpoint neighborhood works for ambient minimization. The
competitors here are all piecewise C¹ curves in the metric domain. -/
theorem eventually_segment_minimizes_of_speed_lower {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpsd : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    {k : ℝ} (hk : 0 < k)
    (hspeed : ∀ᶠ x in 𝓝 p, ∀ v, k * ‖v‖ ≤ Real.sqrt (m.g x v v)) :
    ∀ᶠ ab in 𝓝 (p, p), ∃ γ : ChartCurve m.domain ab.1 ab.2,
      ab ∈ g.segmentDomain ∧ γ.pos = g.segment ab ∧
        γ.length m.g = piecewiseLengthDistance m.g m.domain ab.1 ab.2 ∧
        (∀ W : PiecewiseCurve m.domain ab.1 ab.2, γ.length m.g ≤ W.length m.g) ∧
        ∀ W : ChartCurve m.domain ab.1 ab.2,
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
            (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
          W.length m.g = γ.length m.g → EqOn W.pos γ.pos (Icc 0 (1 : ℝ)) := by
  obtain ⟨R₀, hR₀, hB₀, hrad⟩ := exists_radialEnergy_neighborhood g hΓ hdom hp
  obtain ⟨σ, hσ, hσsub⟩ := Metric.mem_nhds_iff.mp hspeed
  have hV := (christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨K, S, hS, hL⟩ := hV.exists_lipschitzOnWith
  obtain ⟨τ, hτ, hτsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hS (inter_mem (g.source_open.mem_nhds g.rest_mem)
      (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (shortExponential_phase_stays_near g hS))))
  let R := min R₀ (min (σ / 2) (τ / 2))
  have hR : 0 < R := lt_min hR₀ (lt_min (half_pos hσ) (half_pos hτ))
  have hRσ : R < σ := ((min_le_left (σ / 2) (τ / 2)).trans'
    (min_le_right R₀ (min (σ / 2) (τ / 2)))).trans_lt (half_lt_self hσ)
  have hRτ : R < τ := ((min_le_right (σ / 2) (τ / 2)).trans'
    (min_le_right R₀ (min (σ / 2) (τ / 2)))).trans_lt (half_lt_self hτ)
  have hBB : closedBall p R ⊆ closedBall p R₀ := closedBall_subset_closedBall (min_le_left _ _)
  have hB : closedBall p R ⊆ m.domain := hBB.trans hB₀
  have hlower (x : E) (hx : x ∈ m.domain ∩ closedBall p R) (v : E) :
      k * ‖v‖ ≤ Real.sqrt (m.g x v v) :=
    hσsub (lt_of_le_of_lt hx.2 hRσ) v
  have hg : ContinuousOn m.g m.domain := fun x hx =>
    (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (m.deriv _ hx)).continuousWithinAt
  have hinv := endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)
  have hz := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz
  have hlim : Tendsto g.endpointChart.symm (𝓝 (p, p)) (𝓝 (p, (0 : E))) :=
    hz ▸ hinv.continuousAt.tendsto
  have hstay := hlim.eventually (g.stays_near m.domain (hdom.mem_nhds hp))
  let len (ab : E × E) := Real.sqrt (m.g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2))
  have hlc : ContinuousAt len (p, p) := by
    have hlog : ContinuousAt (fun ab : E × E => pairLog g ab.1 ab.2) (p, p) :=
      continuous_snd.continuousAt.comp hinv.continuousAt
    have hm : ContinuousAt (fun ab : E × E => m.g ab.1) (p, p) :=
      (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (m.deriv _ hp)).comp continuous_fst.continuousAt
    have h₁ : Continuous (fun z : (E →L[ℝ] E →L[ℝ] ℝ) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have h₂ : Continuous (fun z : (E →L[ℝ] ℝ) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact Real.continuous_sqrt.continuousAt.comp
      (h₂.continuousAt.comp ((h₁.continuousAt.comp (hm.prodMk hlog)).prodMk hlog))
  let cutoff := k*R/2
  have hcutoff : 0 < cutoff := half_pos (mul_pos hk hR)
  have hsmall : ∀ᶠ ab in 𝓝 (p, p), len ab < cutoff := by
    have h := hlc.tendsto
    have hzero : len (p, p) = 0 := by
      simp only [len, pairLog_self g g.segmentDomain_base, map_zero,
        ContinuousLinearMap.zero_apply, Real.sqrt_zero]
    rw [hzero] at h
    exact h.eventually (Iio_mem_nhds hcutoff)
  filter_upwards [ball_mem_nhds (p, p) (half_pos hR), hstay, hsmall] with ab hab hstay hshort
  have ha : dist ab.1 p < R / 2 := lt_of_le_of_lt (le_max_left _ _) hab
  have hb : dist ab.2 p < R / 2 := lt_of_le_of_lt (le_max_right _ _) hab
  have haB : ab.1 ∈ closedBall p R := (ha.trans (half_lt_self hR)).le
  have hbB : ab.2 ∈ closedBall p R := (hb.trans (half_lt_self hR)).le
  obtain ⟨radial, hrc, hr⟩ := hrad ab.1 (hBB haB)
  have hdomab := (hr ab.2 (hBB hbB)).1
  let γ := segmentCurve g hdomab hstay
  have hlen : γ.length m.g = len ab := length_segmentCurve g hdomab hstay
  have hcmp (W : PiecewiseCurve m.domain ab.1 ab.2) : γ.length m.g ≤ W.length m.g := by
    by_cases he : ∃ i : Fin W.n, ∃ t ∈ Icc (0 : ℝ) 1,
        R ≤ dist ((W.piece i).pos t) p
    · have hlong := W.exit_length_lower_bound hg hk.le
        hlower (show dist ab.1 p ≤ R from haB) he
      have H := mul_lt_mul_of_pos_left ha hk
      have Hs : len ab < k*R/2 := hshort
      linarith only [H, hlong, Hs, hlen]
    · let en := fun y => m.g ab.1 (pairLog g ab.1 y) (pairLog g ab.1 y)
      let f := fun y => Real.sqrt (en y)
      have hpart (i : Fin W.n) : f (W.point (i.val + 1)) - f (W.point i) ≤ (W.piece i).length m.g := by
        have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            (W.piece i).pos t ∈ closedBall p R₀ :=
          hBB (lt_of_not_ge (fun hn => he ⟨i, t, ht, hn⟩)).le
        let δ : ChartCurve (closedBall p R₀) (W.point i) (W.point (i.val + 1)) :=
          {W.piece i with mem := hmem}
        exact radialEnergy_change_le_length (hg.mono hB₀)
          (fun y hy => m.symmetric _ (hB₀ hy)) (fun y hy => hpsd _ (hB₀ hy))
          hrc (fun y hy => (hr y hy).2.1) (fun y hy => (hr y hy).2.2) δ
      have hstart : f ab.1 = 0 := by
        simp only [f, en, pairLog_self g (hr ab.1 (hBB haB)).1, map_zero,
          ContinuousLinearMap.zero_apply, Real.sqrt_zero]
      calc
        γ.length m.g = f ab.2 - f ab.1 := by rw [hlen, hstart, sub_zero]
        _ = ∑ i : Fin W.n, (f (W.point (i.val + 1)) - f (W.point i)) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => f (W.point (i + 1)) - f (W.point i)),
            Finset.sum_range_sub (fun i => f (W.point i)), W.finish, W.start]
        _ ≤ W.length m.g := Finset.sum_le_sum fun i _ => hpart i
  have hunique (W : ChartCurve m.domain ab.1 ab.2)
      (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
        (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t)
      (hWlen : W.length m.g = γ.length m.g) : EqOn W.pos γ.pos (Icc 0 (1 : ℝ)) := by
    have hinside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (W.pos t) p < R := by
      by_contra! ht'
      have hlong := AmbientChartDistance.ChartCurve.exit_length_lower_bound W hg
        hk.le hlower (show dist ab.1 p ≤ R from haB) ⟨t, ht, ht'⟩
      have H := mul_lt_mul_of_pos_left ha hk
      have Hs : len ab < k*R/2 := hshort
      linarith only [H, hlong, Hs, hlen, hWlen]
    have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        Real.sqrt (m.g (W.pos t) (W.vel t) (W.vel t)) = W.length m.g := by
      have hs' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
          m.g (W.pos u) (W.vel u) (W.vel u) = m.g (W.pos t) (W.vel t) (W.vel t) :=
        (m.geodesic_speed_sq W.mem W.deriv hW hu).trans (m.geodesic_speed_sq W.mem W.deriv hW ht).symm
      symm
      unfold ChartCurve.length
      calc
        _ = ∫ _ in (0 : ℝ)..1, Real.sqrt (m.g (W.pos t) (W.vel t) (W.vel t)) := by
          apply intervalIntegral.integral_congr
          intro u hu
          exact congrArg Real.sqrt (hs' u (by simpa [uIcc_of_le zero_le_one] using hu))
        _ = _ := by simp
    let phase (t : ℝ) := (W.pos t, W.vel t)
    have hphase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : phase t ∈ ball (p, (0 : E)) τ := by
      have hl := hlower _ ⟨W.mem ht, (hinside t ht).le⟩ (W.vel t)
      rw [hs t ht, hWlen, hlen] at hl
      change max (dist (W.pos t) p) (dist (W.vel t) 0) < τ
      rw [max_lt_iff, dist_zero_right]
      exact ⟨(hinside t ht).trans hRτ, ((mul_lt_mul_left hk).mp (hl.trans_lt (hshort.trans (half_lt_self (mul_pos hk hR))))).trans hRτ⟩
    have hseed := hτsub (hphase 0 (by simp))
    have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt phase (spray (christoffelAcceleration m.Γ) (phase t)) (Icc 0 1) t :=
      (W.deriv t ht).prodMk (hW t ht)
    have hODE := g.follows _ hseed.2.1
    have hpath : EqOn (g.path (phase 0)) phase (Icc 0 1) := by
      apply ODE_solution_unique_of_mem_Icc_right
        (v := fun _ => spray (christoffelAcceleration m.Γ)) (s := fun _ => S) (K := K)
        (fun _ _ => hL)
        (fun t ht => (hODE t ht).continuousWithinAt)
        (fun t ht => (hODE t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => hseed.2.2.2 t (Ico_subset_Icc_self ht))
        (fun t ht => (hder t ht).continuousWithinAt)
        (fun t ht => (hder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => (hτsub (hphase t (Ico_subset_Icc_self ht))).1)
      exact g.initial _ hseed.2.1
    have hpair : g.endpointChart (phase 0) = ab := by
      rw [g.endpointChart_apply, ShortExponential.endpoint, hpath (show (1 : ℝ) ∈ Icc 0 1 by simp)]
      exact Prod.ext W.start W.finish
    have hin := g.endpointChart.left_inv (show phase 0 ∈ g.endpointChart.source from hseed.2.2.1)
    rw [hpair] at hin
    intro t ht
    change W.pos t = (g.path (g.endpointChart.symm ab) t).1
    rw [hin]
    exact (congrArg Prod.fst (hpath ht)).symm
  refine ⟨γ, hdomab, rfl, ?_, hcmp, hunique⟩
  obtain ⟨W, hW⟩ := PiecewiseCurve.exists_one_piece γ m.g
  have hmem : γ.length m.g ∈ {l : ℝ | ∃ T : PiecewiseCurve m.domain ab.1 ab.2, T.length m.g = l} :=
    ⟨W, hW⟩
  apply le_antisymm
  · apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨W, rfl⟩
    exact hcmp W
  · exact csInf_le ⟨_, by rintro _ ⟨W, rfl⟩; exact hcmp W⟩ hmem

/-- Ambient minimization in coordinates normalized at the center. -/
theorem eventually_segment_minimizes {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpsd : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    (hinner : ∀ v : E, m.g p v v = ‖v‖ ^ 2) :
    ∀ᶠ ab in 𝓝 (p, p), ∃ γ : ChartCurve m.domain ab.1 ab.2,
      ab ∈ g.segmentDomain ∧ γ.pos = g.segment ab ∧
        γ.length m.g = piecewiseLengthDistance m.g m.domain ab.1 ab.2 ∧
        (∀ W : PiecewiseCurve m.domain ab.1 ab.2, γ.length m.g ≤ W.length m.g) ∧
        ∀ W : ChartCurve m.domain ab.1 ab.2,
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
            (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
          W.length m.g = γ.length m.g → EqOn W.pos γ.pos (Icc 0 (1 : ℝ)) :=
  eventually_segment_minimizes_of_speed_lower g hΓ hdom hp hpsd
    (by norm_num : (0 : ℝ) < 1 / 2) (eventually_metric_speed_lower hp hinner)

end KKM.ShortSegmentMinimization

#print axioms KKM.ShortSegmentMinimization.exists_radialEnergy_neighborhood

#print axioms KKM.ShortSegmentMinimization.eventually_segment_minimizes
