import NormalChartLength

/-! Locality of the piecewise C¹ length distance in a coordinate domain. -/

open Filter Metric MeasureTheory Set
open scoped Topology

namespace KKM.AmbientChartDistance

open KKM.NormalChartLength

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A truncated, affinely reparametrized curve, with its original
endpoint at zero. -/
def cutCurve {U W : Set E} {p q : E} (γ : ChartCurve U p q)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hW : MapsTo γ.pos (Icc 0 a) W) :
    ChartCurve W p (γ.pos a) := by
  have hmap : MapsTo (fun t : ℝ => t * a) (Icc 0 1) (Icc 0 a) := by
    intro t ht
    exact ⟨mul_nonneg ht.1 ha.1, mul_le_of_le_one_left ha.1 ht.2⟩
  have hmap' : MapsTo (fun t : ℝ => t * a) (Icc 0 1) (Icc 0 1) :=
    hmap.mono_right (Icc_subset_Icc_right ha.2)
  refine ⟨fun t => γ.pos (t * a), fun t => a • γ.vel (t * a), ?_, ?_,
    fun t ht => hW (hmap ht), ?_, ?_⟩
  · simpa only [zero_mul] using γ.start
  · simp only [one_mul]
  · intro t ht
    have hda : HasDerivWithinAt (fun t : ℝ => t * a) a (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).mul_const a).hasDerivWithinAt
    exact (γ.deriv _ (hmap' ht)).scomp t hda hmap'
  · exact continuousOn_const.smul (γ.vel_cont.comp
      ((continuous_id.mul continuous_const).continuousOn) hmap')

theorem prefix_length_le {U W : Set E} {p q : E}
    (γ : ChartCurve U p q) {g : MetricPairing E} (hg : ContinuousOn g U)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hW : MapsTo γ.pos (Icc 0 a) W) :
    (cutCurve γ ha hW).length g ≤ γ.length g := by
  let speed (t : ℝ) := Real.sqrt (g (γ.pos t) (γ.vel t) (γ.vel t))
  have hcont : ContinuousOn speed (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      (((hg.comp (fun t ht => (γ.deriv t ht).continuousWithinAt) γ.mem).clm_apply
        γ.vel_cont).clm_apply γ.vel_cont)
  have hexact : (cutCurve γ ha hW).length g = ∫ t in (0 : ℝ)..a, speed t := by
    change (∫ t in (0 : ℝ)..1,
      Real.sqrt (g (γ.pos (t * a)) (a • γ.vel (t * a)) (a • γ.vel (t * a)))) =
      ∫ t in (0 : ℝ)..a, speed t
    calc
      _ = ∫ t in (0 : ℝ)..1, a * speed (t * a) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [speed, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [Real.sqrt_mul (mul_nonneg ha.1 ha.1), ← pow_two, Real.sqrt_sq ha.1]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        simpa only [smul_eq_mul, zero_mul, one_mul] using
          (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) speed a)
  have h₁ : IntervalIntegrable speed volume 0 a :=
    (hcont.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
  have h₂ : IntervalIntegrable speed volume a 1 :=
    (hcont.mono (Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2
  rw [hexact]
  change (∫ t in (0 : ℝ)..a, speed t) ≤ ∫ t in (0 : ℝ)..1, speed t
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha.2
    (fun _ _ => Real.sqrt_nonneg _))

/-- If a continuous real function starts below a level and reaches it,
its first hitting time bounds the whole prefix by that level. -/
private theorem first_hit {f : ℝ → ℝ} {R : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hstart : f 0 < R)
    (hreaches : ∃ t ∈ Icc 0 1, R ≤ f t) :
    ∃ a ∈ Icc 0 (1 : ℝ), f a = R ∧ ∀ t ∈ Icc 0 a, f t ≤ R := by
  let S := {t ∈ Icc (0 : ℝ) 1 | f t = R}
  have hS : IsCompact S := by
    let K : Set ℝ := Icc 0 1
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    have hfc : Continuous (fun t : K => f t) := continuousOn_iff_continuous_restrict.mp hf
    have hh : IsCompact ((fun t : K => f t) ⁻¹' ({R} : Set ℝ)) :=
      (isClosed_singleton.preimage hfc).isCompact
    have himg := hh.image continuous_subtype_val
    convert himg using 1
    ext t
    constructor
    · intro ht
      exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
    · rintro ⟨t, hfr, rfl⟩
      exact ⟨t.property, hfr⟩
  obtain ⟨t, ht, htx⟩ := hreaches
  have hs : S.Nonempty := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1
      (hf.mono (Icc_subset_Icc_right ht.2)) ⟨hstart.le, htx⟩
    exact ⟨s, Icc_subset_Icc_right ht.2 hs, hfs⟩
  obtain ⟨a, ha, hleast⟩ := hS.exists_isLeast hs
  refine ⟨a, ha.1, ha.2, ?_⟩
  intro s hs
  by_contra! hfs
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hs.1
    (hf.mono (Icc_subset_Icc_right (hs.2.trans ha.1.2))) ⟨hstart.le, hfs.le⟩
  have hau := hleast (show u ∈ S from ⟨⟨hu.1, hu.2.trans (hs.2.trans ha.1.2)⟩, hfu⟩)
  have hsa : s = a := le_antisymm hs.2 (hau.trans hu.2)
  exact (hsa ▸ hfs).ne' ha.2

/-- A potential which agrees with radial distance near the center and
is capped by the same positive number outside the trapping ball. -/
private noncomputable def cappedRadius (c : Data E) (R r : ℝ) (q : E) : ℝ := by
  classical
  exact if q ∈ ball c.center R then min r ‖c.log q‖ else r

private theorem cappedRadius_le (c : Data E) (R r : ℝ) (q : E) :
    cappedRadius c R r q ≤ r := by
  unfold cappedRadius
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- A curve can increase the capped radius by at most its length, even
if it exits the chart. The first exit from the trapping ball already
costs the increase up to the cap. -/
private theorem cappedRadius_change_le_curve_length (c : Data E) {U : Set E}
    (hg : ContinuousOn c.g U) {R r : ℝ}
    (hR : closedBall c.center R ⊆ c.target)
    (hboundary : ∀ q, dist q c.center = R → r ≤ ‖c.log q‖)
    {p q : E} (γ : ChartCurve U p q) :
    cappedRadius c R r q - cappedRadius c R r p ≤ γ.length c.g := by
  classical
  have hl : 0 ≤ γ.length c.g := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => Real.sqrt_nonneg _)
  by_cases hp : p ∈ ball c.center R
  · rw [show cappedRadius c R r p = min r ‖c.log p‖ from if_pos hp]
    by_cases hpr : r ≤ ‖c.log p‖
    · rw [min_eq_left hpr]
      exact (sub_nonpos.mpr (cappedRadius_le c R r q)).trans hl
    rw [min_eq_right (le_of_not_ge hpr)]
    let f (t : ℝ) := dist (γ.pos t) c.center
    have hpcont : ContinuousOn γ.pos (Icc 0 1) :=
      fun t ht => (γ.deriv t ht).continuousWithinAt
    have hf : ContinuousOn f (Icc 0 1) := (continuous_id.dist continuous_const : Continuous (fun x : E => dist x c.center)).comp_continuousOn hpcont
    by_cases hstay : ∀ t ∈ Icc (0 : ℝ) 1, f t < R
    · have hmap : MapsTo γ.pos (Icc 0 1) c.target :=
        fun t ht => hR (le_of_lt (hstay t ht))
      let δ : ChartCurve c.target p q := {γ with mem := hmap}
      have hq : q ∈ ball c.center R := by
        simpa only [f, γ.finish] using hstay 1 ⟨zero_le_one, le_rfl⟩
      rw [show cappedRadius c R r q = min r ‖c.log q‖ from if_pos hq]
      exact (sub_le_sub_right (min_le_right _ _) _).trans (c.radial_distance_change_le_length δ)
    · push_neg at hstay
      have hstart : f 0 < R := by simpa only [f, γ.start] using hp
      obtain ⟨a, ha, hfa, hprefix⟩ := first_hit hf hstart hstay
      have hmap : MapsTo γ.pos (Icc 0 a) c.target := fun t ht => hR (hprefix t ht)
      have hh := c.radial_distance_change_le_length (cutCurve γ ha hmap)
      exact ((sub_le_sub_right ((cappedRadius_le c R r q).trans (hboundary _ hfa)) _).trans hh).trans
        (prefix_length_le γ hg ha hmap)
  · rw [show cappedRadius c R r p = r from if_neg hp]
    exact (sub_nonpos.mpr (cappedRadius_le c R r q)).trans hl

/-- A finite concatenation of continuously differentiable paths in the
ambient coordinate domain. -/
structure PiecewiseCurve (U : Set E) (p q : E) where
  n : ℕ
  point : ℕ → E
  start : point 0 = p
  finish : point n = q
  piece : ∀ i : Fin n, ChartCurve U (point i) (point (i.val + 1))

noncomputable def PiecewiseCurve.length {U : Set E} {p q : E}
    (γ : PiecewiseCurve U p q) (g : MetricPairing E) : ℝ :=
  ∑ i : Fin γ.n, (γ.piece i).length g

private theorem PiecewiseCurve.length_nonneg {U : Set E} {p q : E}
    (γ : PiecewiseCurve U p q) (g : MetricPairing E) : 0 ≤ γ.length g :=
  Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => Real.sqrt_nonneg _)

theorem PiecewiseCurve.exists_one_piece {U : Set E} {p q : E}
    (γ : ChartCurve U p q) (g : MetricPairing E) : ∃ Q : PiecewiseCurve U p q, Q.length g = γ.length g := by
  let x (i : ℕ) := if i = 0 then p else q
  let piece (i : Fin 1) : ChartCurve U (x i) (x (i.val + 1)) := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    simpa [x] using γ
  let Q : PiecewiseCurve U p q := ⟨1, x, by simp [x], by simp [x], piece⟩
  refine ⟨Q, ?_⟩
  change (∑ i : Fin 1, (piece i).length g) = γ.length g
  rw [Fin.sum_univ_one]
  rfl

/-- The length distance allows all piecewise C¹ competitors in U. -/
noncomputable def piecewiseLengthDistance (g : MetricPairing E) (U : Set E) (p q : E) : ℝ :=
  sInf {l : ℝ | ∃ γ : PiecewiseCurve U p q, γ.length g = l}

private theorem PiecewiseCurve.cappedRadius_change_le_length {U : Set E}
    (c : Data E) (hg : ContinuousOn c.g U) {R r : ℝ}
    (hR : closedBall c.center R ⊆ c.target)
    (hboundary : ∀ q, dist q c.center = R → r ≤ ‖c.log q‖)
    {p q : E} (γ : PiecewiseCurve U p q) :
    cappedRadius c R r q - cappedRadius c R r p ≤ γ.length c.g := by
  calc
    _ = ∑ i : Fin γ.n, (cappedRadius c R r (γ.point (i.val + 1)) -
          cappedRadius c R r (γ.point i)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => cappedRadius c R r (γ.point (i + 1)) -
        cappedRadius c R r (γ.point i)), Finset.sum_range_sub (fun i => cappedRadius c R r (γ.point i)),
        γ.finish, γ.start]
    _ ≤ _ := Finset.sum_le_sum fun i _ => cappedRadius_change_le_curve_length c hg hR hboundary (γ.piece i)

/-- The chart distance agrees locally with the piecewise C¹ length
distance of a larger coordinate domain. All lengths use the same metric. -/
theorem piecewiseLengthDistance_eq_chartDistance (c : Data E) {U : Set E}
    (hsub : c.target ⊆ U) (hg : ContinuousOn c.g U) :
    ∀ᶠ q in 𝓝 c.center, q ∈ c.target ∧
      piecewiseLengthDistance c.g U c.center q = chartDistance c.g c.target c.center q := by
  have hcenter : c.center ∈ c.target := c.exp_zero ▸ c.exp_maps (mem_ball_self c.radius_pos)
  have hlog₀ : c.log c.center = 0 := c.exp_zero ▸ c.left_inv (mem_ball_self c.radius_pos)
  obtain ⟨S, hS, hSsub⟩ := Metric.mem_nhds_iff.mp (c.target_open.mem_nhds hcenter)
  let R := S / 2
  have hR : 0 < R := half_pos hS
  have hclosed : closedBall c.center R ⊆ c.target :=
    (closedBall_subset_ball (half_lt_self hS)).trans hSsub
  have hexp : ContinuousAt c.exp 0 := (c.exp_deriv 0 (mem_ball_self c.radius_pos)).continuousAt
  have hevent : ∀ᶠ v in 𝓝 (0 : E), c.exp v ∈ ball c.center R := by
    apply hexp.tendsto.eventually
    rw [c.exp_zero]
    exact ball_mem_nhds _ hR
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp hevent
  have hboundary (q : E) (hq : dist q c.center = R) : r ≤ ‖c.log q‖ := by
    by_contra! hlt
    have hv : c.log q ∈ ball (0 : E) r := by simpa only [mem_ball, dist_zero_right] using hlt
    have hsmall : c.exp (c.log q) ∈ ball c.center R := hin hv
    have hh : q ∈ c.target := hclosed (mem_closedBall.mpr hq.le)
    rw [c.right_inv hh, mem_ball, hq] at hsmall
    exact (lt_irrefl _ hsmall)
  have hlog : ContinuousAt c.log c.center := (c.log_deriv c.center hcenter).continuousAt
  have hsmall : ∀ᶠ q in 𝓝 c.center, c.log q ∈ ball (0 : E) r := by
    apply hlog.tendsto.eventually
    rw [hlog₀]
    exact ball_mem_nhds _ hr
  filter_upwards [ball_mem_nhds c.center hR, hsmall] with q hq hqlog
  have hq' : q ∈ c.target := hclosed (ball_subset_closedBall hq)
  refine ⟨hq', ?_⟩
  rw [c.distance_eq_norm hq']
  have hlq : cappedRadius c R r q = ‖c.log q‖ := by
    rw [cappedRadius, if_pos hq, min_eq_right]
    exact (show ‖c.log q‖ < r by simpa only [mem_ball, dist_zero_right] using hqlog).le
  have hl₀ : cappedRadius c R r c.center = 0 := by
    rw [cappedRadius, if_pos (mem_ball_self hR), hlog₀, norm_zero, min_eq_right hr.le]
  let γ : ChartCurve U c.center q := {c.radialCurve hq' with
    mem := fun t ht => hsub ((c.radialCurve hq').mem ht)}
  obtain ⟨Q, hQ⟩ := PiecewiseCurve.exists_one_piece γ c.g
  have hlen : Q.length c.g = ‖c.log q‖ := hQ.trans (c.radialCurve_length hq')
  have hw : ‖c.log q‖ ∈ {l : ℝ | ∃ Q : PiecewiseCurve U c.center q, Q.length c.g = l} := ⟨Q, hlen⟩
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨W, rfl⟩; exact W.length_nonneg c.g⟩ hw
  · apply le_csInf ⟨_, hw⟩
    rintro _ ⟨W, rfl⟩
    simpa only [hlq, hl₀, sub_zero] using W.cappedRadius_change_le_length c hg hclosed hboundary

/-- First variation of squared distance for all sufficiently near
endpoints, with competitors in the larger coordinate domain. -/
theorem squared_piecewiseLengthDistance_first_variation (c : Data E) {U : Set E}
    (hsub : c.target ⊆ U) (hg : ContinuousOn c.g U) :
    ∀ᶠ q in 𝓝 c.center,
      HasFDerivAt (fun y => piecewiseLengthDistance c.g U c.center y ^ 2)
        ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) q := by
  have h := piecewiseLengthDistance_eq_chartDistance c hsub hg
  filter_upwards [h, eventually_eventually_nhds.mpr h] with q hq hnear
  apply (c.squared_distance_first_variation hq.1).congr_of_eventuallyEq
  exact hnear.mono fun y hy => congrArg (fun d : ℝ => d ^ 2) hy.2

section UniformExit

variable [CompleteSpace E]

theorem coordinate_displacement_le_length {U : Set E} {p q : E}
    (γ : ChartCurve U p q) {g : MetricPairing E} (hg : ContinuousOn g U)
    {k : ℝ} (hk : 0 ≤ k)
    (hlower : ∀ x ∈ U, ∀ v, k * ‖v‖ ≤ Real.sqrt (g x v v)) :
    k * dist q p ≤ γ.length g := by
  have hp : ContinuousOn γ.pos (Icc 0 1) := fun t ht => (γ.deriv t ht).continuousWithinAt
  have hent := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hp
    (fun t ht => (γ.deriv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩))
    (γ.vel_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [γ.start, γ.finish] at hent
  let speed (t : ℝ) := Real.sqrt (g (γ.pos t) (γ.vel t) (γ.vel t))
  have hc : ContinuousOn speed (Icc 0 1) := Real.continuous_sqrt.comp_continuousOn
    (((hg.comp hp γ.mem).clm_apply γ.vel_cont).clm_apply γ.vel_cont)
  have hkn : ContinuousOn (fun t => k * ‖γ.vel t‖) (Icc 0 1) :=
    continuousOn_const.mul γ.vel_cont.norm
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hkn.intervalIntegrable_of_Icc zero_le_one)
    (hc.intervalIntegrable_of_Icc zero_le_one) (fun t ht => hlower _ (γ.mem ht) _)
  rw [intervalIntegral.integral_const_mul] at hm
  rw [dist_eq_norm, ← hent]
  exact (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one) hk).trans hm

private theorem chart_coordinate_cap_change_le {U : Set E} {p q c : E} {g : MetricPairing E}
    (γ : ChartCurve U p q) (hg : ContinuousOn g U) {R k : ℝ} (hk : 0 ≤ k)
    (hlower : ∀ x ∈ U ∩ closedBall c R, ∀ v, k * ‖v‖ ≤ Real.sqrt (g x v v)) :
    k * (min R (dist q c) - min R (dist p c)) ≤ γ.length g := by
  have hn : 0 ≤ γ.length g := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => Real.sqrt_nonneg _)
  by_cases hp : dist p c < R
  · rw [min_eq_right hp.le]
    let f (t : ℝ) := dist (γ.pos t) c
    have hf : ContinuousOn f (Icc 0 1) := (continuous_id.dist continuous_const).comp_continuousOn
      (fun t ht => (γ.deriv t ht).continuousWithinAt)
    by_cases hex : ∃ t ∈ Icc (0 : ℝ) 1, R ≤ f t
    · obtain ⟨a, ha, hfa, hprefix⟩ := first_hit hf (by simpa [f, γ.start] using hp) hex
      have hm : MapsTo γ.pos (Icc 0 a) (U ∩ closedBall c R) :=
        fun t ht => ⟨γ.mem (Icc_subset_Icc_right ha.2 ht), hprefix t ht⟩
      have hcut := coordinate_displacement_le_length (cutCurve γ ha hm) (hg.mono inter_subset_left) hk hlower
      have htri := dist_triangle (γ.pos a) p c
      change dist (γ.pos a) c = R at hfa
      rw [hfa] at htri
      have hle : min R (dist q c) - dist p c ≤ dist (γ.pos a) p :=
        (sub_le_sub_right (min_le_left _ _) _).trans (sub_le_iff_le_add.mpr htri)
      exact (mul_le_mul_of_nonneg_left hle hk).trans (hcut.trans (prefix_length_le γ hg ha hm))
    · have hm : MapsTo γ.pos (Icc 0 1) (U ∩ closedBall c R) := by
        intro t ht
        exact ⟨γ.mem ht, (lt_of_not_ge fun h => hex ⟨t, ht, h⟩).le⟩
      let δ : ChartCurve (U ∩ closedBall c R) p q := {γ with mem := hm}
      have htri := dist_triangle q p c
      have hle : min R (dist q c) - dist p c ≤ dist q p :=
        (sub_le_sub_right (min_le_right _ _) _).trans (sub_le_iff_le_add.mpr htri)
      exact (mul_le_mul_of_nonneg_left hle hk).trans
        (coordinate_displacement_le_length δ (hg.mono inter_subset_left) hk hlower)
  · rw [min_eq_left (le_of_not_gt hp)]
    exact (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (min_le_left _ _))).trans hn

/-- The same first-exit cost for a single differentiable chart curve. -/
theorem ChartCurve.exit_length_lower_bound {U : Set E} {p q c : E} {g : MetricPairing E}
    (γ : ChartCurve U p q) (hg : ContinuousOn g U) {R k : ℝ} (hk : 0 ≤ k)
    (hlower : ∀ x ∈ U ∩ closedBall c R, ∀ v, k * ‖v‖ ≤ Real.sqrt (g x v v))
    (hp : dist p c ≤ R)
    (hex : ∃ t ∈ Icc (0 : ℝ) 1, R ≤ dist (γ.pos t) c) :
    k * (R - dist p c) ≤ γ.length g := by
  obtain ⟨t, ht, hy⟩ := hex
  have hm : MapsTo γ.pos (Icc 0 t) U := fun s hs => γ.mem (Icc_subset_Icc_right ht.2 hs)
  have hpart := chart_coordinate_cap_change_le (cutCurve γ ht hm) hg hk hlower
  rw [min_eq_left hy, min_eq_right hp] at hpart
  exact hpart.trans (prefix_length_le γ hg ht hm)

private theorem PiecewiseCurve.coordinate_cap_change_le {U : Set E} {p q c : E}
    {g : MetricPairing E} (γ : PiecewiseCurve U p q) (hg : ContinuousOn g U)
    {R k : ℝ} (hk : 0 ≤ k)
    (hlower : ∀ x ∈ U ∩ closedBall c R, ∀ v, k * ‖v‖ ≤ Real.sqrt (g x v v)) :
    k * (min R (dist q c) - min R (dist p c)) ≤ γ.length g := by
  let ρ (x : E) := k * min R (dist x c)
  calc
    _ = ρ q - ρ p := mul_sub _ _ _
    _ = ∑ i : Fin γ.n, (ρ (γ.point (i.val + 1)) - ρ (γ.point i)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ρ (γ.point (i + 1)) - ρ (γ.point i)),
        Finset.sum_range_sub (fun i => ρ (γ.point i)), γ.finish, γ.start]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [ρ, ← mul_sub] using chart_coordinate_cap_change_le (γ.piece i) hg hk hlower

/-- Any piecewise competitor reaching the boundary of a coordinate ball
already pays the radial gap from its starting point. Coercivity is used
only on the closed ball, even when pieces extend outside it. -/
theorem PiecewiseCurve.exit_length_lower_bound {U : Set E} {p q c : E}
    {g : MetricPairing E} (γ : PiecewiseCurve U p q) (hg : ContinuousOn g U)
    {R k : ℝ} (hk : 0 ≤ k)
    (hlower : ∀ x ∈ U ∩ closedBall c R, ∀ v, k * ‖v‖ ≤ Real.sqrt (g x v v))
    (hp : dist p c ≤ R)
    (hex : ∃ i : Fin γ.n, ∃ t ∈ Icc (0 : ℝ) 1, R ≤ dist ((γ.piece i).pos t) c) :
    k * (R - dist p c) ≤ γ.length g := by
  obtain ⟨i, t, ht, hdist⟩ := hex
  let pre : PiecewiseCurve U p (γ.point i) :=
    ⟨i, γ.point, γ.start, rfl, fun j => γ.piece ⟨j, j.isLt.trans i.isLt⟩⟩
  have hpre := pre.coordinate_cap_change_le hg hk hlower
  let part := cutCurve (γ.piece i) ht (fun s hs => (γ.piece i).mem (Icc_subset_Icc_right ht.2 hs))
  have hpart := chart_coordinate_cap_change_le part hg hk hlower
  have hlen := prefix_length_le (γ.piece i) hg ht
    (fun s hs => (γ.piece i).mem (Icc_subset_Icc_right ht.2 hs))
  classical
  let l (j : ℕ) := if hj : j < γ.n then (γ.piece ⟨j, hj⟩).length g else 0
  have hl (j : Fin γ.n) : l j = (γ.piece j).length g := dif_pos j.isLt
  have hn (j : ℕ) : 0 ≤ l j := by
    unfold l
    split
    · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    · rfl
  have hpre_eq : pre.length g = ∑ j ∈ Finset.range i.val, l j := by
    rw [← Fin.sum_univ_eq_sum_range l, PiecewiseCurve.length]
    exact Finset.sum_congr rfl fun j _ => (hl ⟨j, j.isLt.trans i.isLt⟩).symm
  have hsum : pre.length g + (γ.piece i).length g ≤ γ.length g := by
    rw [hpre_eq, ← hl i, ← Finset.sum_range_succ, PiecewiseCurve.length]
    simp_rw [← hl, Fin.sum_univ_eq_sum_range l]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt) (fun j _ _ => hn j)
  rw [min_eq_right hp] at hpre
  rw [min_eq_left hdist] at hpart
  linarith only [hpre, hpart, hlen, hsum]

end UniformExit

end KKM.AmbientChartDistance

#print axioms KKM.AmbientChartDistance.piecewiseLengthDistance_eq_chartDistance
#print axioms KKM.AmbientChartDistance.squared_piecewiseLengthDistance_first_variation

#print axioms KKM.AmbientChartDistance.PiecewiseCurve.exit_length_lower_bound
