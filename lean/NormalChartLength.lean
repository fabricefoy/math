import InscribedBallContact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Local length comparison and first variation in a differentiable normal
chart. The chart carries Gauss's identity as an explicit input.
-/

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace KKM.NormalChartLength

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev MetricPairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] ℝ

private def times : Set ℝ := Icc 0 1

/-- A continuously differentiable chart curve, parametrized on [0,1]. -/
structure ChartCurve (U : Set E) (p q : E) where
  pos : ℝ → E
  vel : ℝ → E
  start : pos 0 = p
  finish : pos 1 = q
  mem : MapsTo pos times U
  deriv : ∀ t ∈ times, HasDerivWithinAt pos (vel t) times t
  vel_cont : ContinuousOn vel times

noncomputable def ChartCurve.length {U : Set E} {p q : E} (γ : ChartCurve U p q)
    (g : MetricPairing E) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ.pos t) (γ.vel t) (γ.vel t))

/-- The intrinsic length infimum for chart curves that stay in U. -/
noncomputable def chartDistance (g : MetricPairing E) (U : Set E) (p q : E) : ℝ :=
  sInf {l : ℝ | ∃ γ : ChartCurve U p q, γ.length g = l}

/-- Local inverse normal coordinates, with the Gauss identity for the
pullback of the metric. The norm at the center is the tangent norm. -/
structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  center : E
  radius : ℝ
  radius_pos : 0 < radius
  target : Set E
  target_open : IsOpen target
  g : MetricPairing E
  g_cont : ContinuousOn g target
  g_symm : ∀ y ∈ target, ∀ v w, g y v w = g y w v
  g_nonneg : ∀ y ∈ target, ∀ v, 0 ≤ g y v v
  exp : E → E
  log : E → E
  exp_zero : exp 0 = center
  exp_maps : MapsTo exp (Metric.ball 0 radius) target
  log_maps : MapsTo log target (Metric.ball 0 radius)
  left_inv : LeftInvOn log exp (Metric.ball 0 radius)
  right_inv : RightInvOn log exp target
  dexp : E → E →L[ℝ] E
  dlog : E → E →L[ℝ] E
  exp_deriv : ∀ v ∈ Metric.ball 0 radius, HasFDerivAt exp (dexp v) v
  log_deriv : ∀ y ∈ target, HasFDerivAt log (dlog y) y
  dexp_cont : ContinuousOn dexp (Metric.ball 0 radius)
  dlog_cont : ContinuousOn dlog target
  gauss : ∀ v ∈ Metric.ball 0 radius, ∀ w,
    g (exp v) (dexp v v) (dexp v w) = ⟪v, w⟫_ℝ

variable (c : Data E)

theorem Data.dexp_dlog {y : E} (hy : y ∈ c.target) (w : E) :
    c.dexp (c.log y) (c.dlog y w) = w := by
  have h := (c.exp_deriv _ (c.log_maps hy)).comp y (c.log_deriv y hy)
  have heq : (fun x => x) =ᶠ[𝓝 y] c.exp ∘ c.log := by
    filter_upwards [c.target_open.mem_nhds hy] with x hx
    exact (c.right_inv hx).symm
  have hmaps := (h.congr_of_eventuallyEq heq).unique (hasFDerivAt_id y)
  exact congrArg (fun v : E →L[ℝ] E => v w) hmaps

theorem Data.gauss_in_target {y : E} (hy : y ∈ c.target) (w : E) :
    c.g y (c.dexp (c.log y) (c.log y)) w = ⟪c.log y, c.dlog y w⟫_ℝ := by
  have h := c.gauss (c.log y) (c.log_maps hy) (c.dlog y w)
  rw [c.right_inv hy, c.dexp_dlog hy] at h
  exact h

/-- A Cauchy-Schwarz bound with a positive regularization in the radial
denominator. It also applies at a zero radial vector. -/
private theorem regularized_pairing_le {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (x v : E) {a : ℝ} (ha : 0 < a) (hax : B x x ≤ a ^ 2) :
    B x v / a ≤ Real.sqrt (B v v) := by
  let b := B x v
  have hterm := hp (a ^ 2 • v - b • x)
  have hbx : B v x = b := hs v x
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hbx, show B x v = b from rfl] at hterm
  have hm := mul_le_mul_of_nonneg_left hax (sq_nonneg b)
  have hscaled : 0 ≤ a ^ 2 * (a ^ 2 * B v v - b ^ 2) := by nlinarith only [hterm, hm]
  have hsq : b ^ 2 ≤ a ^ 2 * B v v := by
    by_contra! hh
    exact (not_lt_of_ge hscaled) (mul_neg_of_pos_of_neg (sq_pos_of_pos ha) (sub_neg.mpr hh))
  rw [div_le_iff₀ ha]
  by_contra! hb
  have hroot := Real.sqrt_nonneg (B v v)
  have hh := mul_nonneg hroot ha.le
  have hlt := mul_self_lt_mul_self hh hb
  have heq := Real.sq_sqrt (hp v)
  nlinarith only [hlt, hsq, congrArg (fun v : ℝ => a ^ 2 * v) heq]

set_option maxHeartbeats 700000 in
/-- A squared radius whose derivative is the metric pairing with a radial
field controls length on every differentiable piece. This form allows the
inner product at the center to vary with the starting point. -/
theorem radialEnergy_change_le_length {U : Set E} {g : MetricPairing E}
    (hg : ContinuousOn g U) (hs : ∀ y ∈ U, ∀ v w, g y v w = g y w v)
    (hp : ∀ y ∈ U, ∀ v, 0 ≤ g y v v)
    {energy : E → ℝ} {radial : E → E} (hr : ContinuousOn radial U)
    (he : ∀ y ∈ U, HasFDerivAt energy ((2 : ℝ) • g y (radial y)) y)
    (henergy : ∀ y ∈ U, g y (radial y) (radial y) = energy y)
    {p q : E} (γ : ChartCurve U p q) :
    Real.sqrt (energy q) - Real.sqrt (energy p) ≤ γ.length g := by
  have hpos : ContinuousOn γ.pos times := fun t ht => (γ.deriv t ht).continuousWithinAt
  have hgc := hg.comp hpos γ.mem
  have hrφ := hr.comp hpos γ.mem
  have hec : ContinuousOn energy U := fun y hy => (he y hy).continuousAt.continuousWithinAt
  have hpc : ContinuousOn (fun t => energy (γ.pos t)) times := hec.comp hpos γ.mem
  let speed (t : ℝ) := Real.sqrt (g (γ.pos t) (γ.vel t) (γ.vel t))
  have hsc : ContinuousOn speed times :=
    Real.continuous_sqrt.comp_continuousOn ((hgc.clm_apply γ.vel_cont).clm_apply γ.vel_cont)
  have henergy_nonneg (t : ℝ) (ht : t ∈ times) : 0 ≤ energy (γ.pos t) := by
    rw [← henergy _ (γ.mem ht)]
    exact hp _ (γ.mem ht) _
  have hεbound (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (energy q + ε ^ 2) - Real.sqrt (energy p + ε ^ 2) ≤ γ.length g := by
    let f (t : ℝ) := Real.sqrt (energy (γ.pos t) + ε ^ 2)
    let df (t : ℝ) := g (γ.pos t) (radial (γ.pos t)) (γ.vel t) / f t
    have hfpos (t : ℝ) (ht : t ∈ times) : 0 < f t :=
      Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (henergy_nonneg t ht) (sq_pos_of_pos hε))
    have hfc : ContinuousOn f times :=
      Real.continuous_sqrt.comp_continuousOn (hpc.add continuousOn_const)
    have hdfc : ContinuousOn df times :=
      ((hgc.clm_apply hrφ).clm_apply γ.vel_cont).div hfc (fun t ht => (hfpos t ht).ne')
    have hderiv (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt f (df t) times t := by
      have hd := (he _ (γ.mem ht)).comp_hasDerivWithinAt t (γ.deriv t ht)
      have hroot := (hd.add_const (ε ^ 2)).sqrt
        (add_pos_of_nonneg_of_pos (henergy_nonneg t ht) (sq_pos_of_pos hε)).ne'
      convert hroot using 1
      change g (γ.pos t) (radial (γ.pos t)) (γ.vel t) / f t =
        (2 * g (γ.pos t) (radial (γ.pos t)) (γ.vel t)) / (2 * f t)
      field_simp [(hfpos t ht).ne']
      ring
    have hle (t : ℝ) (ht : t ∈ times) : df t ≤ speed t := by
      apply regularized_pairing_le (hs _ (γ.mem ht)) (hp _ (γ.mem ht)) _ _ (hfpos t ht)
      rw [henergy _ (γ.mem ht), show f t ^ 2 = energy (γ.pos t) + ε ^ 2 from
        Real.sq_sqrt (add_nonneg (henergy_nonneg t ht) (sq_nonneg ε))]
      exact le_add_of_nonneg_right (sq_nonneg ε)
    have hint : IntervalIntegrable df volume 0 1 := hdfc.intervalIntegrable_of_Icc zero_le_one
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hfc
      (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)) hint
    have hh := intervalIntegral.integral_mono_on zero_le_one hint
      (hsc.intervalIntegrable_of_Icc zero_le_one) hle
    rw [hFTC] at hh
    simpa only [f, γ.start, γ.finish, ChartCurve.length, speed] using hh
  let fε (ε : ℝ) := Real.sqrt (energy q + ε ^ 2) - Real.sqrt (energy p + ε ^ 2)
  have hcε : ContinuousAt fε 0 := by fun_prop [fε]
  have hlim : Tendsto fε (𝓝[>] 0) (𝓝 (Real.sqrt (energy q) - Real.sqrt (energy p))) := by
    simpa [fε] using hcε.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hεbound ε hε

private theorem nonnegative_length {U : Set E} {p q : E} (γ : ChartCurve U p q)
    (g : MetricPairing E) : 0 ≤ γ.length g := by
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)

set_option maxHeartbeats 700000 in
/-- Length controls the change in distance from the chart center across
any continuously differentiable piece. -/
theorem Data.radial_distance_change_le_length {p q : E} (γ : ChartCurve c.target p q) :
    ‖c.log q‖ - ‖c.log p‖ ≤ γ.length c.g := by
  let energy (q : E) := ‖c.log q‖ ^ 2
  let radial (q : E) := c.dexp (c.log q) (c.log q)
  have hlog : ContinuousOn c.log c.target :=
    fun q hq => (c.log_deriv q hq).continuousAt.continuousWithinAt
  have hrad : ContinuousOn radial c.target :=
    (c.dexp_cont.comp hlog c.log_maps).clm_apply hlog
  have he (q : E) (hq : q ∈ c.target) : HasFDerivAt energy ((2 : ℝ) • c.g q (radial q)) q := by
    convert (c.log_deriv q hq).norm_sq using 1
    ext w
    simp only [two_smul ℝ, two_nsmul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply, radial, c.gauss_in_target hq w]
  have hr (q : E) (hq : q ∈ c.target) : c.g q (radial q) (radial q) = energy q := by
    have h := c.gauss (c.log q) (c.log_maps hq) (c.log q)
    rwa [c.right_inv hq, real_inner_self_eq_norm_sq] at h
  simpa [energy, Real.sqrt_sq (norm_nonneg _)] using
    radialEnergy_change_le_length c.g_cont c.g_symm c.g_nonneg hrad he hr γ

theorem Data.length_lower_bound {q : E} (γ : ChartCurve c.target c.center q) :
    ‖c.log q‖ ≤ γ.length c.g := by
  have hlog0 : c.log c.center = 0 := c.exp_zero ▸ c.left_inv (Metric.mem_ball_self c.radius_pos)
  simpa only [hlog0, norm_zero, sub_zero] using c.radial_distance_change_le_length γ

/-- The comparison extends by telescoping to finitely many C¹ pieces. -/
theorem Data.piecewise_length_lower_bound {n : ℕ} (x : ℕ → E) (hx : x 0 = c.center)
    (pieces : ∀ i : Fin n, ChartCurve c.target (x i) (x (i.val + 1))) :
    ‖c.log (x n)‖ ≤ ∑ i : Fin n, (pieces i).length c.g := by
  have hlog0 : c.log c.center = 0 := c.exp_zero ▸ c.left_inv (Metric.mem_ball_self c.radius_pos)
  calc
    ‖c.log (x n)‖ = ∑ i : Fin n, (‖c.log (x (i.val + 1))‖ - ‖c.log (x i)‖) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ‖c.log (x (i + 1))‖ - ‖c.log (x i)‖),
        Finset.sum_range_sub (fun i => ‖c.log (x i)‖)]
      simp only [hx, hlog0, norm_zero, sub_zero]
    _ ≤ _ := Finset.sum_le_sum fun i _ => c.radial_distance_change_le_length (pieces i)

/-- The radial path has exactly the base tangent norm as its length. -/
noncomputable def Data.radialCurve {q : E} (hq : q ∈ c.target) : ChartCurve c.target c.center q := by
  let v := c.log q
  have hv : v ∈ Metric.ball 0 c.radius := c.log_maps hq
  have hrad (t : ℝ) (ht : t ∈ times) : t • v ∈ Metric.ball 0 c.radius := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  refine ⟨fun t => c.exp (t • v), fun t => c.dexp (t • v) v, ?_, ?_,
    fun t ht => c.exp_maps (hrad t ht), ?_, ?_⟩
  · simp [c.exp_zero]
  · simp [v, c.right_inv hq]
  · intro t ht
    have hd : HasDerivAt (fun t : ℝ => t • v) v t := by
      simpa [id_eq] using (hasDerivAt_id t).smul_const v
    exact ((c.exp_deriv _ (hrad t ht)).comp_hasDerivAt t hd).hasDerivWithinAt
  · exact (c.dexp_cont.comp
      ((continuous_id.smul continuous_const).continuousOn) hrad).clm_apply continuousOn_const

theorem Data.radialCurve_length {q : E} (hq : q ∈ c.target) :
    (c.radialCurve hq).length c.g = ‖c.log q‖ := by
  let v := c.log q
  have hv : v ∈ Metric.ball 0 c.radius := c.log_maps hq
  unfold ChartCurve.length
  calc
    _ = ∫ _ in (0 : ℝ)..1, ‖v‖ := by
      apply intervalIntegral.integral_congr_ae
      exact Filter.Eventually.of_forall fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        have hrad : t • v ∈ Metric.ball 0 c.radius := by
          rw [Metric.mem_ball, dist_zero_right] at hv ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
        have hg := c.gauss (t • v) hrad v
        rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_left,
          real_inner_self_eq_norm_sq, smul_eq_mul] at hg
        have hh := mul_left_cancel₀ ht.1.ne' hg
        change Real.sqrt (c.g (c.exp (t • v)) (c.dexp (t • v) v) (c.dexp (t • v) v)) = ‖v‖
        rw [hh, Real.sqrt_sq_eq_abs, abs_norm]
    _ = ‖c.log q‖ := by simp [v, intervalIntegral.integral_const]

/-- Radial paths minimize length among continuously differentiable paths
in the chart. -/
theorem Data.distance_eq_norm {q : E} (hq : q ∈ c.target) :
    chartDistance c.g c.target c.center q = ‖c.log q‖ := by
  have hw : ‖c.log q‖ ∈ {l : ℝ | ∃ γ : ChartCurve c.target c.center q, γ.length c.g = l} :=
    ⟨c.radialCurve hq, c.radialCurve_length hq⟩
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨γ, rfl⟩; exact nonnegative_length γ c.g⟩ hw
  · apply le_csInf ⟨_, hw⟩
    rintro _ ⟨γ, rfl⟩
    exact c.length_lower_bound γ

/-- The derivative of the squared intrinsic chart distance is twice the
metric pairing with the terminal radial velocity. -/
theorem Data.squared_distance_first_variation {q : E} (hq : q ∈ c.target) :
    HasFDerivAt (fun y => chartDistance c.g c.target c.center y ^ 2)
      ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) q := by
  have h := (c.log_deriv q hq).norm_sq
  have hlin : 2 • (innerSL ℝ (c.log q)).comp (c.dlog q) =
      (2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q)) := by
    ext w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply]
    rw [c.gauss_in_target hq]
    norm_num [smul_eq_mul, nsmul_eq_mul]
  rw [hlin] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [c.target_open.mem_nhds hq] with y hy
  rw [c.distance_eq_norm hy]

/-- The first-variation covector points strictly downhill along the
reverse radial velocity at every point other than the center. -/
theorem Data.first_variation_negative {q : E} (hq : q ∈ c.target) (hne : q ≠ c.center) :
    ∃ w, ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) w < 0 := by
  let v := c.log q
  let V := c.dexp v v
  have hv : v ≠ 0 := by
    intro hz
    apply hne
    calc
      q = c.exp v := (c.right_inv hq).symm
      _ = c.center := by rw [hz, c.exp_zero]
  have hg := c.gauss v (c.log_maps hq) v
  rw [c.right_inv hq, real_inner_self_eq_norm_sq] at hg
  refine ⟨-V, ?_⟩
  change (2 : ℝ) * c.g q V (-V) < 0
  rw [map_neg, show c.g q V V = ‖v‖ ^ 2 from hg]
  exact mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hv)))

/-- Supply both first-variation inputs of the inscribed-ball contact
theorem once the chart length distance agrees locally with the ambient
metric distance. The ball is centered at the origin of this normal chart;
the cone chart is centered at the point of contact. -/
theorem Data.inscribedBall_contact {M : Type*} [PseudoMetricSpace M]
    {chart : E → M} {center : M} {r : ℝ} {q : E} {exp log : E → E} {Q : Set E}
    (hq : q ∈ c.target) (hne : q ≠ c.center)
    (hcompare : (fun x => dist (chart x) center ^ 2) =ᶠ[𝓝 0]
      fun x => chartDistance c.g c.target c.center (q + x) ^ 2)
    (hexp0 : exp 0 = 0) (hlog0 : log 0 = 0)
    (hexp : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0)
    (hradial : ∀ y ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log y) ∈ Q)
    (htangent : dist (chart 0) center = r)
    (hinside : ∀ᶠ x in 𝓝 0, chart x ∈ Metric.ball center r → x ∈ Q)
    (hconv : Convex ℝ (KKM.PositiveTangentCone.positiveLogCone log Q))
    (hproper : KKM.PositiveTangentCone.positiveLogCone log Q ≠ univ) :
    KKM.PositiveTangentCone.positiveLogCone log Q =
      {w | ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) w ≤ 0} := by
  have hTrans : HasFDerivAt (fun x : E => q + x) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_add q
  have hD : HasFDerivAt (fun y => chartDistance c.g c.target c.center y ^ 2)
      ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) (q + (0 : E)) := by
    simpa only [add_zero] using c.squared_distance_first_variation hq
  have hD' := hD.comp 0 hTrans
  have hderiv : HasFDerivAt (fun x => dist (chart x) center ^ 2)
      ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) 0 := by
    apply HasFDerivAt.congr_of_eventuallyEq _ hcompare
    simpa only [ContinuousLinearMap.comp_id] using hD'
  exact KKM.PositiveTangentCone.inscribedBall_contact hexp0 hlog0 hexp hlog hradial
    htangent hderiv (c.first_variation_negative hq hne) hinside hconv hproper

/-- Translation gives the Euclidean normal chart for the same length and
first-variation argument. -/
noncomputable def euclideanChart (p : E) {r : ℝ} (hr : 0 < r) : Data E where
  center := p
  radius := r
  radius_pos := hr
  target := Metric.ball p r
  target_open := Metric.isOpen_ball
  g := fun _ => innerSL ℝ
  g_cont := continuousOn_const
  g_symm := fun _ _ _ _ => real_inner_comm _ _
  g_nonneg := fun _ _ _ => real_inner_self_nonneg
  exp := fun v => v + p
  log := fun q => q - p
  exp_zero := zero_add _
  exp_maps := fun v hv => by simpa [Metric.mem_ball, dist_eq_norm] using hv
  log_maps := fun q hq => by simpa [Metric.mem_ball, dist_eq_norm] using hq
  left_inv := fun v _ => add_sub_cancel_right v p
  right_inv := fun q _ => sub_add_cancel q p
  dexp := fun _ => ContinuousLinearMap.id ℝ E
  dlog := fun _ => ContinuousLinearMap.id ℝ E
  exp_deriv := fun v _ => (hasFDerivAt_id v).add_const p
  log_deriv := fun q _ => (hasFDerivAt_id q).sub_const p
  dexp_cont := continuousOn_const
  dlog_cont := continuousOn_const
  gauss := fun _ _ _ => rfl

theorem euclidean_chartDistance (p : E) {r : ℝ} (hr : 0 < r) {q : E}
    (hq : q ∈ Metric.ball p r) :
    chartDistance (euclideanChart p hr).g (Metric.ball p r) p q = dist q p := by
  simpa only [dist_eq_norm, euclideanChart] using (euclideanChart p hr).distance_eq_norm hq

end KKM.NormalChartLength

#print axioms KKM.NormalChartLength.Data.piecewise_length_lower_bound
#print axioms KKM.NormalChartLength.Data.distance_eq_norm
#print axioms KKM.NormalChartLength.Data.squared_distance_first_variation
#print axioms KKM.NormalChartLength.Data.inscribedBall_contact


#print axioms KKM.NormalChartLength.euclidean_chartDistance

#print axioms KKM.NormalChartLength.radialEnergy_change_le_length
