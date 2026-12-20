import FinslerActionComparison
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Topology.MetricSpace.Thickening

/-! Approximation of absolutely continuous paths in their integral representation. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology Interval NNReal ENNReal

namespace KKM.FinslerAction

open KKM.QuarticFinslerThickness (Time t₀ t₁ time time_eq)
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An absolutely continuous path on the unit interval, in the integral
characterization with its integrable velocity. Values of the velocity
outside the interval play no role. -/
structure ACCurve (u v : E) where
  position : Path E
  velocity : ℝ → E
  integrable : IntervalIntegrable velocity volume 0 1
  start : position t₀ = u
  finish : position t₁ = v
  primitive : ∀ t : Time, position t = u + ∫ s in (0 : ℝ)..(t : ℝ), velocity s

def ACCurve.length {u v : E} (c : ACCurve u v) (L : E → E → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (2*L (c.position (time t)) (c.velocity t))

/-- Continuous linear maps preserve the integral description of a path. -/
def ACCurve.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : E} (c : ACCurve u v) (A : E →L[ℝ] F) : ACCurve (A u) (A v) where
  position := ⟨fun t => A (c.position t), A.continuous.comp c.position.continuous⟩
  velocity := A ∘ c.velocity
  integrable := ⟨A.integrable_comp c.integrable.1,A.integrable_comp c.integrable.2⟩
  start := congrArg A c.start
  finish := congrArg A c.finish
  primitive t := by
    change A (c.position t) = A u + ∫ s in (0 : ℝ)..(t : ℝ), A (c.velocity s)
    rw [c.primitive,A.map_add,A.intervalIntegral_comp_comm]
    exact c.integrable.mono_set (by
      rw [uIcc_of_le t.2.1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right t.2.2)

/-- The stored velocity is the ordinary derivative almost everywhere on
the interior of the interval. -/
theorem ACCurve.ae_hasDerivAt {u v : E} (c : ACCurve u v) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      HasDerivAt (c.position ∘ time) (c.velocity t) t := by
  let f := (Icc (0 : ℝ) 1).indicator c.velocity
  have hf : Integrable f volume := integrable_indicator_iff measurableSet_Icc |>.mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp c.integrable)
  letI : IsUnifLocDoublingMeasure (volume : Measure ℝ) := by
    refine ⟨⟨2, Eventually.of_forall fun r x => ?_⟩⟩
    simp only [Real.volume_closedBall]
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  have hAE := IsUnifLocDoublingMeasure.ae_tendsto_average volume hf.locallyIntegrable 1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hAE.filter_mono ae_restrict_le] with t ht hDiff
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  let w (s : ℝ) := (t+s)/2
  let ρ (s : ℝ) := |s-t|/2
  have hρ : Tendsto ρ (𝓝[≠] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hcont : Continuous ρ := ((continuous_id.sub continuous_const).abs.div_const 2)
    refine ⟨by simpa [ρ] using (hcont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hs))
  have hmem (s : ℝ) : t ∈ closedBall (w s) (1*ρ s) := by
    rw [mem_closedBall,Real.dist_eq,one_mul,show t-w s = -(s-t)/2 by dsimp [w]; ring,
      abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfval : f t = c.velocity t := indicator_of_mem ht' _
  rw [hasDerivAt_iff_tendsto_slope,← hfval]
  apply (hDiff w ρ hρ (Eventually.of_forall hmem)).congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hst hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have htime (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (time x : ℝ) = x :=
    congrArg Subtype.val (time_eq hx)
  have hvel (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IntervalIntegrable c.velocity volume 0 x :=
    c.integrable.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have hsub : (c.position ∘ time) s - (c.position ∘ time) t =
      ∫ x in t..s, c.velocity x := by
    simp only [Function.comp_apply, c.primitive, htime _ hs', htime _ ht',add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hvel t ht')
      ((hvel t ht').symm.trans (hvel s hs'))]
    abel
  have hball : closedBall (w s) (ρ s) = [[t,s]] := by
    rw [Real.closedBall_eq_Icc]
    rcases le_total t s with h | h
    · rw [uIcc_of_le h]
      simp only [ρ,w,abs_of_nonneg (sub_nonneg.mpr h)]
      ring_nf
    · rw [uIcc_of_ge h]
      simp only [ρ,w,abs_of_nonpos (sub_nonpos.mpr h)]
      ring_nf
  have hsubI : [[t,s]] ⊆ Icc (0 : ℝ) 1 := by
    rcases le_total t s with h | h
    · rw [uIcc_of_le h]
      exact Icc_subset_Icc ht'.1 hs'.2
    · rw [uIcc_of_ge h]
      exact Icc_subset_Icc hs'.1 ht'.2
  have hval : (volume.restrict (closedBall (w s) (ρ s))).real univ = |s-t| := by
    rw [Measure.real,Measure.restrict_apply_univ, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
    dsimp [ρ]
    ring
  rw [average_eq,hval,hball]
  simp only [slope_fun_def,vsub_eq_sub,hsub]
  rw [setIntegral_congr_fun measurableSet_uIcc (fun x hx => indicator_of_mem (hsubI hx) _)]
  rcases lt_or_gt_of_ne (show s ≠ t from hst) with h | h
  · rw [uIcc_of_ge h.le,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_ge h.le,
      abs_of_neg (sub_neg.mpr h),inv_neg,neg_smul,smul_neg]
  · rw [uIcc_of_le h.le,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h.le,
      abs_of_pos (sub_pos.mpr h)]

/-- The integral-model length is the usual integral of the Finsler
speed of the almost-everywhere derivative. -/
theorem ACCurve.length_eq_integral_deriv {u v : E} (c : ACCurve u v) (L : E → E → ℝ) :
    c.length L = ∫ t in (0 : ℝ)..1,
      Real.sqrt (2*L (c.position (time t)) (deriv (c.position ∘ time) t)) := by
  unfold ACCurve.length
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [c.ae_hasDerivAt] with t ht
  rw [ht.deriv]

/-- A differentiable curve has the same length in the integral model. -/
def Curve.toAC {u v : E} (c : Curve u v) : ACCurve u v where
  position := c.position
  velocity := c.velocity ∘ time
  integrable := (continuous_extend c.velocity).intervalIntegrable _ _
  start := c.start
  finish := c.finish
  primitive t := by
    change c.position t = u + ∫ s in (0 : ℝ)..(t : ℝ), c.velocity (time s)
    rw [primitive_eq_sub c.deriv t,c.start,add_comm,sub_add_cancel]

@[simp] theorem Curve.toAC_length {u v : E} (c : Curve u v) (L : E → E → ℝ) :
    c.toAC.length L = c.length L := rfl

private def primitiveCurve (u : E) {v : E} (V : ℝ → E) (hV : Continuous V)
    (he : u+(∫ s in (0 : ℝ)..1, V s) = v) : Curve u v where
  position := ⟨fun t : Time => u+∫ s in (0 : ℝ)..(t : ℝ), V s,
    (continuous_const.add (intervalIntegral.continuous_primitive
      hV.intervalIntegrable 0)).comp continuous_subtype_val⟩
  velocity := ⟨fun t : Time => V t,hV.comp continuous_subtype_val⟩
  start := by simp [t₀]
  finish := he
  deriv t ht := by
    have H := (intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
      (hV.intervalIntegrable _ _) (hV.stronglyMeasurableAtFilter _ _) hV.continuousAt).const_add u
    change HasDerivWithinAt (fun x => u+∫ s in (0 : ℝ)..(time x : ℝ), V s)
      (V (time t)) (Icc 0 1) t
    have ht' : (time t : ℝ) = t := congrArg Subtype.val (time_eq ht)
    rw [ht']
    apply H.hasDerivWithinAt.congr
    · intro x hx
      rw [show (time x : ℝ) = x from congrArg Subtype.val (time_eq hx)]
    · rw [ht']

/-- Approximate the velocity in L¹, correct its integral by a constant, and
integrate. This preserves both endpoints and gives uniform convergence of
the paths with the same error bound. -/
theorem ACCurve.approximate {u v : E} (c : ACCurve u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Curve u v,
      (∫ t in (0 : ℝ)..1, ‖d.velocity (time t)-c.velocity t‖) ≤ ε ∧
      ∀ t : Time, dist (d.position t) (c.position t) ≤ ε := by
  let g := c.velocity
  have hg : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp c.integrable
  obtain ⟨f,hf,_⟩ := hg.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hfc : Continuous (f : ℝ → E) := f.continuous
  have hdif : IntervalIntegrable (fun t => f t-g t) volume 0 1 :=
    (hfc.intervalIntegrable _ _).sub c.integrable
  have hf' : (∫ t in (0 : ℝ)..1, ‖f t-g t‖) ≤ ε/2 := by
    rw [integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    simpa only [norm_sub_rev] using hf
  let e := ∫ t in (0 : ℝ)..1, g t-f t
  have he : ‖e‖ ≤ ε/2 := by
    apply (intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one).trans
    simpa only [norm_sub_rev] using hf'
  let V (t : ℝ) := f t+e
  have hV : Continuous V := hfc.add continuous_const
  have hEnd : u+(∫ t in (0 : ℝ)..1, V t) = v := by
    have hfI := hfc.intervalIntegrable (μ := volume) 0 1
    have hc₁ := c.primitive t₁
    rw [c.finish] at hc₁
    change v = u + ∫ t in (0 : ℝ)..1, g t at hc₁
    rw [hc₁]
    change u+(∫ t in (0 : ℝ)..1, f t+e) = _
    rw [intervalIntegral.integral_add hfI (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const,sub_zero,one_smul]
    dsimp [e]
    rw [intervalIntegral.integral_sub c.integrable hfI]
    abel
  let d : Curve u v := primitiveCurve u V hV hEnd
  have dpos (t : Time) : d.position t = u+∫ s in (0 : ℝ)..(t : ℝ), V s := rfl
  have dvel (t : Time) : d.velocity t = V t := rfl
  have hdiff : IntervalIntegrable (fun t => V t-g t) volume 0 1 :=
    (hV.intervalIntegrable _ _).sub c.integrable
  have herr : (∫ t in (0 : ℝ)..1, ‖V t-g t‖) ≤ ε := by
    have hpt (t : ℝ) : ‖V t-g t‖ ≤ ‖f t-g t‖+‖e‖ := by
      rw [show V t-g t=f t-g t+e by dsimp [V]; abel]
      exact norm_add_le _ _
    have H := intervalIntegral.integral_mono (μ := volume) zero_le_one hdiff.norm
      (hdif.norm.add (continuous_const.intervalIntegrable _ _)) hpt
    rw [intervalIntegral.integral_add hdif.norm (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const,sub_zero,one_smul] at H
    linarith
  refine ⟨d,?_ ,?_⟩
  · simp_rw [dvel]
    apply le_trans _ herr
    apply le_of_eq
    apply integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change ‖V (time t : ℝ)-c.velocity t‖ = ‖V t-g t‖
    rw [show (time t : ℝ) = t from congrArg Subtype.val (time_eq ht)]
  · intro t
    rw [dist_eq_norm,dpos,c.primitive,add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hV.intervalIntegrable _ _) (c.integrable.mono_set
        (by rw [uIcc_of_le t.2.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right t.2.2))]
    exact ((intervalIntegral.norm_integral_le_integral_norm (μ := volume) t.2.1).trans
      (integral_mono_interval le_rfl t.2.1 t.2.2 (Eventually.of_forall fun _ => norm_nonneg _)
        hdiff.norm)).trans herr

private def rate (L : E → E → ℝ) (p : E × E) : ℝ := Real.sqrt (2*L p.1 p.2)

omit [CompleteSpace E] in
private theorem rate_hom {L : E → E → ℝ}
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    (x v : E) (s : ℝ) (hs : 0 ≤ s) : rate L (x,s • v) = s*rate L (x,v) := by
  simp only [rate,hHom]
  rw [show 2*(s^2*L x v) = s^2*(2*L x v) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hs]

section Proper

variable [ProperSpace E]

omit [CompleteSpace E] in
private theorem rate_bound {L : E → E → ℝ} {K : Set E}
    (hK : IsCompact K) (hF : Continuous (rate L)) (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v) :
    ∃ B > (0 : ℝ), ∀ x ∈ K, ∀ v, rate L (x,v) ≤ B*‖v‖ := by
  let P := K ×ˢ closedBall (0 : E) (1 : ℝ)
  have hP : IsCompact P := hK.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun x hx v => ?_⟩
  by_cases hv : v=0
  · subst v
    have H := rate_hom hHom x (0 : E) 0 (le_rfl : (0 : ℝ) ≤ 0)
    simpa using H.le
  let w := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : w ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall,dist_zero_right]
    simp [w,norm_smul,abs_of_pos (inv_pos.mpr hn),hn.ne']
  have he : ‖v‖ • w = v := by simp [w,smul_smul,hn.ne']
  have H := hC (x,w) ⟨hx,hw⟩
  rw [Real.norm_eq_abs] at H
  have hW := (le_abs_self _).trans (H.trans (le_max_right (1:ℝ) C))
  calc
    _ = ‖v‖ * rate L (x,w) := by rw [← rate_hom hHom x w ‖v‖ hn.le,he]
    _ ≤ ‖v‖ * max 1 C := mul_le_mul_of_nonneg_left hW hn.le
    _ = _ := mul_comm _ _

omit [CompleteSpace E] in
/-- A continuous degree-two energy gives integrable speed on any
absolutely continuous path. -/
theorem ACCurve.speed_integrable {u v : E} (c : ACCurve u v) {L : E → E → ℝ}
    (hL : Continuous (fun p : E × E => L p.1 p.2))
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v) :
    IntervalIntegrable (fun t => Real.sqrt (2*L (c.position (time t)) (c.velocity t)))
      volume 0 1 := by
  have hF : Continuous (rate L) := (continuous_const.mul hL).sqrt
  obtain ⟨C,hC,hb⟩ := rate_bound (isCompact_range c.position.continuous) hF hHom
  let g (t : ℝ) := rate L (c.position (time t),c.velocity t)
  change IntervalIntegrable g volume 0 1
  apply (c.integrable.norm.const_mul C).mono_fun
  · have hv : AEStronglyMeasurable c.velocity (volume.restrict (Ι (0 : ℝ) 1)) := by
      simpa only [uIoc_of_le zero_le_one] using c.integrable.aestronglyMeasurable
    exact hF.comp_aestronglyMeasurable
      ((continuous_extend c.position).aestronglyMeasurable.prodMk hv)
  · apply Eventually.of_forall
    intro t
    change ‖rate L (c.position (time t),c.velocity t)‖ ≤ ‖C*‖c.velocity t‖‖
    rw [Real.norm_of_nonneg (show 0 ≤ rate L _ from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ C*‖c.velocity t‖)]
    exact hb _ (mem_range_self _) _

omit [CompleteSpace E] in
private theorem uniform_rate_estimate {L : E → E → ℝ} {K : Set E}
    (hK : IsCompact K) (hF : Continuous (rate L)) (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    {α : ℝ} (hα : 0 < α) :
    ∃ δ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → ∀ v w,
      |rate L (x,v)-rate L (y,w)| ≤ α*(‖v‖+‖w‖)+B*‖v-w‖ := by
  obtain ⟨C,hC,hCbound⟩ := rate_bound hK hF hHom
  let P := K ×ˢ closedBall (0 : E) (1 : ℝ)
  have hP : IsCompact P := hK.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.uniformContinuousOn_of_continuous hF.continuousOn) α hα
  refine ⟨δ,hδ,C/δ,div_pos hC hδ,fun x hx y hy hxy v w => ?_⟩
  let m := ‖v‖+‖w‖
  by_cases hm : m=0
  · have hv : v=0 := norm_eq_zero.mp (by dsimp [m] at hm; linarith [norm_nonneg w,norm_nonneg v])
    have hw : w=0 := norm_eq_zero.mp (by dsimp [m] at hm; linarith [norm_nonneg w,norm_nonneg v])
    have h₀ (z : E) : rate L (z,0) = 0 := by simpa using rate_hom hHom z (0 : E) 0 (le_rfl : (0 : ℝ) ≤ 0)
    simp [hv,hw,h₀]
  · have hm' : 0 < m := lt_of_le_of_ne (by dsimp [m]; positivity) (Ne.symm hm)
    let V := m⁻¹ • v
    let W := m⁻¹ • w
    have hball (z : E) (hz : ‖z‖ ≤ m) : m⁻¹ • z ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm')]
      exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hm'.le)).trans_eq (inv_mul_cancel₀ hm)
    have hV : V ∈ closedBall (0 : E) 1 := hball v (le_add_of_nonneg_right (norm_nonneg _))
    have hW : W ∈ closedBall (0 : E) 1 := hball w (le_add_of_nonneg_left (norm_nonneg _))
    by_cases hvel : dist V W < δ
    · have H : |rate L (x,V)-rate L (y,W)| < α :=
        by
          simpa only [Real.dist_eq] using hUC (x,V) ⟨hx,hV⟩ (y,W) ⟨hy,hW⟩
            (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨hxy,hvel⟩)
      have hv : m • V = v := by simp [V,smul_smul,hm]
      have hw : m • W = w := by simp [W,smul_smul,hm]
      rw [← hv,← hw,rate_hom hHom x V m hm'.le,rate_hom hHom y W m hm'.le,
        ← mul_sub,abs_mul,abs_of_pos hm',hv,hw]
      exact (mul_le_mul_of_nonneg_left H.le hm'.le).trans
        (by dsimp [m]; linarith [show 0 ≤ C/δ*‖v-w‖ by positivity])
    · have H : δ*m ≤ ‖v-w‖ := by
        have h := le_of_not_gt hvel
        rw [dist_eq_norm,show V-W=m⁻¹ • (v-w) by rw [smul_sub],norm_smul,
          Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm'),← div_eq_inv_mul] at h
        exact (le_div_iff₀ hm').mp h
      have h₀ : |rate L (x,v)-rate L (y,w)| ≤ C*m := by
        apply (abs_sub_le _ 0 _).trans
        have hn (p : E × E) : 0 ≤ rate L p := Real.sqrt_nonneg _
        rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hn _),abs_of_nonneg (hn _)]
        exact (add_le_add (hCbound x hx v) (hCbound y hy w)).trans_eq (by dsimp [m]; ring)
      have HH := mul_le_mul_of_nonneg_left H (div_nonneg hC.le hδ.le)
      rw [show C/δ*(δ*m)=C*m by field_simp; ring] at HH
      exact h₀.trans (HH.trans (le_add_of_nonneg_left (mul_nonneg hα.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))))

/-- Uniform position approximation and L¹ velocity approximation give
convergence of length in a fixed open comparison ball. -/
theorem ACCurve.approximate_length {u v : E} (c : ACCurve u v) {o : E} {r : ℝ}
    (hc : range c.position ⊆ ball o r) {L : E → E → ℝ}
    (hL : Continuous (fun p : E × E => L p.1 p.2))
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Curve u v, range d.position ⊆ ball o r ∧
      |d.length L-c.length L| < ε ∧ ∀ t : Time, dist (d.position t) (c.position t) < ε := by
  let K := closedBall o r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : Continuous (rate L) := (continuous_const.mul hL).sqrt
  obtain ⟨s,hs,hsub⟩ := (isCompact_range c.position.continuous).exists_thickening_subset_open
    isOpen_ball hc
  let M := ∫ t in (0 : ℝ)..1, ‖c.velocity t‖
  have hM : 0 ≤ M := integral_nonneg_of_forall zero_le_one fun _ => norm_nonneg _
  let α := ε/(4*(2*M+1))
  have hα : 0 < α := div_pos hε (by linarith)
  obtain ⟨δ,hδ,B,hB,hest⟩ := uniform_rate_estimate hK hF hHom hα
  let β := min 1 (min (s/2) (min (δ/2) (min (ε/2) (ε/(4*B)))))
  have hβ : 0 < β := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hβs : β ≤ s/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ' : β ≤ min (δ/2) (min (ε/2) (ε/(4*B))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d,hvel,hpos⟩ := c.approximate hβ
  have hd : range d.position ⊆ ball o r := by
    rintro _ ⟨t,rfl⟩
    exact hsub (mem_thickening_iff.mpr ⟨c.position t,mem_range_self t,
      (hpos t).trans_lt (hβs.trans_lt (by linarith))⟩)
  let f (t : ℝ) := rate L (d.position (time t),d.velocity (time t))
  let g (t : ℝ) := rate L (c.position (time t),c.velocity t)
  have hfc : Continuous f := hF.comp ((continuous_extend d.position).prodMk
    (continuous_extend d.velocity))
  have hgi : IntervalIntegrable g volume 0 1 := c.speed_integrable hL hHom
  let k (t : ℝ) := ‖d.velocity (time t)-c.velocity t‖
  have hki : IntervalIntegrable k volume 0 1 :=
    (((continuous_extend d.velocity).intervalIntegrable _ _).sub c.integrable).norm
  have hsize : (∫ t in (0 : ℝ)..1, ‖d.velocity (time t)‖+‖c.velocity t‖) ≤ 2*M+1 := by
    have hpt (t : ℝ) : ‖d.velocity (time t)‖+‖c.velocity t‖ ≤ k t+2*‖c.velocity t‖ := by
      have H := norm_add_le (d.velocity (time t)-c.velocity t) (c.velocity t)
      rw [sub_add_cancel] at H
      dsimp [k]
      linarith
    have H := intervalIntegral.integral_mono (μ := volume) zero_le_one
      (((continuous_extend d.velocity).norm.intervalIntegrable _ _).add c.integrable.norm)
      (hki.add (c.integrable.norm.const_mul 2)) hpt
    rw [intervalIntegral.integral_add hki (c.integrable.norm.const_mul 2),
      intervalIntegral.integral_const_mul] at H
    change (∫ t in (0 : ℝ)..1, k t) ≤ β at hvel
    change (∫ t in (0 : ℝ)..1, ‖d.velocity (time t)‖+‖c.velocity t‖) ≤
      (∫ t in (0 : ℝ)..1, k t)+2*M at H
    have hβ₁ : β ≤ 1 := min_le_left _ _
    linarith only [H,hvel,hβ₁]
  have hpt (t : ℝ) : |f t-g t| ≤
      α*(‖d.velocity (time t)‖+‖c.velocity t‖)+B*k t :=
    hest _ (ball_subset_closedBall (hd (mem_range_self _))) _
      (ball_subset_closedBall (hc (mem_range_self _)))
      ((hpos _).trans_lt ((hβ'.trans (min_le_left _ _)).trans_lt (by linarith))) _ _
  have hsumi := ((continuous_extend d.velocity).norm.intervalIntegrable (μ := volume) 0 1).add
    c.integrable.norm
  have H := intervalIntegral.integral_mono (μ := volume) zero_le_one
    (((hfc.intervalIntegrable _ _).sub hgi).norm)
    ((hsumi.const_mul α).add (hki.const_mul B)) hpt
  rw [intervalIntegral.integral_add (hsumi.const_mul α) (hki.const_mul B),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  have hα' : α*(2*M+1)=ε/4 := by dsimp [α]; field_simp; ring
  have hB' : B*β ≤ ε/4 := by
    calc
      _ ≤ B*(ε/(4*B)) := mul_le_mul_of_nonneg_left
        (hβ'.trans ((min_le_right _ _).trans (min_le_right _ _))) hB.le
      _ = _ := by field_simp; ring
  refine ⟨d,hd,?_,fun t => (hpos t).trans_lt
    ((hβ'.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hε))⟩
  change |(∫ t in (0 : ℝ)..1, f t)-(∫ t in (0 : ℝ)..1, g t)| < ε
  rw [← intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) hgi,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one).trans_lt
  have H₁ := mul_le_mul_of_nonneg_left hsize hα.le
  have H₂ := mul_le_mul_of_nonneg_left hvel hB.le
  change (∫ t in (0 : ℝ)..1, ‖f t-g t‖) ≤
    α*(∫ t in (0 : ℝ)..1, ‖d.velocity (time t)‖+‖c.velocity t‖)+
      B*(∫ t in (0 : ℝ)..1, ‖d.velocity (time t)-c.velocity t‖) at H
  linarith only [H,H₁,H₂,hα',hB',hε]

/-- The smooth action estimate passes to all integrable-velocity
competitors, preserving uniqueness of the minimizing image. -/
theorem length_minimizer_for_AC_of_image_estimate {u v : E} (c : Curve u v) {o : E} {r : ℝ}
    {L : E → E → ℝ} (hL : Continuous (fun p : E × E => L p.1 p.2))
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    (hmin : ∀ d : Curve u v, range d.position ⊆ ball o r →
      c.length L ≤ d.length L ∧ ImageEstimate L c d)
    (p : ACCurve u v) (hp : range p.position ⊆ ball o r) :
    c.length L ≤ p.length L ∧
      (c.length L = p.length L → range c.position = range p.position) := by
  have hle : c.length L ≤ p.length L := by
    by_contra h
    have hlt := lt_of_not_ge h
    obtain ⟨d,hd,hclose,_⟩ := p.approximate_length hp hL hHom
      (half_pos (sub_pos.mpr hlt))
    have h := (abs_lt.mp hclose).2
    linarith only [h,(hmin d hd).1,hlt]
  refine ⟨hle,fun he => ?_⟩
  have hlen : 0 ≤ c.length L :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => Real.sqrt_nonneg _
  have hclose (η : ℝ) (hη : 0 < η) :
      ∃ d e : Curve u v, range e.position = range d.position ∧
        (∀ t : Time, dist (c.position t) (e.position t) ≤ η/2) ∧
        ∀ t : Time, dist (d.position t) (p.position t) < η/2 := by
    let ε := min 1 (min (η/2) (η^2/(64*(c.length L+1))))
    have hε : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hη)
      (div_pos (sq_pos_of_pos hη) (by linarith)))
    have hε₁ : ε ≤ 1 := min_le_left _ _
    have hε₂ : ε ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε₃ : ε*(64*(c.length L+1)) ≤ η^2 :=
      (le_div_iff₀ (by linarith : 0 < 64*(c.length L+1))).mp
        ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨d,hd,hdL,hdp⟩ := p.approximate_length hp hL hHom hε
    obtain ⟨e,he',hce⟩ := (hmin d hd).2 ε hε
    refine ⟨d,e,he',fun t => ?_,fun t => (hdp t).trans_le hε₂⟩
    have hd₀ : 0 ≤ d.length L :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => Real.sqrt_nonneg _
    have hd₁ : d.length L+ε ≤ c.length L+2*ε := by
      have H := (abs_lt.mp hdL).2
      linarith
    have H := (hce t).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (pow_le_pow_left₀ (by positivity) hd₁ 2) _) (by norm_num))
    have hSq : dist (c.position t) (e.position t)^2 ≤ (η/2)^2 := by
      nlinarith only [H,hε₃,mul_le_mul_of_nonneg_left hε₁ hε.le]
    exact le_of_not_gt (fun h => (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (half_pos hη).le (by decide)))
  have hC : IsClosed (range c.position) := (isCompact_range c.position.continuous).isClosed
  have hP : IsClosed (range p.position) := (isCompact_range p.position.continuous).isClosed
  apply Subset.antisymm
  · rintro x ⟨t,rfl⟩
    rw [← hP.closure_eq,Metric.mem_closure_iff]
    intro η hη
    obtain ⟨d,e,he',hce,hdp⟩ := hclose η hη
    have hd : e.position t ∈ range d.position := he' ▸ mem_range_self t
    obtain ⟨s,hs⟩ := hd
    refine ⟨p.position s,mem_range_self s,?_⟩
    have H := dist_triangle (c.position t) (e.position t) (p.position s)
    rw [← hs] at H
    have H' : dist (c.position t) (d.position s) ≤ η/2 := hs.symm ▸ hce t
    linarith only [H,H',hdp s]
  · rintro x ⟨t,rfl⟩
    rw [← hC.closure_eq,Metric.mem_closure_iff]
    intro η hη
    obtain ⟨d,e,he',hce,hdp⟩ := hclose η hη
    have hE : d.position t ∈ range e.position := he'.symm ▸ mem_range_self t
    obtain ⟨s,hs⟩ := hE
    refine ⟨c.position s,mem_range_self s,?_⟩
    rw [dist_comm]
    have H := dist_triangle (c.position s) (d.position t) (p.position t)
    have H' : dist (c.position s) (d.position t) ≤ η/2 := hs ▸ hce s
    linarith only [H,H',hdp t]

end Proper

end KKM.FinslerAction
