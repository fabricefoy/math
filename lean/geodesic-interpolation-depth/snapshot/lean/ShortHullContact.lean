import ShortSegmentMinimization

/-! Moving normal coordinates and boundary approach in a short geodesic hull. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.ShortHullContact

open ShortGeodesicChart HullInterpolation TangentChord PositiveTangentCone
open ShortSegmentMinimization HullContactGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem endpoint_at_zero {A : E × E → E} {p x : E} (g : ShortExponential A p)
    (hx : (x, x) ∈ g.segmentDomain) : g.endpoint (x, 0) = x := by
  rw [ShortExponential.endpoint, g.stationary x hx.2.2 1 (by simp)]

theorem pairLog_diagonal {A : E × E → E} {p x : E} (g : ShortExponential A p)
    (hx : (x, x) ∈ g.segmentDomain) : pairLog g x x = 0 := by
  have h := g.endpointChart.left_inv hx.2.1
  rw [g.endpointChart_apply, endpoint_at_zero g hx] at h
  exact congrArg Prod.snd h

theorem pairLog_continuousAt {A : E × E → E} {p x y : E} (g : ShortExponential A p)
    (hxy : (x, y) ∈ g.endpointChart.target) :
    ContinuousAt (fun ab : E × E => pairLog g ab.1 ab.2) (x, y) :=
  continuous_snd.continuousAt.comp ((g.endpointChart.continuousOn_symm _ hxy).continuousAt
    (g.endpointChart.open_target.mem_nhds hxy))

theorem endpoint_log {A : E × E → E} {p x y : E} (g : ShortExponential A p)
    (hxy : (x, y) ∈ g.endpointChart.target) : g.endpoint (x, pairLog g x y) = y := by
  have hz : (x, pairLog g x y) = g.endpointChart.symm (x, y) :=
    Prod.ext (g.inverse_initial_position hxy).symm rfl
  rw [hz]
  exact congrArg Prod.snd (g.endpointChart.right_inv hxy)

theorem log_endpoint {A : E × E → E} {p x v : E} (g : ShortExponential A p)
    (hxv : (x, v) ∈ g.endpointChart.source) : pairLog g x (g.endpoint (x, v)) = v := by
  have h := g.endpointChart.left_inv hxv
  rw [g.endpointChart_apply] at h
  exact congrArg Prod.snd h

private theorem coordinate_slice {A : E × E → E} {p x : E} (g : ShortExponential A p)
    (V : Set E) (ho : IsOpen V) (hs : ∀ v ∈ V, (x, v) ∈ g.endpointChart.source) :
    IsOpen ((fun v => g.endpoint (x, v)) '' V) := by
  let W := g.endpointChart '' (g.endpointChart.source ∩ Prod.snd ⁻¹' V)
  have hW : IsOpen W := g.endpointChart.isOpen_image_source_inter (ho.preimage continuous_snd)
  have heq : (fun y : E => (x, y)) ⁻¹' W = (fun v => g.endpoint (x, v)) '' V := by
    ext y
    constructor
    · rintro ⟨⟨a, v⟩, ⟨hsrc, hv⟩, h⟩
      change g.endpointChart (a, v) = (x, y) at h
      rw [g.endpointChart_apply] at h
      obtain rfl : a = x := congrArg Prod.fst h
      exact ⟨v, hv, congrArg Prod.snd h⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(x, v), ⟨hs v hv, hv⟩, rfl⟩
  rw [← heq]
  exact hW.preimage (continuous_const.prodMk continuous_id)

/-- Exponentiating from a fixed base is continuous on the source slice. -/
theorem continuousAt_endpoint_slice {A : E × E → E} {p x v : E} (g : ShortExponential A p)
    (hv : (x, v) ∈ g.endpointChart.source) :
    ContinuousAt (fun u => g.endpoint (x, u)) v := by
  have h := (g.endpointChart.continuousOn_toFun _ hv).continuousAt
    (g.endpointChart.open_source.mem_nhds hv)
  exact continuous_snd.continuousAt.comp (h.comp (continuous_const.prodMk continuous_id).continuousAt)

/-- An open set of initial velocities exponentiates to an open set. -/
theorem isOpen_endpoint_slice {A : E × E → E} {p x : E} (g : ShortExponential A p)
    {V : Set E} (ho : IsOpen V) (hs : ∀ v ∈ V, (x, v) ∈ g.endpointChart.source) :
    IsOpen ((fun v => g.endpoint (x, v)) '' V) := coordinate_slice g V ho hs

set_option maxHeartbeats 850000 in
/-- Uniform radial identities and control of the scaled phases for nearby
endpoint pairs. Both the base point and the other endpoint may vary. -/
theorem eventually_radial_chart {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hquad : ∀ x v : E, ∀ t : ℝ, A (x, t • v) = t ^ 2 • A (x, v)) :
    ∀ᶠ ab in 𝓝 (p, p), ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (ab.1, t • pairLog g ab.1 ab.2) ∈ g.endpointChart.source ∧
        g.endpoint (ab.1, t • pairLog g ab.1 ab.2) = g.segment ab t := by
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp
    (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  have hp0 : g.endpointChart.symm (p, p) = (p, 0) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rwa [g.endpointChart_apply, g.endpoint_at_rest] at h
  have hI : Tendsto g.endpointChart.symm (𝓝 (p, p)) (𝓝 (p, (0 : E))) := by
    rw [← hp0]
    exact ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).tendsto
  filter_upwards [eventually_radialStep_eq_segment g hV hquad,
    hI.eventually (ball_mem_nhds _ hR)] with ab hseg hphase
  refine ⟨hseg.1, fun t ht => ⟨?_, hseg.2 t ht⟩⟩
  apply hRs
  change dist (ab.1, t • pairLog g ab.1 ab.2) (p, 0) < R
  rw [Prod.dist_eq, max_lt_iff] at hphase ⊢
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  refine ⟨?_, (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt ?_⟩
  · simpa only [g.inverse_initial_position hseg.1.1.1] using hphase.1
  · simpa only [pairLog, dist_zero_right] using hphase.2

set_option maxHeartbeats 850000 in
private theorem diagonal_derivatives {A : E × E → E} {p x : E} (g : ShortExponential A p)
    (hx : (x, x) ∈ g.segmentDomain)
    (he : DifferentiableAt ℝ (fun v => g.endpoint (x, v)) 0)
    (hl : DifferentiableAt ℝ (pairLog g x) x)
    (hrad : ∀ᶠ y in 𝓝 x, (x, y) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.endpoint (x, t • pairLog g x y) = g.segment (x, y) t) :
    HasFDerivAt (fun v => g.endpoint (x, v)) (ContinuousLinearMap.id ℝ E) 0 ∧
      HasFDerivAt (pairLog g x) (ContinuousLinearMap.id ℝ E) x := by
  let ex := fun v => g.endpoint (x, v)
  let D := fderiv ℝ ex 0
  have he₀ : ex 0 = x := endpoint_at_zero g hx
  have hlim : Tendsto ex (𝓝 0) (𝓝 x) := he₀ ▸ he.continuousAt.tendsto
  have hsrc : ∀ᶠ v : E in 𝓝 0, (x, v) ∈ g.endpointChart.source :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (g.endpointChart.open_source.mem_nhds hx.2.1)
  have heq : (fun v => v) =ᶠ[𝓝 (0 : E)] D := by
    filter_upwards [hsrc, hlim.eventually hrad] with v hv h
    obtain ⟨hd, hr⟩ := h
    have hlog : pairLog g x (ex v) = v := log_endpoint g hv
    let ab := (x, ex v)
    let z := g.endpointChart.symm ab
    have hvel : z.2 = v := hlog
    have hpath : HasDerivWithinAt (g.segment ab) v (Icc 0 1) 0 := by
      rw [← hvel]
      have h := g.follows z hd.1.2 0 ⟨le_rfl, zero_le_one⟩
      have hh : HasDerivWithinAt (g.segment ab) (g.path z 0).2 (Icc 0 1) 0 := h.fst
      simpa only [g.initial z hd.1.2] using hh
    have hscale : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hradiff : HasDerivAt (fun t : ℝ => ex (t • v)) (D v) 0 :=
      he.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscale (zero_smul _ _).symm
    have hs : EqOn (fun t : ℝ => ex (t • v)) (g.segment ab) (Icc 0 1) := by
      intro t ht
      simpa only [ab, ex, hlog] using hr t ht
    have hsame := hradiff.hasDerivWithinAt.congr (fun t ht => (hs ht).symm)
      (hs (show (0 : ℝ) ∈ Icc 0 1 by simp)).symm
    have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 0 ⟨le_rfl, zero_le_one⟩
    exact (hpath.derivWithin hu).symm.trans (hsame.derivWithin hu)
  have hD : D = ContinuousLinearMap.id ℝ E :=
    (D.hasFDerivAt.congr_of_eventuallyEq heq).unique (hasFDerivAt_id (0 : E))
  have hed : HasFDerivAt ex (ContinuousLinearMap.id ℝ E) 0 := hD ▸ he.hasFDerivAt
  have hlAt : HasFDerivAt (pairLog g x) (fderiv ℝ (pairLog g x) x) (ex 0) := by
    simpa only [he₀] using hl.hasFDerivAt
  have hc : HasFDerivAt (pairLog g x ∘ ex) (fderiv ℝ (pairLog g x) x) 0 := by
    simpa only [ContinuousLinearMap.comp_id] using hlAt.comp 0 hed
  have heq' : (fun v => v) =ᶠ[𝓝 (0 : E)] pairLog g x ∘ ex :=
    hsrc.mono fun v hv => (log_endpoint g hv).symm
  have hL := (hc.congr_of_eventuallyEq heq').unique (hasFDerivAt_id (0 : E))
  exact ⟨hed, hL ▸ hl.hasFDerivAt⟩

/-- A common endpoint neighborhood with both diagonal tangent identities. -/
theorem exists_contact_neighborhood {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hquad : ∀ x v : E, ∀ t : ℝ, A (x, t • v) = t ^ 2 • A (x, v)) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ U, HasFDerivAt (fun v => g.endpoint (x, v)) (ContinuousLinearMap.id ℝ E) 0 ∧
        HasFDerivAt (pairLog g x) (ContinuousLinearMap.id ℝ E) x) ∧
      ∀ x ∈ U, ∀ y ∈ U, (x, y) ∈ g.segmentDomain ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (x, t • pairLog g x y) ∈ g.endpointChart.source ∧
          g.endpoint (x, t • pairLog g x y) = g.segment (x, y) t := by
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp (eventually_radial_chart g hV hquad)
  have hdiag : Tendsto (fun x : E => (x, x)) (𝓝 p) (𝓝 (p, p)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto
  have he := (endpointPair_contDiffAt g hV).eventually (by norm_num)
  have he' : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 1 g.endpointPair (x, (0 : E)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually he
  have hl := hdiag.eventually ((endpointInverse_contDiffAt g hV).eventually (by norm_num))
  obtain ⟨S, hS, hSsub⟩ := Metric.mem_nhds_iff.mp (he'.and hl)
  let U := ball p (min S R)
  have hu : p ∈ U := mem_ball_self (lt_min hS hR)
  have hpair (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
      (x, y) ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (x, t • pairLog g x y) ∈ g.endpointChart.source ∧
        g.endpoint (x, t • pairLog g x y) = g.segment (x, y) t := by
    apply hRsub
    change max (dist x p) (dist y p) < R
    exact max_lt_iff.mpr ⟨hx.trans_le (min_le_right S R), hy.trans_le (min_le_right S R)⟩
  refine ⟨U, isOpen_ball, hu, ?_, hpair⟩
  intro x hx
  obtain ⟨hE, hL⟩ := hSsub (show x ∈ ball p S from hx.trans_le (min_le_left S R))
  refine diagonal_derivatives g (hpair x hx x hx).1 ?_ ?_ ?_
  · have hC : ContDiffAt ℝ 1 (fun v => g.endpoint (x, v)) 0 :=
      contDiffAt_snd.comp 0 (hE.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
    exact hC.differentiableAt (by norm_num)
  · have hC : ContDiffAt ℝ 1 (pairLog g x) x :=
      contDiffAt_snd.comp x (hL.comp x (contDiffAt_const.prodMk contDiffAt_id))
    exact hC.differentiableAt (by norm_num)
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact ⟨(hpair x hx y hy).1, fun t ht => ((hpair x hx y hy).2 t ht).2⟩

/-- The positive part of the radial segment from a point of the hull
towards an interior point belongs to the interior. -/
theorem radial_mem_interior {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q : Set E} (hseg : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x, y) t ∈ Q)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ interior Q)
    (hrad : ∀ z ∈ Q, (x, z) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (x, t • pairLog g x z) ∈ g.endpointChart.source ∧
        g.endpoint (x, t • pairLog g x z) = g.segment (x, z) t)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    g.endpoint (x, t • pairLog g x y) ∈ interior Q := by
  let ex (v : E) := g.endpoint (x, v)
  let S := (fun v : E => (x, v)) ⁻¹' g.endpointChart.source
  have hS : IsOpen S := g.endpointChart.open_source.preimage (continuous_const.prodMk continuous_id)
  let V := S ∩ ex ⁻¹' interior Q
  have hex : ContinuousOn ex S := fun v hv =>
    (continuousAt_endpoint_slice g hv).continuousWithinAt
  have hV : IsOpen V := hex.isOpen_inter_preimage hS isOpen_interior
  let W := (fun u : E => t⁻¹ • u) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const_smul _)
  have he : ∀ u ∈ W, (x, u) ∈ g.endpointChart.source ∧ ex u ∈ Q := by
    intro u hu
    have huV : t⁻¹ • u ∈ V := hu
    let z := ex (t⁻¹ • u)
    have hz : z ∈ Q := interior_subset huV.2
    have hlog : pairLog g x z = t⁻¹ • u := log_endpoint g huV.1
    have h := (hrad z hz).2 t ⟨ht.1.le, ht.2⟩
    rw [hlog, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul] at h
    refine ⟨h.1, ?_⟩
    change g.endpoint (x, u) ∈ Q
    rw [h.2]
    exact hseg x hx z hz t ⟨ht.1.le, ht.2⟩
  have hyS : (x, pairLog g x y) ∈ g.endpointChart.source := by
    simpa only [one_smul] using ((hrad y (interior_subset hy)).2 1 (by simp)).1
  have hyV : pairLog g x y ∈ V := by
    refine ⟨hyS, ?_⟩
    change g.endpoint (x, pairLog g x y) ∈ interior Q
    rwa [endpoint_log g (hrad y (interior_subset hy)).1.1.1]
  have hyW : t • pairLog g x y ∈ W := by
    change t⁻¹ • (t • pairLog g x y) ∈ V
    rwa [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  exact interior_maximal (image_subset_iff.mpr fun u hu => (he u hu).2)
    (isOpen_endpoint_slice g hW fun u hu => (he u hu).1) ⟨_, hyW, rfl⟩

/-- A nonempty interior is dense in the short-segment-closed set itself. -/
theorem subset_closure_interior_of_radial {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q : Set E} (hInt : (interior Q).Nonempty)
    (hseg : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x, y) t ∈ Q)
    (hrad : ∀ x ∈ Q, ∀ z ∈ Q, (x, z) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (x, t • pairLog g x z) ∈ g.endpointChart.source ∧
        g.endpoint (x, t • pairLog g x z) = g.segment (x, z) t) :
    Q ⊆ closure (interior Q) := by
  intro x hx
  obtain ⟨y, hy⟩ := hInt
  let f (t : ℝ) := g.endpoint (x, t • pairLog g x y)
  have hf : ContinuousAt f 0 := by
    have hc := continuousAt_endpoint_slice g (hrad x hx x hx).1.2.1
    have hc' : ContinuousAt (fun u => g.endpoint (x, u)) ((0 : ℝ) • pairLog g x y) := by
      simpa only [zero_smul] using hc
    have hs : Continuous (fun t : ℝ => t • pairLog g x y) := continuous_id.smul continuous_const
    have hs' : ContinuousAt (fun t : ℝ => t • pairLog g x y) 0 := hs.continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => t • pairLog g x y) hc' hs'
  have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hf.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [f, zero_smul, endpoint_at_zero g (hrad x hx x hx).1] using h
  apply mem_closure_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
  exact radial_mem_interior g hseg hx hy (hrad x hx) ⟨ht, ht'.le⟩

omit [CompleteSpace E] in
/-- The one-sided arc takes its initial derivative from the exponential
on the entire parameter line and its positive values from radial closure. -/
theorem log_mem_arcVelocities {Q : Set E} {x y : E} {ex log : E → E}
    (h₀ : ex 0 = x) (hD : HasFDerivAt ex (ContinuousLinearMap.id ℝ E) 0)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ex (t • log y) ∈ Q) :
    log y ∈ arcVelocities Q x := by
  have hscale : HasDerivAt (fun t : ℝ => t • log y) (log y) 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (log y)
  refine ⟨fun t => ex (t • log y), by simpa only [zero_smul] using h₀, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.id_apply] using
      hD.comp_hasDerivAt_of_eq 0 hscale (zero_smul _ _).symm
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    exact hy t ⟨ht.le, ht'.le⟩

/-- The selected normal-coordinate fibre contains a boundary point in the
original chart. Minimization is performed in the compact logarithm image. -/
theorem exists_frontier_on_log_fibre {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q : Set E} (hQ : IsCompact Q) (hdom : ∀ x ∈ Q, (p, x) ∈ g.segmentDomain)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (proj : E →L[ℝ] F) (height : E →L[ℝ] ℝ) {a : F}
    (hf : ∃ x ∈ Q, proj (pairLog g p x) = a)
    (hdown : ∃ d, proj d = 0 ∧ height d < 0) :
    ∃ x ∈ frontier Q, proj (pairLog g p x) = a := by
  let L := pairLog g p '' Q
  have hc : ContinuousOn (pairLog g p) Q := by
    intro x hx
    exact ((pairLog_continuousAt g (hdom x hx).1.1).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hL : IsCompact L := hQ.image_of_continuousOn hc
  obtain ⟨y, hy, hproj⟩ := HullContactGeometry.exists_frontier_on_fibre hL proj height
    (by obtain ⟨x, hx, h⟩ := hf; exact ⟨_, ⟨x, hx, rfl⟩, h⟩) hdown
  obtain ⟨x, hx, hxy⟩ := hL.isClosed.closure_eq ▸ hy.1
  refine ⟨x, ⟨subset_closure hx, ?_⟩, hxy ▸ hproj⟩
  intro hi
  have hsrc : (p, y) ∈ g.endpointChart.source := by
    have hpair : (p, pairLog g p x) = g.endpointChart.symm (p, x) :=
      Prod.ext (g.inverse_initial_position (hdom x hx).1.1).symm rfl
    rw [← hxy, hpair]
    exact g.endpointChart.map_target (hdom x hx).1.1
  have hex : g.endpoint (p, y) = x := hxy ▸ endpoint_log g (hdom x hx).1.1
  have hC := continuousAt_endpoint_slice g hsrc
  have hE : ∀ᶠ u in 𝓝 y, g.endpoint (p, u) ∈ Q := by
    have h := mem_interior_iff_mem_nhds.mp hi
    exact hC.tendsto.eventually (hex.symm ▸ h)
  have hS : ∀ᶠ u : E in 𝓝 y, (p, u) ∈ g.endpointChart.source :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (g.endpointChart.open_source.mem_nhds hsrc)
  apply hy.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hE, hS] with u hu hs
  exact ⟨_, hu, log_endpoint g hs⟩

section EuclideanContact

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [CompleteSpace E] [FiniteDimensional ℝ F] in
private theorem conjugated_identity_derivative (e : E ≃L[ℝ] F) {f : E → E} {x : E}
    (h : HasFDerivAt f (ContinuousLinearMap.id ℝ E) x) :
    HasFDerivAt (fun u => e (f (e.symm u))) (ContinuousLinearMap.id ℝ F) (e x) := by
  have h' : HasFDerivAt f (ContinuousLinearMap.id ℝ E) (e.symm (e x)) := by simpa using h
  have h'' := e.toContinuousLinearMap.hasFDerivAt.comp (e x)
    (h'.comp (e x) e.symm.toContinuousLinearMap.hasFDerivAt)
  convert h'' using 1
  ext u
  simp

/-- At any Euclidean inscribed ball, the actual short-geodesic hull cone
is the inward half-space. Its positive generators are the short logarithms. -/
theorem shortHull_inscribed_halfspace {A : E × E → E} {p : E} (g : ShortExponential A p)
    (e : E ≃L[ℝ] F) {Q U : Set E} (hQ : IsCompact Q)
    (hQU : Q ⊆ U)
    (hder : ∀ x ∈ U, HasFDerivAt (fun v => g.endpoint (x, v)) (ContinuousLinearMap.id ℝ E) 0 ∧
      HasFDerivAt (pairLog g x) (ContinuousLinearMap.id ℝ E) x)
    (hrad : ∀ x ∈ U, ∀ y ∈ U, (x, y) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (x, t • pairLog g x y) ∈ g.endpointChart.source ∧
        g.endpoint (x, t • pairLog g x y) = g.segment (x, y) t)
    (hseg : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x, y) t ∈ Q)
    {q y : F} {R : ℝ} (hq : q ∈ frontier (e '' Q)) (hR : 0 < R)
    (htan : dist q y = R) (hball : Metric.ball y R ⊆ e '' Q) :
    tangentCone (e '' Q) q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} ∧
      tangentCone (e '' Q) q =
        positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) (e '' Q) := by
  let Q' := e '' Q
  have hQ' : IsCompact Q' := hQ.image e.continuous
  have hradQ (x : E) (hx : x ∈ Q) (z : E) (hz : z ∈ Q) := hrad x (hQU hx) z (hQU hz)
  let log (x z : F) := e (pairLog g (e.symm x) (e.symm z))
  let ex (x v : F) := e (g.endpoint (e.symm x, e.symm v))
  have hpre (x : F) (hx : x ∈ Q') : e.symm x ∈ Q := by
    obtain ⟨w, hw, rfl⟩ := hx
    simpa only [e.symm_apply_apply] using hw
  have hqQ : q ∈ Q' := hQ'.isClosed.closure_eq ▸ hq.1
  have hExp0 (x : F) (hx : x ∈ Q') : ex x 0 = x := by
    simp only [ex, map_zero, endpoint_at_zero g (hradQ _ (hpre x hx) _ (hpre x hx)).1,
      e.apply_symm_apply]
  have hExpD (x : F) (hx : x ∈ Q') :
      HasFDerivAt (ex x) (ContinuousLinearMap.id ℝ F) 0 := by
    simpa only [ex, map_zero] using conjugated_identity_derivative e (hder _ (hQU (hpre x hx))).1
  have hRad (x z : F) (hx : x ∈ Q') (hz : z ∈ Q') (t : ℝ) (ht : t ∈ Icc 0 1) :
      ex x (t • log x z) ∈ Q' := by
    change e (g.endpoint (e.symm x, e.symm (t • e (pairLog g (e.symm x) (e.symm z))))) ∈ Q'
    rw [map_smul, e.symm_apply_apply, ((hradQ _ (hpre x hx) _ (hpre z hz)).2 t ht).2]
    exact mem_image_of_mem e (hseg _ (hpre x hx) _ (hpre z hz) t ht)
  have hcone : tangentCone Q' q = positiveLogCone (log q) Q' := by
    apply tangentCone_eq_positiveLogCone (hExp0 q hqQ) _ (hExpD q hqQ) _
      (fun z hz t ht ht' => hRad q z hqQ hz t ⟨ht, ht'⟩)
    · simp [log, pairLog_diagonal g (hradQ _ (hpre q hqQ) _ (hpre q hqQ)).1]
    · simpa only [log, e.apply_symm_apply] using
        conjugated_identity_derivative e (hder _ (hQU (hpre q hqQ))).2
  have hcont (z : F) (hz : z ∈ Q') : ContinuousAt (fun x => log x z) q := by
    have h := pairLog_continuousAt g (hradQ _ (hpre q hqQ) _ (hpre z hz)).1.1.1
    have hc := h.comp₂ (show ContinuousAt (fun x : F => e.symm x) q from
      e.symm.continuous.continuousAt) (show ContinuousAt (fun _ : F => e.symm z) q from continuousAt_const)
    exact e.continuous.continuousAt.comp hc
  have harc (x : F) (hx : x ∈ Q') (z : F) (hz : z ∈ Q') : log x z ∈ arcVelocities Q' x :=
    log_mem_arcVelocities (hExp0 x hx) (hExpD x hx) (fun t ht => hRad x z hx hz t ht)
  exact ⟨halfspace_at_inscribed_ball hQ' hq hR htan hball log hcont harc hcone, hcone⟩

/-- An inscribed contact near the prescribed normal-coordinate fibre.
The auxiliary Euclidean realization is used for the tangent ball only. -/
theorem exists_shortHull_regular_contact {A : E × E → E} {p : E} (g : ShortExponential A p)
    (e : E ≃L[ℝ] F) {Q U : Set E} (hQ : IsCompact Q)
    (hInt : (interior Q).Nonempty) (hQU : Q ⊆ U) (hp : p ∈ U)
    (hder : ∀ x ∈ U, HasFDerivAt (fun v => g.endpoint (x, v)) (ContinuousLinearMap.id ℝ E) 0 ∧
      HasFDerivAt (pairLog g x) (ContinuousLinearMap.id ℝ E) x)
    (hrad : ∀ x ∈ U, ∀ y ∈ U, (x, y) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (x, t • pairLog g x y) ∈ g.endpointChart.source ∧
        g.endpoint (x, t • pairLog g x y) = g.segment (x, y) t)
    (hseg : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x, y) t ∈ Q)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (proj : E →L[ℝ] G) (height : E →L[ℝ] ℝ) {a : G}
    (hf : ∃ x ∈ Q, proj (pairLog g p x) = a)
    (hdown : ∃ d, proj d = 0 ∧ height d < 0) :
    let Q' := e '' Q
    ∃ q₀ ∈ frontier Q', proj (pairLog g p (e.symm q₀)) = a ∧
      ∀ ε > (0 : ℝ), ∃ q ∈ frontier Q', dist q q₀ < ε ∧ ∃ y ∈ interior Q', ∃ R : ℝ,
        0 < R ∧ dist q y = R ∧ ball y R ⊆ interior Q' ∧
          tangentCone Q' q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} ∧
          tangentCone Q' q =
            positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' := by
  let Q' := e '' Q
  have hradQ (x : E) (hx : x ∈ Q) (y : E) (hy : y ∈ Q) := hrad x (hQU hx) y (hQU hy)
  have happroach := subset_closure_interior_of_radial g hInt hseg hradQ
  obtain ⟨q₀, hq₀, hproj⟩ := exists_frontier_on_log_fibre g hQ
    (fun x hx => (hrad p hp x (hQU hx)).1) proj height hf hdown
  have hefront : e '' frontier Q = frontier Q' := e.toHomeomorph.image_frontier Q
  have hq₀' : e q₀ ∈ frontier Q' := hefront ▸ mem_image_of_mem e hq₀
  have hq₀Q : q₀ ∈ Q := hQ.isClosed.closure_eq ▸ hq₀.1
  have hq₀lim : e q₀ ∈ closure (interior Q') := by
    change e.toHomeomorph q₀ ∈ closure (interior (e.toHomeomorph '' Q))
    rw [← e.toHomeomorph.image_interior Q, ← e.toHomeomorph.image_closure]
    exact mem_image_of_mem e (happroach hq₀Q)
  have hQ' : IsCompact Q' := hQ.image e.continuous
  refine ⟨e q₀, hq₀', by simpa only [e.symm_apply_apply] using hproj, fun ε hε => ?_⟩
  obtain ⟨q, hq, hdist, y, hy, R, hR, htan, hball⟩ :=
    exists_inscribed_ball_near hQ'.isClosed hq₀' hq₀lim hε
  obtain ⟨hhalf, hcone⟩ := shortHull_inscribed_halfspace g e hQ hQU hder hrad hseg hq
    hR htan (hball.trans interior_subset)
  exact ⟨q, hq, hdist, y, hy, R, hR, htan, hball, hhalf, hcone⟩

end EuclideanContact

end KKM.ShortHullContact


#print axioms KKM.ShortHullContact.exists_contact_neighborhood
#print axioms KKM.ShortHullContact.subset_closure_interior_of_radial
#print axioms KKM.ShortHullContact.exists_frontier_on_log_fibre
#print axioms KKM.ShortHullContact.exists_shortHull_regular_contact
