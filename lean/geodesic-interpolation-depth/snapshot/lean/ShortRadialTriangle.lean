import ShortHullContact
import ShortHullSlab
import WeylFlatJoin

/-! A short geodesic between opposite radial generators, with its exact midpoint phase. -/

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace KKM.ShortRadialTriangle

open ShortGeodesicChart AffineSubchord VariationalFlow GaussLemma
open HullInterpolation ShortHullContact ShortSegmentMinimization ShortHullSlab ShortHullTrapping
open TangentChord PositiveTangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Γ : E → E →L[ℝ] E →L[ℝ] E}

omit [CompleteSpace E] in
theorem christoffel_quadratic (x v : E) (k : ℝ) :
    christoffelAcceleration Γ (x, k • v) = k ^ 2 • christoffelAcceleration Γ (x, v) := by
  simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
    smul_smul, ← smul_neg, pow_two]

omit [CompleteSpace E] in
theorem radial_phase_tendsto (v : E) :
    Tendsto (fun r : ℝ => ((0 : E), r • v)) (𝓝 0) (𝓝 ((0 : E), (0 : E))) := by
  have h : Continuous (fun r : ℝ => ((0 : E), r • v)) := by fun_prop
  simpa only [zero_smul] using h.continuousAt (x := (0 : ℝ)).tendsto

omit [CompleteSpace E] in
theorem radial_endpoint_tendsto (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (v : E) : Tendsto (fun r : ℝ => g.endpoint (0, r • v)) (𝓝 0) (𝓝 0) := by
  have hv : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _ |>.comp (radial_phase_tendsto v)
  simpa only [g.endpoint_at_rest, Function.comp_def] using g.endpoint_velocity_deriv.continuousAt.tendsto.comp hv

set_option maxHeartbeats 800000 in
/-- The endpoint-selected chord between the two opposite radial points
runs through the resting base point with the exact rescaled direction. -/
theorem eventually_radial_base_phase (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v : E) {S : Set (E × E)} (hS : S ∈ 𝓝 (0, 0)) :
    ∀ᶠ r : ℝ in 𝓝 0,
      let a := g.endpoint (0, (-r) • v)
      let b := g.endpoint (0, r • v)
      let ab := (a, b)
      ab ∈ g.segmentDomain ∧ g.endpointChart.symm ab ∈ S ∧
        g.path (g.endpointChart.symm ab) (1 / 2) = (0, (2 * r) • v) := by
  have hV := christoffel_spray_contDiffAt hΓ
  have haff := short_geodesic_affine_data g christoffel_quadratic
    ((hV.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  let negPhase (r : ℝ) := ((0 : E), (-r) • v)
  let revPhase (r : ℝ) := ((g.path (negPhase r) 1).1, (-2 : ℝ) • (g.path (negPhase r) 1).2)
  let endpoints (r : ℝ) := (g.endpoint (negPhase r), g.endpoint (0, r • v))
  have hn : Tendsto negPhase (𝓝 0) (𝓝 ((0 : E), (0 : E))) :=
    (radial_phase_tendsto v).comp (by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto)
  have htime₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have htime₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hmid : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hphase : Tendsto (fun r => g.path (negPhase r) 1) (𝓝 0) (𝓝 ((0 : E), (0 : E))) := by
    apply tendsto_def.mpr
    intro U hU
    exact hn.eventually ((shortExponential_phase_stays_near g hU).mono fun _ h => h 1 htime₁)
  have hrev : Tendsto revPhase (𝓝 0) (𝓝 ((0 : E), (0 : E))) := by
    have hc : Continuous (fun z : E × E => (z.1, (-2 : ℝ) • z.2)) := by fun_prop
    simpa only [revPhase, smul_zero, Function.comp_def] using
      (hc.continuousAt (x := ((0 : E), (0 : E)))).tendsto.comp hphase
  have hends : Tendsto endpoints (𝓝 0) (𝓝 ((0 : E), (0 : E))) := by
    have hleft := (radial_endpoint_tendsto g v).comp
      (by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto)
    exact hleft.prodMk_nhds (radial_endpoint_tendsto g v)
  filter_upwards [hn.eventually haff, hrev.eventually haff, hrev.eventually hS,
    hrev.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem),
    hends.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)] with r hn hr hrs hrc hdom
  let z := revPhase r
  have hfirst := hr.2 0 htime₀ (1 / 2) hmid
  have hback := hn.2 1 htime₁ 0 htime₀
  have heq : affinePhase (g.path z) 0 (1 / 2) 0 =
      affinePhase (g.path (negPhase r)) 1 0 0 := by
    rw [show affinePhase (g.path z) 0 (1 / 2) 0 = (z.1, (1 / 2 : ℝ) • z.2) by
      simp only [affinePhase, sub_zero, mul_zero, zero_add, g.initial z hr.1]]
    change ((g.path (negPhase r) 1).1, (1 / 2 : ℝ) • ((-2 : ℝ) • (g.path (negPhase r) 1).2)) = _
    simp only [affinePhase, smul_smul, zero_sub, mul_zero, add_zero]
    norm_num
  have hm := ((hfirst.2.2 htime₁).symm.trans (congrArg (fun w => g.path w 1) heq)).trans
    (hback.2.2 htime₁)
  have hm' : ((g.path z (1 / 2)).1, (1 / 2 : ℝ) • (g.path z (1 / 2)).2) =
      ((0 : E), (-1 : ℝ) • ((-r) • v)) := by
    have hzero : (1 : ℝ) + -1 = 0 := by norm_num
    have hinit := g.initial (negPhase r) hn.1
    simpa only [affinePhase, sub_zero, mul_one, zero_add, zero_sub, hzero, hinit, negPhase] using hm
  have hm₀ : (g.path z (1 / 2)).1 = 0 := congrArg Prod.fst hm'
  have hm₁ : (g.path z (1 / 2)).2 = (2 * r) • v := by
    have hh := congrArg (fun w : E × E => (2 : ℝ) • w.2) hm'
    change (2 : ℝ) • ((1 / 2 : ℝ) • (g.path z (1 / 2)).2) = (2 : ℝ) • ((-1 : ℝ) • ((-r) • v)) at hh
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      show (2 : ℝ) * (-1 * -r) = 2 * r by ring] using hh
  have ht : affinePhase (g.path z) (1 / 2) 1 0 = (0, r • v) := by
    simp only [affinePhase, mul_zero, add_zero, hm₀, hm₁, smul_smul]
    congr 2
    ring
  have he := (hr.2 (1 / 2) hmid 1 htime₁).2.2 htime₁
  rw [ht] at he
  have hlast : g.endpoint z = g.endpoint (0, r • v) := by
    simpa only [ShortExponential.endpoint, affinePhase, mul_one, add_sub_cancel, add_comm]
      using (congrArg Prod.fst he).symm
  have hchart : g.endpointChart z = endpoints r := by
    rw [g.endpointChart_apply, hlast]
    rfl
  have hinv : g.endpointChart.symm (endpoints r) = z := by
    rw [← hchart]
    exact g.endpointChart.left_inv hrc
  change endpoints r ∈ g.segmentDomain ∧ g.endpointChart.symm (endpoints r) ∈ S ∧ _
  rw [hinv]
  exact ⟨hdom, hrs, Prod.ext hm₀ hm₁⟩

/-- The three vertices of a radial triangle in the chosen chart. -/
noncomputable def radialTriangle (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (r : ℝ) (v w : E) : Set E :=
  {g.endpoint (0, (-r) • v), g.endpoint (0, r • v), g.endpoint (0, r • w)}

private theorem eventually_mul_lt {d : ℝ} (hd : 0 < d) (k : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, k * r < d := by
  have hc : Continuous (fun r : ℝ => k * r) := continuous_const.mul continuous_id
  have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
  change Tendsto (fun r : ℝ => k * r) (𝓝 0) (𝓝 (k * 0)) at ht
  rw [mul_zero] at ht
  exact (ht.eventually (Iio_mem_nhds hd)).filter_mono nhdsWithin_le_nhds

/-- Fixed radius and slab constants for the full closed radial triangle. -/
theorem exists_radialTriangle_slab {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [ProperSpace F] (e : E ≃L[ℝ] F) (l : E →L[ℝ] ℝ)
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : E) (hv : l v = 0) (hw : l w = 0) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialTriangle g r v w))
      IsCompact Q ∧
        (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) ∧
        ∀ x ∈ Q, ‖x‖ ≤ K * r ∧ |l x| ≤ K * r ^ 2 := by
  obtain ⟨B, hB, δ, hδ, hExp, _⟩ := exists_quadratic_errors g hΓ
  obtain ⟨C, hC, R, hR, htrap⟩ := exists_convex_barriers e l g hΓ.continuousAt
  let M := ‖v‖ + ‖w‖
  let D := B * M ^ 2
  let L := ‖(e : E →L[ℝ] F)‖ * (M + D)
  let K := ‖(e.symm : F →L[ℝ] E)‖ * L + ‖l‖ * D + C * L ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, h₁, eventually_mul_lt hδ M, eventually_mul_lt hR L]
    with r hr h₁ h₂ h₃
  have hrp : 0 < r := hr
  have hrq : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hrp.le (sub_nonneg.mpr h₁.le)]
  let G := radialTriangle g r v w
  have hgen (a : E) (ha : ‖a‖ ≤ M) (hla : l a = 0) :
      g.endpoint (0, r • a) ∈ coordinateBall e 0 (L * r) ∧
        |l (g.endpoint (0, r • a))| ≤ (‖l‖ * D) * r ^ 2 := by
    have hnorm : ‖r • a‖ ≤ M * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm M r]
      exact mul_le_mul_of_nonneg_left ha hrp.le
    have herr := (hExp _ (hnorm.trans_lt h₂)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hB)
    have herr' : ‖g.endpoint (0, r • a) - r • a‖ ≤ D * r ^ 2 := by
      simpa only [D, mul_pow, mul_assoc] using herr
    have h := norm_add_le (g.endpoint (0, r • a) - r • a) (r • a)
    rw [sub_add_cancel] at h
    have he : ‖g.endpoint (0, r • a)‖ ≤ (M + D) * r := by
      have herr'' := herr'.trans (mul_le_mul_of_nonneg_left hrq hD)
      linarith only [h, hnorm, herr'']
    refine ⟨?_, ?_⟩
    · simpa only [coordinateBall, mem_preimage, map_zero, mem_closedBall, dist_zero_right, L, mul_assoc]
        using ((e : E →L[ℝ] F).le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    · have hh : l (g.endpoint (0, r • a) - r • a) = l (g.endpoint (0, r • a)) := by simp [hla]
      rw [← hh, ← Real.norm_eq_abs]
      simpa only [mul_assoc] using (l.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left herr' (norm_nonneg _))
  have hG (x : E) (hx : x ∈ G) :
      x ∈ coordinateBall e 0 (L * r) ∧ |l x| ≤ (‖l‖ * D) * r ^ 2 := by
    have hvm : ‖v‖ ≤ M := le_add_of_nonneg_right (norm_nonneg _)
    have hwm : ‖w‖ ≤ M := le_add_of_nonneg_left (norm_nonneg _)
    rcases hx with (rfl | rfl | rfl)
    · simpa only [smul_neg, neg_smul] using hgen (-v) (by simpa only [norm_neg] using hvm)
        (by simp only [map_neg, hv, neg_zero])
    · exact hgen v hvm hv
    · exact hgen w hwm hw
  have htr := htrap (L * r) h₃.le
  obtain ⟨hQ, hc, hs⟩ := compact_closed_shortHull e g (fun x hx => (hG x hx).1)
    (fun ab ha hb => ⟨(htr ab ha hb).1, (htr ab ha hb).2.1⟩)
  change IsCompact (closure (shortHull g G)) ∧ _
  refine ⟨hc, hs, ?_⟩
  intro x hx
  have hx' : ‖e x‖ ≤ L * r := by
    simpa only [coordinateBall, mem_preimage, map_zero, mem_closedBall, dist_zero_right] using hQ hx
  have hn := (e.symm : F →L[ℝ] E).le_opNorm (e x)
  change ‖e.symm (e x)‖ ≤ _ at hn
  rw [e.symm_apply_apply] at hn
  have hl := slab_of_generators e l g hC hG htr x hx
  refine ⟨?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hx' (norm_nonneg (e.symm : F →L[ℝ] E))
    dsimp [K]
    linarith only [hn, hh, mul_nonneg (mul_nonneg (norm_nonneg l) hD) hrp.le,
      mul_nonneg (mul_nonneg hC (sq_nonneg L)) hrp.le]
  · dsimp [K]
    rw [mul_pow] at hl
    linarith only [hl, mul_nonneg (mul_nonneg (norm_nonneg (e.symm : F →L[ℝ] E)) hL) (sq_nonneg r)]

/-- A radial triangle whose apex and base generate the Jacobi span has
nonempty interior in its closed hull. -/
theorem eventually_radialTriangle_interior [FiniteDimensional ℝ E]
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, Γ x a b = Γ x b a)
    (v w : E)
    (hSpan : ∀ S : Submodule ℝ E, v ∈ S → w ∈ S →
      MapsTo (ParallelJacobi.curvatureOperator Γ 0 v) S S → S = ⊤)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]
    (e : E ≃L[ℝ] F) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (interior (closure (shortHull g (radialTriangle g r v w)))).Nonempty := by
  obtain ⟨D, _, htrap⟩ := exists_radialTriangle_slab e (0 : E →L[ℝ] ℝ) g hΓ v w
    (by simp) (by simp)
  have hch := ShortChordCones.short_chord_cone_geometry g hΓ hsym
  have hradial := eventually_radial_base_phase g hΓ v hch
  obtain ⟨U, hUo, hUp, hder, hrad⟩ := exists_contact_neighborhood g
    (christoffel_spray_contDiffAt hΓ) christoffel_quadratic
  have hU := (radial_endpoint_tendsto g w).eventually (hUo.mem_nhds hUp)
  have hsrc := (radial_phase_tendsto w).eventually
    (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  filter_upwards [self_mem_nhdsWithin, htrap, hradial.filter_mono nhdsWithin_le_nhds,
    hU.filter_mono nhdsWithin_le_nhds, hsrc.filter_mono nhdsWithin_le_nhds]
    with r hr htrap hbase haU hsrc
  have hrp : 0 < r := hr
  let G := radialTriangle g r v w
  let Q := closure (shortHull g G)
  let a := g.endpoint (0, (-r) • v)
  let b := g.endpoint (0, r • v)
  let z := g.endpointChart.symm (a, b)
  let apex := g.endpoint (0, r • w)
  have hgen : G ⊆ Q := (subset_shortHull g G).trans subset_closure
  have ha : a ∈ Q := hgen (by simp [G, radialTriangle, a])
  have hb : b ∈ Q := hgen (by simp [G, radialTriangle, b])
  have haw : apex ∈ Q := hgen (by simp [G, radialTriangle, apex])
  obtain ⟨_, hseg, _⟩ := htrap
  obtain ⟨_, hz, hmm⟩ := hbase
  have hmid : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hmid' := Ioo_subset_Icc_self hmid
  have hpath (t : ℝ) (ht : t ∈ Icc 0 1) : (g.path z t).1 ∈ Q := (hseg (a,b) ha hb).2 t ht
  have hz' := hz.1
  have hm₀ : (g.path z (1 / 2)).1 = 0 := congrArg Prod.fst hmm
  have hm₁ : (g.path z (1 / 2)).2 = (2 * r) • v := congrArg Prod.snd hmm
  have h0 : (0 : E) ∈ Q := hm₀ ▸ hpath _ hmid'
  have hvel := (WeylFlatJoin.interior_velocity_lineality g hz' hpath hmid).1
  rw [hm₀, hm₁] at hvel
  have hv : v ∈ TangentChord.tangentCone Q 0 := by
    have h := TangentChord.smul_mem_tangentCone h0 (inv_nonneg.mpr (by positivity : 0 ≤ 2 * r)) hvel
    simpa only [smul_smul, inv_mul_cancel₀ (by positivity : 2 * r ≠ 0), one_smul] using h
  have hlog : pairLog g 0 apex = r • w := log_endpoint g hsrc
  have hw' : pairLog g 0 apex ∈ TangentChord.arcVelocities Q 0 := by
    apply log_mem_arcVelocities g.endpoint_at_rest g.endpoint_velocity_deriv.hasFDerivAt
    intro t ht
    let h := ((hrad 0 hUp apex haU).2 t ht).2
    exact h.symm ▸ (hseg (0, apex) h0 haw).2 t ht
  have hw : w ∈ TangentChord.tangentCone Q 0 := by
    have h := TangentChord.smul_mem_tangentCone h0 (inv_nonneg.mpr hrp.le) (subset_closure hw')
    simpa only [hlog, smul_smul, inv_mul_cancel₀ hrp.ne', one_smul] using h
  obtain ⟨_, _, _, _, hJ, _⟩ := hz.2 Q (fun ab _ h₁ h₂ => (hseg ab h₁ h₂).2) hpath
  have hJspan := HullContactGeometry.mapsTo_span_of_signed
    (K := TangentChord.tangentCone Q 0) (J := ParallelJacobi.curvatureOperator Γ 0 v) (by
      intro L hL u hu hLu
      have h := hJ (1 / 2) hmid L
      change (∀ u ∈ TangentChord.tangentCone Q (g.path z (1 / 2)).1, 0 ≤ L u) → _ at h
      rw [hm₀, hm₁] at h
      have hh := h hL u hu hLu
      rw [ParallelJacobi.curvatureOperator_apply, ParallelJacobi.curvature_smul,
        ← ParallelJacobi.curvatureOperator_apply, map_smul, smul_eq_mul] at hh
      exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos (by positivity)))
  exact interior_of_short_segment_span g (christoffel_spray_contDiffAt hΓ) christoffel_quadratic h0
    (fun ab _ ha hb => (hseg ab ha hb).2)
    (hSpan _ (Submodule.subset_span hv) (Submodule.subset_span hw) hJspan)

set_option maxHeartbeats 800000 in
theorem eventually_radialTriangle_fibre {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : E)
    (l₀ l₁ height : E →L[ℝ] ℝ)
    (hdown : ∃ d, (l₀.prod l₁) d = 0 ∧ height d < 0)
    (hQ : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialTriangle g r v w))
      IsCompact Q ∧ (interior Q).Nonempty ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a, b) t ∈ Q)
    {K : ℝ} (hK : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialTriangle g r v w)), ‖x‖ ≤ K * r) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q' := e '' closure (shortHull g (radialTriangle g r v w))
      ∃ q₀ ∈ frontier Q',
        (l₀.prod l₁) (pairLog g 0 (e.symm q₀)) = (l₀.prod l₁) ((r / 3) • w) ∧
        ∀ ε > (0 : ℝ), ∃ q ∈ frontier Q', dist q q₀ < ε ∧ ∃ y ∈ interior Q', ∃ R : ℝ,
          0 < R ∧ dist q y = R ∧ ball y R ⊆ interior Q' ∧
          TangentChord.tangentCone Q' q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} ∧
          TangentChord.tangentCone Q' q =
            PositiveTangentCone.positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' := by
  obtain ⟨U, hUo, hUp, hder, hrad⟩ := exists_contact_neighborhood g
    (christoffel_spray_contDiffAt hΓ) christoffel_quadratic
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hUp)
  have hbase := eventually_radial_base_phase g hΓ v (show Set.univ ∈ 𝓝 ((0 : E), (0 : E)) by simp)
  have hsrc := (radial_phase_tendsto w).eventually
    (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  filter_upwards [hQ, hK, eventually_mul_lt hd K, hbase.filter_mono nhdsWithin_le_nhds,
    hsrc.filter_mono nhdsWithin_le_nhds] with r hQ hK hdr hbase hsrc
  let G := radialTriangle g r v w
  let Q := closure (shortHull g G)
  let apex := g.endpoint (0, r • w)
  have hgen : G ⊆ Q := (subset_shortHull g G).trans subset_closure
  obtain ⟨hc, hi, hseg⟩ := hQ
  have hQU (x : E) (hx : x ∈ Q) : x ∈ U := hdsub
    (by simpa only [mem_ball, dist_zero_right] using (hK x hx).trans_lt hdr)
  have ha : apex ∈ Q := hgen (by simp [G, apex, radialTriangle])
  have ha' : (g.endpoint (0, (-r) • v)) ∈ Q := hgen (by simp [G, radialTriangle])
  have hb' : (g.endpoint (0, r • v)) ∈ Q := hgen (by simp [G, radialTriangle])
  have hseg' := hseg _ ha' _ hb' (1 / 2) (by constructor <;> norm_num)
  have hmid : g.segment (g.endpoint (0, (-r) • v), g.endpoint (0, r • v)) (1 / 2) = 0 :=
    congrArg Prod.fst hbase.2.2
  have h0 : (0 : E) ∈ Q := hmid ▸ hseg'
  have hlog : pairLog g 0 apex = r • w := log_endpoint g hsrc
  have ht : (1 / 3 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have heq := (hrad 0 hUp apex (hQU apex ha)).2 (1 / 3) ht
  rw [hlog, smul_smul, show (1 / 3 : ℝ) * r = r / 3 by ring] at heq
  have he : g.endpoint (0, (r / 3) • w) ∈ Q :=
    heq.2.symm ▸ hseg 0 h0 apex ha (1 / 3) ht
  exact exists_shortHull_regular_contact g e hc hi hQU hUp hder hrad hseg
    (l₀.prod l₁) height ⟨_, he, congrArg (l₀.prod l₁) (log_endpoint g heq.1)⟩ hdown

omit [CompleteSpace E] in
private theorem support_lower_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃L[ℝ] F) (ν : F) (hν : ‖ν‖ ≤ 1) {u L : E} {r B : ℝ}
    (hr : 0 < r) (hL : ‖L - r • u‖ ≤ B * r ^ 2) (hs : 0 ≤ ⟪ν, e L⟫_ℝ) :
    -(‖(e : E →L[ℝ] F)‖ * B) * r ≤ ⟪ν, e u⟫_ℝ := by
  have hb : ⟪ν, e (L - r • u)⟫_ℝ ≤ ‖(e : E →L[ℝ] F)‖ * (B * r ^ 2) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
      have hh := ((e : E →L[ℝ] F).le_opNorm (L - r • u)).trans
        (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
      exact (mul_le_of_le_one_left (norm_nonneg _) hν).trans hh))
  have hh : -(‖(e : E →L[ℝ] F)‖ * B) * r * r ≤ ⟪ν, e u⟫_ℝ * r := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at hb
    nlinarith only [hb, hs]
  exact le_of_mul_le_mul_right hh hr


set_option maxHeartbeats 1450000 in
/-- Move the normal-plane estimates from the quadratic slabs and the
centroid fibre to the inward unit support of an actual contact. -/
theorem eventually_radialTriangle_contact_normal {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃L[ℝ] F) (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : E) (p₀ p₁ s₀ s₁ : E →L[ℝ] ℝ)
    (hsw : s₀ w = 0 ∧ s₁ w = 0)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hnorm : ∀ x : E, ∀ B ≥ (0 : ℝ),
      |p₀ x| ≤ B → |p₁ x| ≤ B → |s₀ x| ≤ B → |s₁ x| ≤ B → ‖x‖ ≤ M * B)
    (hslab : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialTriangle g r v w)),
        ‖x‖ ≤ K * r ∧ |s₀ x| ≤ K * r ^ 2 ∧ |s₁ x| ≤ K * r ^ 2)
    (hfibre : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q' := e '' closure (shortHull g (radialTriangle g r v w))
      ∃ q₀ ∈ frontier Q', (p₀.prod p₁) (pairLog g 0 (e.symm q₀)) =
        (p₀.prod p₁) ((r / 3) • w) ∧
        ∀ ε > (0 : ℝ), ∃ q ∈ frontier Q', dist q q₀ < ε ∧ ∃ y ∈ interior Q', ∃ R : ℝ,
          0 < R ∧ dist q y = R ∧ ball y R ⊆ interior Q' ∧
          tangentCone Q' q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} ∧
          tangentCone Q' q =
            positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q') :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q' := e '' closure (shortHull g (radialTriangle g r v w))
      ∃ q ∈ frontier Q', ∃ ν : F, ‖ν‖ = 1 ∧
        tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} ∧
        ‖e.symm q - (r / 3) • w‖ ≤ C * r ^ 2 ∧
        |⟪ν, e v⟫_ℝ| ≤ C * r ∧ |⟪ν, e w⟫_ℝ| ≤ C * r := by
  obtain ⟨B, hB, δ, hδ, hExp, hLog⟩ := exists_quadratic_errors g hΓ
  let L := B * K ^ 2
  let P := (‖p₀‖ + ‖p₁‖) * L + K
  let A := ‖(e.symm : F →L[ℝ] E)‖ + M * P
  let W := ‖v‖ + ‖w‖
  let D := L + A + B * W ^ 2
  let J := ‖(e : E →L[ℝ] F)‖ * D
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ : 0 ≤ J := by dsimp [J,D]; positivity
  refine ⟨A + 3 * J, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt hδ K, eventually_mul_lt hδ W,
    hslab, hfibre] with r hr hsmallK hsmallW hslab hc'
  have hrp : 0 < r := hr
  let b := (r / 3) • w
  let G := radialTriangle g r v w
  let Q := closure (shortHull g G)
  let Q' := e '' Q
  obtain ⟨q₀, hq₀, hfibre, hcontacts⟩ := hc'
  have hclosed : IsClosed Q' := e.toHomeomorph.isClosedMap Q isClosed_closure
  have memQ (q : F) (hq : q ∈ frontier Q') : e.symm q ∈ Q := by
    have hm := frontier_subset_closure hq
    rw [hclosed.closure_eq] at hm
    obtain ⟨x, hx, heq⟩ := hm
    rwa [← heq, e.symm_apply_apply]
  have logErr (x y : E) (hx : ‖x‖ ≤ K * r) (hy : ‖y‖ ≤ K * r) :
      ‖pairLog g x y - (y - x)‖ ≤ L * r ^ 2 := by
    have hxy := max_le hx hy
    calc
      _ ≤ B * (max ‖x‖ ‖y‖) ^ 2 := hLog x y (hxy.trans_lt hsmallK)
      _ ≤ B * (K * r) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hxy 2) hB
      _ = _ := by dsimp [L]; ring
  let x₀ := e.symm q₀
  have hx₀ := hslab x₀ (memQ q₀ hq₀)
  have he₀ : ‖pairLog g 0 x₀ - x₀‖ ≤ L * r ^ 2 := by
    simpa only [sub_zero] using logErr 0 x₀ (by simp only [norm_zero]; positivity) hx₀.1
  have hproj₀ : p₀ (pairLog g 0 x₀) = p₀ b := congrArg Prod.fst hfibre
  have hproj₃ : p₁ (pairLog g 0 x₀) = p₁ b := congrArg Prod.snd hfibre
  have boundProj (l : E →L[ℝ] ℝ) (hl : l (pairLog g 0 x₀) = l b) :
      |l (x₀ - b)| ≤ ‖l‖ * (L * r ^ 2) := by
    have heq : l (x₀ - b) = -l (pairLog g 0 x₀ - x₀) := by simp only [map_sub, hl]; ring
    rw [heq, abs_neg, ← Real.norm_eq_abs]
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left he₀ (norm_nonneg _))
  have hs₀ : |s₀ (x₀ - b)| ≤ K * r ^ 2 := by
    simpa only [map_sub, b, map_smul, hsw.1, smul_zero, sub_zero] using hx₀.2.1
  have hs₁ : |s₁ (x₀ - b)| ≤ K * r ^ 2 := by
    simpa only [map_sub, b, map_smul, hsw.2, smul_zero, sub_zero] using hx₀.2.2
  have hcentroid : ‖x₀ - b‖ ≤ M * P * r ^ 2 := by
    rw [mul_assoc]
    have h0 := boundProj (p₀) hproj₀
    have h3 := boundProj p₁ hproj₃
    have hP0 : ‖p₀‖ * L ≤ P := by
      dsimp [P]
      nlinarith only [mul_nonneg (norm_nonneg p₁) hL, hK]
    have hP3 : ‖p₁‖ * L ≤ P := by
      dsimp [P]
      nlinarith only [mul_nonneg (norm_nonneg (p₀)) hL, hK]
    have hPK : K ≤ P := by
      dsimp [P]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) hL)
    refine hnorm _ (P * r ^ 2) (by positivity) ?_ ?_ ?_ ?_
    · rw [← mul_assoc] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hP0 (sq_nonneg r))
    · rw [← mul_assoc] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right hP3 (sq_nonneg r))
    · exact hs₀.trans (mul_le_mul_of_nonneg_right hPK (sq_nonneg r))
    · exact hs₁.trans (mul_le_mul_of_nonneg_right hPK (sq_nonneg r))
  obtain ⟨q, hq, hqdist, y, _, R, hR, hdist, _, hhalf, hcone⟩ :=
    hcontacts (r ^ 2) (sq_pos_of_pos hrp)
  let x := e.symm q
  have hx := hslab x (memQ q hq)
  have hxb : ‖x - b‖ ≤ A * r ^ 2 := by
    have hh := (e.symm : F →L[ℝ] E).le_opNorm (q - q₀)
    change ‖e.symm (q - q₀)‖ ≤ _ at hh
    rw [map_sub] at hh
    have hm := mul_le_mul_of_nonneg_left hqdist.le (norm_nonneg (e.symm : F →L[ℝ] E))
    have ht := norm_add_le (x - x₀) (x₀ - b)
    rw [sub_add_sub_cancel] at ht
    have hh' : ‖x - x₀‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * dist q q₀ := by
      simpa only [dist_eq_norm] using hh
    dsimp [A]
    nlinarith only [ht, hh', hm, hcentroid]
  have hyq : ‖y - q‖ = R := by rwa [← dist_eq_norm, dist_comm]
  let ν := R⁻¹ • (y - q)
  have hν : ‖ν‖ = 1 := by
    change ‖R⁻¹ • (y - q)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hyq, inv_mul_cancel₀ hR.ne']
  change tangentCone Q' q = {u | 0 ≤ ⟪y - q, u⟫_ℝ} at hhalf
  change tangentCone Q' q = positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' at hcone
  have hhalf' : tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} := by
    rw [hhalf]
    ext u
    simp only [mem_setOf_eq, ν, real_inner_smul_left, mul_nonneg_iff_of_pos_left (inv_pos.mpr hR)]
  have hgen : G ⊆ Q := (subset_shortHull g G).trans subset_closure
  have hsupp (a : E) (ha : a ∈ G) : 0 ≤ ⟪ν, e (pairLog g x a)⟫_ℝ := by
    have hm : e (pairLog g x a) ∈ tangentCone Q' q := by
      rw [hcone]
      apply subset_closure
      exact ⟨e a, ⟨a, hgen ha, rfl⟩, 1, zero_le_one, by simp only [x, e.symm_apply_apply, one_smul]⟩
    rwa [hhalf'] at hm
  have hExp' (u : E) (hu : ‖u‖ ≤ W) : ‖g.endpoint (0, r • u) - r • u‖ ≤ (B * W ^ 2) * r ^ 2 := by
    have hbound : ‖r • u‖ ≤ W * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm W r]
      exact mul_le_mul_of_nonneg_left hu hrp.le
    have hh := (hExp (r • u) (hbound.trans_lt hsmallW)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbound 2) hB)
    simpa only [mul_pow, mul_assoc] using hh
  have herror (a u : E) (ha : a ∈ G)
      (hu : ‖a - r • u‖ ≤ (B * W ^ 2) * r ^ 2) :
      ‖pairLog g x a - r • (u - (1 / 3 : ℝ) • w)‖ ≤ D * r ^ 2 := by
    have hh := logErr x a hx.1 (hslab a (hgen ha)).1
    have heq : pairLog g x a - r • (u - (1 / 3 : ℝ) • w) =
        (pairLog g x a - (a - x)) + ((a - r • u) - (x - b)) := by
      simp only [smul_sub, smul_smul, b]
      rw [show r * (1 / 3 : ℝ) = r / 3 by ring]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (by
      have hh' := (norm_sub_le (a - r • u) (x - b)).trans (add_le_add hu hxb)
      dsimp [D]
      linarith only [add_le_add hh hh'])
  have hvW : ‖v‖ ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have hwW : ‖w‖ ≤ W := le_add_of_nonneg_left (norm_nonneg _)
  have hminus : g.endpoint (0, r • (-v)) ∈ G := by simp [G, radialTriangle, smul_neg, neg_smul]
  have hplus : g.endpoint (0, r • v) ∈ G := by simp [G, radialTriangle]
  have hapex : g.endpoint (0, r • w) ∈ G := by simp [G, radialTriangle]
  have h0 : -(J * r) ≤ ⟪ν, e (-v - (1 / 3 : ℝ) • w)⟫_ℝ := by
    have hh := herror _ (-v) hminus (hExp' (-v) (by simpa only [norm_neg] using hvW))
    simpa only [J, neg_mul] using support_lower_bound e ν hν.le hrp hh (hsupp _ hminus)
  have h1 : -(J * r) ≤ ⟪ν, e (v - (1 / 3 : ℝ) • w)⟫_ℝ := by
    have hh := herror _ v hplus (hExp' v hvW)
    simpa only [J, neg_mul] using support_lower_bound e ν hν.le hrp hh (hsupp _ hplus)
  have h2 : -(J * r) ≤ ⟪ν, e (w - (1 / 3 : ℝ) • w)⟫_ℝ := by
    simpa only [J, neg_mul] using
      support_lower_bound e ν hν.le hrp (herror _ w hapex (hExp' w hwW)) (hsupp _ hapex)
  simp only [map_sub, map_neg, map_smul, inner_sub_right, inner_neg_right, real_inner_smul_right] at h0 h1 h2
  refine ⟨q, hq, ν, hν, hhalf', hxb.trans ?_, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [mul_nonneg hJ (sq_nonneg r)]
  all_goals
    first
    | change -((A + 3 * J) * r) ≤ ⟪ν, e v⟫_ℝ
    | change ⟪ν, e v⟫_ℝ ≤ (A + 3 * J) * r
    | change -((A + 3 * J) * r) ≤ ⟪ν, e w⟫_ℝ
    | change ⟪ν, e w⟫_ℝ ≤ (A + 3 * J) * r
    linarith only [h0, h1, h2, mul_nonneg hA hrp.le, mul_nonneg hJ hrp.le]


set_option maxHeartbeats 950000 in
/-- The three generator support inequalities control the normal of any
regular contact at quadratic distance from the radial centroid. -/
theorem eventually_radialTriangle_support_bounds {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃L[ℝ] F) (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : E)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hslab : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialTriangle g r v w)), ‖x‖ ≤ K * r) :
    ∃ J ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ closure (shortHull g (radialTriangle g r v w)),
      ∀ ν : F, ‖ν‖ ≤ 1 → ‖x - (r / 3) • w‖ ≤ C * r ^ 2 →
      (∀ a ∈ radialTriangle g r v w, 0 ≤ ⟪ν, e (pairLog g x a)⟫_ℝ) →
      |⟪ν, e v⟫_ℝ| ≤ J * r ∧ |⟪ν, e w⟫_ℝ| ≤ J * r := by
  obtain ⟨B, hB, δ, hδ, hExp, hLog⟩ := exists_quadratic_errors g hΓ
  let W := ‖v‖ + ‖w‖
  let D := B * K ^ 2 + C + B * W ^ 2
  let J := ‖(e : E →L[ℝ] F)‖ * D
  have hJ : 0 ≤ J := by dsimp [J, D]; positivity
  refine ⟨3 * J, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt hδ K, eventually_mul_lt hδ W,
    hslab] with r hr hsmallK hsmallW hslab
  have hrp : 0 < r := hr
  intro x hx ν hν hxb hsupp
  let G := radialTriangle g r v w
  let Q := closure (shortHull g G)
  have hgen : G ⊆ Q := (subset_shortHull g G).trans subset_closure
  have logErr (a : E) (ha : a ∈ G) : ‖pairLog g x a - (a - x)‖ ≤ (B * K ^ 2) * r ^ 2 := by
    have hxy := max_le (hslab x hx) (hslab a (hgen ha))
    calc
      _ ≤ B * (max ‖x‖ ‖a‖) ^ 2 := hLog x a (hxy.trans_lt hsmallK)
      _ ≤ B * (K * r) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hxy 2) hB
      _ = _ := by ring
  have hExp' (u : E) (hu : ‖u‖ ≤ W) : ‖g.endpoint (0, r • u) - r • u‖ ≤ (B * W ^ 2) * r ^ 2 := by
    have hbound : ‖r • u‖ ≤ W * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm W r]
      exact mul_le_mul_of_nonneg_left hu hrp.le
    have hh := (hExp (r • u) (hbound.trans_lt hsmallW)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbound 2) hB)
    simpa only [mul_pow, mul_assoc] using hh
  have htest (u : E) (hu : ‖u‖ ≤ W) (ha : g.endpoint (0, r • u) ∈ G) :
      -(J * r) ≤ ⟪ν, e (u - (1 / 3 : ℝ) • w)⟫_ℝ := by
    let a := g.endpoint (0, r • u)
    have hh := logErr a ha
    have heq : pairLog g x a - r • (u - (1 / 3 : ℝ) • w) =
        (pairLog g x a - (a - x)) + ((a - r • u) - (x - (r / 3) • w)) := by
      simp only [smul_sub, smul_smul]
      rw [show r * (1 / 3 : ℝ) = r / 3 by ring]
      abel
    have he : ‖pairLog g x a - r • (u - (1 / 3 : ℝ) • w)‖ ≤ D * r ^ 2 := by
      rw [heq]
      exact (norm_add_le _ _).trans (by
        have hh' := (norm_sub_le (a - r • u) (x - (r / 3) • w)).trans
          (add_le_add (hExp' u hu) hxb)
        dsimp [D]
        linarith only [add_le_add hh hh'])
    simpa only [J, neg_mul] using support_lower_bound e ν hν hrp he (hsupp _ ha)
  have hvW : ‖v‖ ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have hwW : ‖w‖ ≤ W := le_add_of_nonneg_left (norm_nonneg _)
  have h0 := htest (-v) (by simpa only [norm_neg] using hvW)
    (by simp [G, radialTriangle, smul_neg, neg_smul])
  have h1 := htest v hvW (by simp [G, radialTriangle])
  have h2 := htest w hwW (by simp [G, radialTriangle])
  simp only [map_sub, map_neg, map_smul, inner_sub_right, inner_neg_right, real_inner_smul_right] at h0 h1 h2
  exact ⟨abs_le.mpr ⟨by linarith only [h0, h1, h2], by linarith only [h0, h1, h2]⟩,
    abs_le.mpr ⟨by linarith only [h0, h1, h2], by linarith only [h0, h1, h2]⟩⟩

/-- A point at quadratic distance from the radial centroid cannot be one of
the three generators when the centroid is separated at first order. -/
theorem eventually_radialTriangle_centroid_away
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : E)
    (hw : w ≠ 0) (hvp : (1 / 3 : ℝ) • w ≠ v) (hvm : (1 / 3 : ℝ) • w ≠ -v)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : E, ‖x - (r / 3) • w‖ ≤ C * r ^ 2 →
      x ∉ radialTriangle g r v w := by
  obtain ⟨B, hB, δ, hδ, hExp, _⟩ := exists_quadratic_errors g hΓ
  let W := ‖v‖ + ‖w‖
  let D := C + B * W ^ 2
  let b := (1 / 3 : ℝ) • w
  have hp : 0 < ‖v - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvp.symm)
  have hm : 0 < ‖-v - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvm.symm)
  have hw' : 0 < ‖w - b‖ := by
    rw [show w - b = (2 / 3 : ℝ) • w by dsimp [b]; module]
    exact norm_pos_iff.mpr (smul_ne_zero (by norm_num) hw)
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt hδ W, eventually_mul_lt hp D,
    eventually_mul_lt hm D, eventually_mul_lt hw' D] with r hr hsmall hp hm hw'
  have hrp : 0 < r := hr
  intro x hx
  have exclude (u : E) (hu : ‖u‖ ≤ W) (hu' : D * r < ‖u - b‖) :
      x ≠ g.endpoint (0, r • u) := by
    intro he
    have hb : ‖r • u‖ ≤ W * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm W r]
      exact mul_le_mul_of_nonneg_left hu hrp.le
    have he' := (hExp (r • u) (hb.trans_lt hsmall)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hB)
    have ht := norm_add_le (r • u - x) (x - (r / 3) • w)
    rw [sub_add_sub_cancel, show r • u - (r / 3) • w = r • (u - b) by
        simp only [b, smul_sub, smul_smul]; congr 2; ring,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrp, norm_sub_rev (r • u) x] at ht
    rw [← he] at he'
    have hlt := mul_lt_mul_of_pos_left hu' hrp
    dsimp [D] at hlt
    nlinarith only [ht, he', hx, hlt]
  have hvW : ‖v‖ ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have hwW : ‖w‖ ≤ W := le_add_of_nonneg_left (norm_nonneg _)
  simp only [radialTriangle, mem_insert_iff, mem_singleton_iff]
  exact fun h => h.elim
    (by simpa only [smul_neg, neg_smul] using exclude (-v) (by simpa only [norm_neg] using hvW) hm)
    (fun h' => h'.elim (exclude v hvW hp) (exclude w hwW hw'))

end KKM.ShortRadialTriangle

#print axioms KKM.ShortRadialTriangle.eventually_radial_base_phase
