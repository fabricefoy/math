import ComplexHyperbolicHullMix
import HullContactGeometry

/-! Relative frontier support in the spatial coordinates of a centered
negative-line chart. A compact local cut suffices for exterior projection. -/

open Complex Set Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace KKM.ComplexHyperbolic

open TangentChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

private theorem timeCoordinate_ne_zero (X : NegativeUnit E) : X.1.1 ≠ 0 := by
  intro h
  have hn := congrArg Complex.re X.property
  rw [pair_self, ofReal_re, h, norm_zero] at hn
  norm_num at hn
  nlinarith [sq_nonneg ‖X.1.2‖]

/-- The unique horizontal lift of a spatial coordinate at X. -/
noncomputable def spatialLift (X : NegativeUnit E) (u : E) : Lift E :=
  (⟪X.1.2, u⟫_ℂ / conj X.1.1, u)

theorem spatialLift_horizontal (X : NegativeUnit E) (u : E) :
    pair (spatialLift X u) X.1 = 0 := by
  unfold pair spatialLift
  simp only [div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).2 (timeCoordinate_ne_zero X)), sub_self]

theorem spatialLift_of_horizontal (X : NegativeUnit E) {v : Lift E} (hv : pair v X.1 = 0) :
    spatialLift X v.2 = v := by
  change (⟪X.1.2, v.2⟫_ℂ / conj X.1.1, v.2) = v
  exact Prod.ext ((div_eq_iff ((map_ne_zero (starRingEnd ℂ)).2
    (timeCoordinate_ne_zero X))).mpr (sub_eq_zero.mp hv)) rfl

private theorem spatialLift_continuous (X : NegativeUnit E) : Continuous (spatialLift X) :=
  ((continuous_const.inner continuous_id).div_const _).prodMk continuous_id

def spatialBall (X : NegativeUnit E) : Set E :=
  {u | (pair (spatialLift X u) (spatialLift X u)).re < 1}

theorem spatialBall_open (X : NegativeUnit E) : IsOpen (spatialBall X) :=
  isOpen_lt (Complex.continuous_re.comp
    (continuous_pair.comp ((spatialLift_continuous X).prodMk (spatialLift_continuous X)))) continuous_const

private theorem zero_mem_spatialBall (X : NegativeUnit E) : (0 : E) ∈ spatialBall X := by
  have he : spatialLift X (0 : E) = 0 := by simp [spatialLift]
  change (pair (spatialLift X 0) (spatialLift X 0)).re < 1
  rw [he, pair_zero_left, zero_re]
  exact zero_lt_one

private noncomputable def spatialProject (X : NegativeUnit E) (v : HorizontalBall X) :
    ↥(spatialBall X) :=
  ⟨v.1.2, by
    change (pair (spatialLift X v.1.2) (spatialLift X v.1.2)).re < 1
    rw [spatialLift_of_horizontal X v.property.1]
    exact v.property.2⟩

/-- Delete the time coordinate in the horizontal ball. -/
private noncomputable def spatialHomeomorph (X : NegativeUnit E) :
    HorizontalBall X ≃ₜ ↥(spatialBall X) := by
  let lift : ↥(spatialBall X) → HorizontalBall X :=
    fun u => ⟨spatialLift X u.1, spatialLift_horizontal X _, u.property⟩
  refine ⟨⟨spatialProject X, lift, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    exact Subtype.ext (spatialLift_of_horizontal X v.property.1)
  · intro u
    rfl
  · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
  · exact ((spatialLift_continuous X).comp continuous_subtype_val).subtype_mk _

noncomputable def spatialChart (X : NegativeUnit E) :
    Point E ≃ₜ ↥(spatialBall X) := (affineChart X).trans (spatialHomeomorph X)

noncomputable def spatialCoord (X : NegativeUnit E) (p : Point E) : E :=
  (chartValue X p).2

private theorem spatialCoord_inducing (X : NegativeUnit E) :
    Topology.IsInducing (spatialCoord X) :=
  Topology.IsInducing.subtypeVal.comp (spatialChart X).isEmbedding.isInducing

open Classical in
private noncomputable def spatialRay (X : NegativeUnit E) (u : E) : Point E :=
  if h : u ∈ spatialBall X then (spatialChart X).symm ⟨u, h⟩ else point X

private theorem spatialRay_coord (X : NegativeUnit E) (p : Point E) :
    spatialRay X (spatialCoord X p) = p := by
  classical
  change spatialRay X ((spatialChart X p).1) = p
  unfold spatialRay
  rw [dif_pos (spatialChart X p).property]
  exact (spatialChart X).symm_apply_apply p

private theorem spatialRay_continuousOn (X : NegativeUnit E) :
    ContinuousOn (spatialRay X) (spatialBall X) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (spatialBall X).restrict (spatialRay X) = (spatialChart X).symm := by
    funext u
    classical
    exact dif_pos u.property
  rw [he]
  exact (spatialChart X).symm.continuous

theorem chartLog_at_center (X : NegativeUnit E) (q : Point E) :
    chartLog X (point X) q = movingLog X q := by
  have hX : chartUnitLift X (point X) = X := by
    apply Subtype.ext
    change (normalizeNegative (X.1 + chartValue X (point X)) _).1 = X.1
    rw [normalizeNegative_val, chartValue_self, add_zero, X.property]
    norm_num
  have hV : chartPush X.1 X.1 (chartValue X q) = chartValue X q := by
    simp [chartPush, chartScale, X.property, chartValue_horizontal]
  rw [chartLog, hX]
  unfold movingLog
  change chartPush X.1 X.1 (_ • chartValue X q) = _ • chartValue X q
  rw [chartPush_smul, hV]

theorem chartLog_at_center_pos_smul (X : NegativeUnit E) (q : Point E) :
    ∃ r : ℝ, 0 < r ∧ chartLog X (point X) q = r • chartValue X q := by
  by_cases h : point X = q
  · subst q
    exact ⟨1, zero_lt_one, by rw [chartLog_self, chartValue_self, smul_zero]⟩
  let L := chDist (point X) q
  have hL : 0 < L := dist_pos.mpr h
  have ht : 0 < Real.tanh L := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hL) (Real.cosh_pos _)
  refine ⟨L / Real.tanh L, div_pos hL ht, ?_⟩
  rw [chartLog_at_center, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem chartValue_mem_centered_cone {Q : Set (Point E)} (hQ : ChordConvex Q)
    (X : NegativeUnit E) (hx : point X ∈ Q) {q : Point E} (hq : q ∈ Q) :
    chartValue X q ∈ tangentCone (chartImage X Q) 0 := by
  obtain ⟨r, hr, he⟩ := chartLog_at_center_pos_smul X q
  have h := chartLog_mem_arcVelocities X hQ hx hq
  rw [chartValue_self, he] at h
  have hz : (0 : Lift E) ∈ chartImage X Q := ⟨point X, hx, chartValue_self X⟩
  have hp := smul_mem_tangentCone hz (inv_nonneg.mpr hr.le) (subset_closure h)
  rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hp

set_option maxHeartbeats 1000000 in
/-- At a frontier point the cone is proper in the horizontal space.
The exterior projections are taken onto a compact local chart cut. -/
theorem centered_cone_support_of_frontier [FiniteDimensional ℝ E] {Q : Set (Point E)}
    (hQ : ChordConvex Q) (hc : IsClosed Q) (X : NegativeUnit E)
    (hfront : point X ∈ frontier Q) :
    ∃ N : Lift E, N ≠ 0 ∧ pair N X.1 = 0 ∧
      ∀ v ∈ tangentCone (chartImage X Q) 0, 0 ≤ (pair v N).re := by
  classical
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hx : point X ∈ Q := hc.closure_eq ▸ hfront.1
  let S := spatialCoord X '' Q
  have hzero : spatialCoord X (point X) = 0 := by simp [spatialCoord, chartValue_self]
  have hzS : (0 : E) ∈ S := ⟨point X, hx, hzero⟩
  have hzfront : (0 : E) ∉ interior S := by
    intro hi
    apply hfront.2
    have he : spatialCoord X ⁻¹' S = Q :=
      (Topology.IsEmbedding.subtypeVal.comp (spatialChart X).isEmbedding).injective.preimage_image Q
    have h : point X ∈ spatialCoord X ⁻¹' interior S := by
      change spatialCoord X (point X) ∈ interior S
      rwa [hzero]
    have ho : IsOpen (spatialCoord X ⁻¹' interior S) :=
      isOpen_interior.preimage (spatialCoord_inducing X).continuous
    exact interior_maximal (he ▸ preimage_mono interior_subset) ho h
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp
    ((spatialBall_open X).mem_nhds (zero_mem_spatialBall X))
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hRU : Metric.closedBall (0 : E) R ⊆ spatialBall X :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  let P := closure S ∩ Metric.closedBall (0 : E) R
  have hcompact : IsCompact P := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closure.inter Metric.isClosed_closedBall) inter_subset_right
  have hS : P ⊆ S := by
    intro u hu
    let y := (spatialChart X).symm ⟨u, hRU hu.2⟩
    have hy : spatialCoord X y = u := by
      change ((spatialChart X) ((spatialChart X).symm ⟨u, hRU hu.2⟩)).1 = u
      rw [(spatialChart X).apply_symm_apply]
    have hym : y ∈ Q := by
      rw [← hc.closure_eq, (spatialCoord_inducing X).closure_eq_preimage_closure_image]
      change spatialCoord X y ∈ closure S
      rw [hy]
      exact hu.1
    exact ⟨y, hym, hy⟩
  have hPfront : (0 : E) ∈ frontier P :=
    ⟨subset_closure ⟨subset_closure hzS, Metric.mem_closedBall_self hR.le⟩,
      fun h => hzfront (interior_mono hS h)⟩
  let L (p q : E) :=
    if p ∈ Metric.ball (0 : E) R then (chartLog X (spatialRay X p) (spatialRay X q)).2 else 0
  have hb : Metric.ball (0 : E) R ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds _ hR
  have hcont (q : E) (_hq : q ∈ P) : ContinuousAt (fun p => L p q) 0 := by
    have hRay : ContinuousAt (spatialRay X) (0 : E) := (spatialRay_continuousOn X).continuousAt
      ((spatialBall_open X).mem_nhds (zero_mem_spatialBall X))
    have hPair : ContinuousAt (fun p : E => (spatialRay X p, spatialRay X q)) 0 :=
      hRay.prodMk continuousAt_const
    have hLog : Continuous (fun p : Point E × Point E => (chartLog X p.1 p.2).2) :=
      continuous_snd.comp (chartLog_continuous X)
    have hl' := hLog.continuousAt.comp (x := (0 : E)) hPair
    change ContinuousAt (fun p => (chartLog X (spatialRay X p) (spatialRay X q)).2) 0 at hl'
    apply hl'.congr
    filter_upwards [hb] with p hp
    exact (if_pos hp).symm
  have harc (p : E) (hp : p ∈ P) (q : E) (hq : q ∈ P) : L p q ∈ arcVelocities P p := by
    by_cases hb' : p ∈ Metric.ball (0 : E) R
    · obtain ⟨y, hy, rfl⟩ := hS hp
      obtain ⟨z, hz, rfl⟩ := hS hq
      obtain ⟨f, hf₀, hf, hfQ⟩ := chartLog_mem_arcVelocities X hQ hy hz
      have hd : HasDerivAt (fun t => (f t).2) (chartLog X y z).2 0 :=
        (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.comp_hasDerivAt 0 hf
      have hf₀' : (f 0).2 = spatialCoord X y := congrArg Prod.snd hf₀
      simp only [L, if_pos hb', spatialRay_coord]
      refine ⟨fun t => (f t).2, hf₀', hd, ?_⟩
      have ht := hd.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [hf₀'] at ht
      filter_upwards [hfQ, ht.eventually (Metric.isOpen_ball.mem_nhds hb')] with t htQ htR
      obtain ⟨w, hw, he⟩ := htQ
      exact ⟨subset_closure ⟨w, hw, congrArg Prod.snd he⟩, Metric.ball_subset_closedBall htR⟩
    · simp only [L, if_neg hb']
      exact ⟨fun _ => p, rfl, hasDerivAt_const _ _, Eventually.of_forall (fun _ => hp)⟩
  obtain ⟨ν, hν, hsupport⟩ :=
    HullContactGeometry.supporting_normal_of_frontier hcompact hPfront L hcont harc
  have hPsign {u : E} (hu : u ∈ P) : 0 ≤ ⟪ν, u⟫_ℝ := by
    obtain ⟨q, _, rfl⟩ := hS hu
    obtain ⟨c, hc', he⟩ := chartLog_at_center_pos_smul X q
    have hR0 : spatialRay X (0 : E) = point X := hzero ▸ spatialRay_coord X (point X)
    have h0 : (0 : E) ∈ Metric.ball (0 : E) R := Metric.mem_ball_self hR
    have h := hsupport _ hu
    simp only [L, if_pos h0, hR0, spatialRay_coord, he] at h
    change 0 ≤ ⟪ν, c • spatialCoord X q⟫_ℝ at h
    rw [real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right h hc'
  have hcone : tangentCone (chartImage X Q) 0 ⊆ {v | 0 ≤ ⟪ν, v.2⟫_ℝ} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.inner continuous_snd))
    rintro w ⟨f, hf₀, hf, hfQ⟩
    have hg : HasDerivAt (fun s => (f s).2) w.2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.comp_hasDerivAt 0 hf
    have hg₀ : (f 0).2 = 0 := by rw [hf₀]; rfl
    have ht : Tendsto (fun s : ℝ => (f s).2) (𝓝[>] 0) (𝓝 0) :=
      hg₀ ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hs : Tendsto (fun s : ℝ => s⁻¹ • (f s).2) (𝓝[>] 0) (𝓝 w.2) := by
      simpa only [slope_def_field, zero_add, hg₀, sub_zero] using hg.tendsto_slope_zero_right
    change 0 ≤ ⟪ν, w.2⟫_ℝ
    apply ge_of_tendsto (tendsto_const_nhds.inner hs)
    filter_upwards [hfQ, ht.eventually hb, self_mem_nhdsWithin] with s hsQ hsR hs₀
    obtain ⟨q, hq, he⟩ := hsQ
    have hmem : (f s).2 ∈ P :=
      ⟨subset_closure ⟨q, hq, congrArg Prod.snd he⟩, Metric.ball_subset_closedBall hsR⟩
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hs₀)) (hPsign hmem)
  let N := horizontalProjection X.1 (0, ν)
  have he (v : Lift E) (hv : pair v X.1 = 0) : (pair v N).re = ⟪ν, v.2⟫_ℝ := by
    simp only [N, horizontalProjection, pair_add_right, pair_smul_right, hv, mul_zero, add_zero]
    change (⟪ν, v.2⟫_ℂ - v.1 * conj 0).re = _
    rw [map_zero, mul_zero, sub_zero]
    rfl
  have hN : N ≠ 0 := by
    intro hz
    have h := he (spatialLift X ν) (spatialLift_horizontal X ν)
    rw [hz, pair_zero_right, zero_re] at h
    change 0 = ⟪ν, ν⟫_ℝ at h
    rw [real_inner_self_eq_norm_sq, hν] at h
    norm_num at h
  exact ⟨N, hN, pair_horizontal X _, fun v hv => by
    rw [he v (chart_tangentCone_horizontal X hv)]
    exact hcone hv⟩

theorem centered_cone_proper_of_frontier [FiniteDimensional ℝ E] {Q : Set (Point E)}
    (hQ : ChordConvex Q) (hc : IsClosed Q) (X : NegativeUnit E)
    (hfront : point X ∈ frontier Q) :
    tangentCone (chartImage X Q) 0 ≠ {v | pair v X.1 = 0} := by
  obtain ⟨N, hN, hNX, hs⟩ := centered_cone_support_of_frontier hQ hc X hfront
  intro he
  have hw : -N ∈ tangentCone (chartImage X Q) 0 := by
    rw [he]
    change pair (-N) X.1 = 0
    rw [← neg_one_smul ℂ N, pair_smul_left, hNX, mul_zero]
  have hn := hs _ hw
  rw [← neg_one_smul ℂ N, pair_smul_left, neg_mul, one_mul, neg_re] at hn
  have hp := horizontal_pos (x := X.1) (v := N) (by rw [X.property]; norm_num) hNX hN
  linarith

/-- Every horizontal direction is realized by an arc at an interior ray. -/
theorem centered_arc_of_interior {Q : Set (Point E)} (X : NegativeUnit E)
    (hx : point X ∈ interior Q) {v : Lift E} (hv : pair v X.1 = 0) :
    v ∈ arcVelocities (chartImage X Q) 0 := by
  have hopen : IsOpenMap (spatialCoord X) :=
    ((spatialBall_open X).isOpenMap_subtype_val).comp (spatialChart X).isOpenMap
  have hmem : (0 : E) ∈ spatialCoord X '' interior Q :=
    ⟨point X, hx, by simp [spatialCoord, chartValue_self]⟩
  have hS : spatialCoord X '' Q ∈ 𝓝 (0 : E) :=
    mem_of_superset ((hopen _ isOpen_interior).mem_nhds hmem) (image_mono interior_subset)
  have hc : Tendsto (fun s : ℝ => s • v.2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => s • v.2) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨fun s : ℝ => s • v, zero_smul ℝ v, ?_, ?_⟩
  · simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  · filter_upwards [hc.eventually hS] with s hs
    obtain ⟨p, hp, he⟩ := hs
    have hhor : pair (s • v) X.1 = 0 := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), pair_smul_left, hv, mul_zero]
    refine ⟨p, hp, ?_⟩
    change (chartValue X p).2 = (s • v).2 at he
    rw [← spatialLift_of_horizontal X (chartValue_horizontal X p),
      ← spatialLift_of_horizontal X hhor, he]

#print axioms centered_cone_support_of_frontier
#print axioms centered_cone_proper_of_frontier

end KKM.ComplexHyperbolic
