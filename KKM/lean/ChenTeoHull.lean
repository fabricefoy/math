import ChenTeoMinimization
import ShortGeodesicCenter
import KerrStationaryBall

/-! Nonclosed three-point hulls for the explicit Chen–Teo chart metric. -/

open Filter Metric Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace ChenTeo

open KKM.Kerr (I X)
open KKM.CoordinateMetricJet KKM.ShortChordJacobiJet KKM.CovariantJacobi KKM.ShortGeodesicChart KKM.ParallelJacobi
open KKM.HullInterpolation KKM.TangentChord KKM.ShortRadialTriangle KKM.ShortSegmentMinimization
open KKM.AffineSubchord KKM.VariationalFlow KKM.PositiveTangentCone
open KKM.GibbonsHawkingFamily (coordinateDot metric_unit_support outside_hull_of_no_chord tangentCone_image)

noncomputable def triangle
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point)
    (r : ℝ) : Set X :=
  {g.endpoint (point, (-r) • direction 2), g.endpoint (point, r • direction 2),
    g.endpoint (point, r • direction 3)}

private theorem eventually_small {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, K*r < δ := by
  have hc : Continuous (fun r : ℝ => K*r) := continuous_const.mul continuous_id
  have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
  rw [mul_zero] at ht
  exact (ht.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds

private theorem directions_separated :
    direction 3 ≠ 0 ∧ (1/3 : ℝ) • direction 3 ≠ direction 2 ∧
      (1/3 : ℝ) • direction 3 ≠ -direction 2 := by
  have h₃ : (frameEquiv.symm (direction 3)) 3 = scaleDir 3 := by
    simp [direction_coords, axis, Pi.single_apply]
  have h₂ : (frameEquiv.symm (direction 2)) 3 = 0 := by
    simp (disch := decide) [direction_coords, axis, Pi.single_apply]
  refine ⟨smul_ne_zero (scaleDir_ne_zero 3) (frame_ne_zero 3), ?_, ?_⟩
  · intro h
    have he := congrArg (fun z : X => (frameEquiv.symm z) 3) h
    change (frameEquiv.symm ((1/3 : ℝ) • direction 3)) 3 =
      (frameEquiv.symm (direction 2)) 3 at he
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, h₃, h₂] at he
    exact (scaleDir_ne_zero 3) ((mul_eq_zero.mp he).resolve_left (by norm_num))
  · intro h
    have he := congrArg (fun z : X => (frameEquiv.symm z) 3) h
    change (frameEquiv.symm ((1/3 : ℝ) • direction 3)) 3 =
      (frameEquiv.symm (-direction 2)) 3 at he
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, h₃, map_neg, Pi.neg_apply, h₂, neg_zero] at he
    exact (scaleDir_ne_zero 3) ((mul_eq_zero.mp he).resolve_left (by norm_num))

private theorem eventually_chord_moving
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point) :
    ∀ᶠ z in 𝓝 (point, (0 : X)),
      (g.path z 0).1 ≠ (g.path z 1).1 →
      ∀ a ∈ Icc (0 : ℝ) 1, (g.path z a).2 ≠ 0 := by
  let Γ := metricChristoffel metric
  have hΓ : ContDiffAt ℝ 2 Γ point := christoffel_smooth point_domain
  have hquad (x v : X) (k : ℝ) :
      christoffelAcceleration Γ (x, k • v) = k ^ 2 • christoffelAcceleration Γ (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hA := short_geodesic_affine_data g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  let V : Set X := {q | (q, (0 : X)) ∈ g.source}
  have hV : V ∈ 𝓝 point :=
    (continuous_id.prodMk continuous_const).continuousAt (x := point)
      (g.source_open.mem_nhds g.rest_mem)
  filter_upwards [hA, g.stays_near V hV] with z hz hsrc
  intro hne a ha hstop
  have hsame (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) : (g.path z a).1 = (g.path z b).1 := by
    have he : affinePhase (g.path z) a b 0 = ((g.path z a).1, 0) := by
      simp [affinePhase, hstop]
    have hSource := hsrc a ha
    have heq := congrArg Prod.fst ((hz.2 a ha b hb).2.2 ⟨zero_le_one, le_rfl⟩)
    rw [he, g.stationary _ hSource 1 ⟨zero_le_one, le_rfl⟩] at heq
    simpa only [affinePhase, mul_one, add_sub_cancel] using heq
  exact hne ((hsame 0 ⟨le_rfl, zero_le_one⟩).symm.trans (hsame 1 ⟨zero_le_one, le_rfl⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Every sufficiently small radial triangle has a missing regular contact
in its compact, full-dimensional closed hull. No interior chord of the
closed hull passes through that contact. -/
theorem eventually_chenTeo_hull_missing_contact
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (triangle g r)
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧ Q ⊆ {q | Domain q} ∧
      (∀ a ∈ Q, ∀ b ∈ Q, (a,b) ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, IsMinimizingSegment g (a,b)) ∧
      ∃ q ∈ Q \ H, ∃ N : X, metricPairing metric q N N = 1 ∧
        tangentCone Q q = {w | 0 ≤ metricPairing metric q N w} ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q) := by
  let Γ := metricChristoffel metric
  let Γ₀ : X → X →L[ℝ] X →L[ℝ] X := fun x => Γ (x + point)
  let s : ShortExponential (christoffelAcceleration Γ₀) (0 : X) := g.center
  let shift : X ≃ₜ X := Homeomorph.addRight point
  let v := direction 2
  let w := direction 3
  let d := frame 0
  let l := (ContinuousLinearMap.proj 0 : X →L[ℝ] ℝ).comp (frameEquiv.symm : X →L[ℝ] X)
  have hΓ : ContDiffAt ℝ 2 Γ point := christoffel_smooth point_domain
  have hΓ₀ : ContDiffAt ℝ 2 Γ₀ 0 := by
    change ContDiffAt ℝ 2 (Γ ∘ (fun x : X => x + point)) 0
    exact ContDiffAt.comp (F := X) (G := X →L[ℝ] X →L[ℝ] X) 0
      (show ContDiffAt ℝ 2 Γ ((0 : X) + point) by rwa [zero_add])
      (contDiff_id.contDiffAt.add contDiff_const.contDiffAt)
  have hτ : Tendsto (fun x : X => x + point) (𝓝 0) (𝓝 point) := by
    have hc : Continuous (fun x : X => x + point) := continuous_id.add continuous_const
    simpa only [zero_add] using hc.continuousAt (x := (0 : X)).tendsto
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ₀ x a b = Γ₀ x b a :=
    (hτ.eventually (domain_near point_domain)).mono fun x hx => christoffel_symmetric hx
  have hv : l v = 0 := by
    change (frameEquiv.symm (direction 2)) 0 = 0
    simp (disch := decide) [axis, Pi.single_apply]
  have hw : l w = 0 := by
    change (frameEquiv.symm (direction 3)) 0 = 0
    simp (disch := decide) [axis, Pi.single_apply]
  have hd : 0 < l d := by
    change 0 < (frameEquiv.symm (frame 0)) 0
    rw [← fromFrame_axis, ← frameEquiv_apply, frameEquiv.symm_apply_apply]
    simp [axis]
  have hSpan (S : Submodule ℝ X) (h₁ : v ∈ S) (h₂ : w ∈ S)
      (hj : MapsTo (curvatureOperator Γ₀ 0 v) S S) : S = ⊤ := by
    rw [ShortExponential.center_christoffel_curvature
      (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) v] at hj
    exact generator_span S h₁ h₂ hj
  obtain ⟨K,hK,C,hC,hcontact⟩ :=
    eventually_radialTriangle_transverse_contact s hΓ₀ hsym ec v w d l hv hw hd hSpan
  obtain ⟨J,hJ,hsupport⟩ := eventually_radialTriangle_support_bounds ec s hΓ₀ v w hK hC
    (hcontact.mono fun _ h => h.2.2.1)
  have haway := eventually_radialTriangle_centroid_away s hΓ₀ v w
    directions_separated.1 directions_separated.2.1 directions_separated.2.2 hC
  have hInt := eventually_radialTriangle_interior s hΓ₀ hsym v w hSpan ec
  have hMove : Tendsto (fun ab : X × X => ab + (point,point))
      (𝓝 ((0 : X), (0 : X))) (𝓝 (point,point)) := by
    have hc : Continuous (fun ab : X × X => ab + (point,point)) := continuous_id.add continuous_const
    simpa only [Prod.mk_add_mk, zero_add] using hc.continuousAt (x := ((0 : X),(0 : X))).tendsto
  have hRest : Tendsto g.endpointChart.symm (𝓝 (point,point)) (𝓝 (point,(0 : X))) := by
    have h := (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at he
    rwa [he] at h
  have hJets := eventually_chord_jacobi_zeros g hΓ
    ((domain_near point_domain).mono fun _ h => christoffel_symmetric h)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    (g.eventually_center_segments.and
      (((hRest.comp hMove).eventually (hJets.and (eventually_chord_moving g))).and
        (hMove.eventually (eventually_segment_minimizes g))))
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp nearby_tests_excluded
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp (domain_near point_domain)
  filter_upwards [self_mem_nhdsWithin,hcontact,hInt,hsupport,haway,
    eventually_small hδ K,eventually_small hρ K,eventually_small hρ J,eventually_small hε K] with
    r hr hc hi ht ha hrδ hrρ hrJ hrε
  let G := radialTriangle s r v w
  let H := shortHull s G
  let Q := closure H
  let Q' := ec '' Q
  let Hₐ := shortHull g (triangle g r)
  let Qₐ := closure Hₐ
  obtain ⟨hc,hseg,hbnd,Qc,hQc,ν,hν,hcentroid,_,hcone,hlog⟩ := hc
  let x := ec.symm Qc
  let q := x + point
  have hQcQ : Qc ∈ Q' := by
    have hclose : IsClosed Q' := (hc.image ec.continuous).isClosed
    have hx : Qc ∈ closure Q' := hQc.1
    rwa [hclose.closure_eq] at hx
  have hxQ : x ∈ Q := by
    obtain ⟨y,hy,he⟩ := hQcQ
    simpa only [x, ← he, ec.symm_apply_apply] using hy
  have hsupp (a : X) (hA : a ∈ G) : 0 ≤ ⟪ν, ec (pairLog s x a)⟫_ℝ := by
    have hAQ := subset_closure (subset_shortHull s G hA)
    have hlogA : ec (pairLog s x a) ∈ tangentCone Q' Qc := by
      rw [hlog]
      exact subset_closure ⟨ec a, ⟨a,hAQ,rfl⟩,1,zero_le_one,by
        simp only [x,ec.symm_apply_apply,one_smul]⟩
    rwa [hcone] at hlogA
  obtain ⟨hsv,hsw⟩ := ht x hxQ ν hν.le hcentroid hsupp
  let m := ec.symm ν
  have hm : m ≠ 0 := by
    intro hz
    have h := congrArg ec hz
    simp only [m, ec.apply_symm_apply, ec.map_zero] at h
    simp [h] at hν
  have hν' : ec m = ν := ec.apply_symm_apply ν
  have hsv' : |coordinateDot m v| ≤ J*r := by rw [dot_ec, hν']; exact hsv
  have hsw' : |coordinateDot m w| ≤ J*r := by rw [dot_ec, hν']; exact hsw
  have htest : (q, coordinateDot m v, coordinateDot m w) ∈ ball (point, (0 : ℝ), (0 : ℝ)) ρ := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨by simpa only [q, dist_eq_norm, add_sub_cancel_right] using (hbnd x hxQ).trans_lt hrρ,
      by simpa only [Real.dist_eq, sub_zero] using hsv'.trans_lt hrJ,
      by simpa only [Real.dist_eq, sub_zero] using hsw'.trans_lt hrJ⟩
  have hnear (a b : X) (hA : a ∈ Q) (hB : b ∈ Q) :=
    hδsub (show (a,b) ∈ ball ((0 : X), (0 : X)) δ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [dist_zero_right] using (hbnd a hA).trans_lt hrδ,
        by simpa only [dist_zero_right] using (hbnd b hB).trans_lt hrδ⟩)
  have hG : shift '' G = triangle g r := by
    simp only [G,radialTriangle,triangle,Set.image_insert_eq,Set.image_singleton]
    have he (u : X) : shift (s.endpoint (0,u)) = g.endpoint (point,u) := g.center_radial_endpoint u
    rw [he,he,he]
  have hH : shift '' H = Hₐ := by
    change shift '' shortHull s G = shortHull g (triangle g r)
    rw [← hG]
    apply shortHull_image_of_segment_map
    intro a hA b hB
    obtain ⟨hS,hA',_,he⟩ := (hnear a b (subset_closure hA) (subset_closure hB)).1
    exact ⟨hS,hA',fun t _ => he t⟩
  have hQ : shift '' Q = Qₐ := (shift.image_closure H).trans (congrArg closure hH)
  have hQA (a : X) (ha : a ∈ Qₐ) : Domain a := by
    rw [← hQ] at ha
    obtain ⟨y,hy,rfl⟩ := ha
    apply hεsub
    change dist (y + point) point < ε
    simpa only [dist_eq_norm, add_sub_cancel_right] using (hbnd y hy).trans_lt hrε
  have hQAseg (a b : X) (ha : a ∈ Qₐ) (hb : b ∈ Qₐ) :
      (a,b) ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Qₐ := by
    rw [← hQ] at ha hb
    obtain ⟨y,hy,rfl⟩ := ha
    obtain ⟨z,hz,rfl⟩ := hb
    refine ⟨(hnear y z hy hz).1.2.1,fun t ht => ?_⟩
    rw [← hQ]
    refine ⟨s.segment (y,z) t,(hseg (y,z) hy hz).2 t ht,?_⟩
    exact ((hnear y z hy hz).1.2.2.2 t).symm
  have hMin (a b : X) (ha : a ∈ Qₐ) (hb : b ∈ Qₐ) : IsMinimizingSegment g (a,b) := by
    rw [← hQ] at ha hb
    obtain ⟨y,hy,rfl⟩ := ha
    obtain ⟨z,hz,rfl⟩ := hb
    exact (hnear y z hy hz).2.2
  let L := dotCLM m
  have hconeQ : tangentCone Qₐ q = {u | 0 ≤ L u} := by
    rw [← hQ]
    change tangentCone ((fun z => z + point) '' Q) (x + point) = _
    rw [tangentCone_translate Q x point]
    have he := tangentCone_image ec Q x
    rw [show ec x = Qc from ec.apply_symm_apply Qc,hcone] at he
    ext u
    have hh : u ∈ tangentCone Q x ↔ ec u ∈ ec '' tangentCone Q x :=
      ⟨mem_image_of_mem ec,by rintro ⟨z,hz,h⟩; exact ec.injective h ▸ hz⟩
    rw [hh,← he]
    change (0 ≤ ⟪ν,ec u⟫_ℝ) ↔ 0 ≤ L u
    rw [show L u = coordinateDot m u from dotCLM_apply _ _, dot_ec, hν']
  have hNo (a : X) (hA : a ∈ Q) (b : X) (hB : b ∈ Q) (hab : a ≠ b) (t : ℝ)
      (ht : t ∈ Ioo (0 : ℝ) 1) : s.segment (a,b) t ≠ x := by
    intro he
    let ab : X × X := (a,b) + (point,point)
    let z := g.endpointChart.symm ab
    have hlocal := hnear a b hA hB
    have hdom : ab ∈ g.segmentDomain := hlocal.1.2.1
    have ha' : ab.1 ∈ Qₐ := by rw [← hQ]; exact mem_image_of_mem shift hA
    have hb' : ab.2 ∈ Qₐ := by rw [← hQ]; exact mem_image_of_mem shift hB
    have hcpath : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Qₐ := (hQAseg _ _ ha' hb').2
    have hne' : (g.path z 0).1 ≠ (g.path z 1).1 := by
      change g.segment ab 0 ≠ g.segment ab 1
      rw [g.segment_zero hdom,g.segment_one hdom]
      exact fun h => hab (add_right_cancel h)
    have hhere : (g.path z t).1 = q :=
      (hlocal.1.2.2.2 t).trans (congrArg (fun a : X => a + point) he)
    have hvel := hlocal.2.1.2 hne' t (Ioo_subset_Icc_self ht)
    let k := ‖ec (g.path z t).2‖⁻¹
    have hU : ‖ec (k • (g.path z t).2)‖ = 1 := by
      have hk : 0 < ‖ec (g.path z t).2‖ := norm_pos_iff.mpr
        (fun h => hvel (ec.injective (by simpa using h)))
      rw [map_smul,norm_smul,Real.norm_eq_abs,show |k| = k from abs_of_pos (inv_pos.mpr hk),
        show k = _ from rfl,inv_mul_cancel₀ hk.ne']
    have hj := hlocal.2.1.1 Qₐ (fun ab _ ha hb => (hQAseg _ _ ha hb).2) hcpath t ht L
      (hhere.symm ▸ hconeQ)
    change L (g.path z t).2 = 0 ∧ ∀ k' : ℝ, ∀ w' : X, L w' = 0 →
      L (curvature Γ (g.path z t).1 (k' • (g.path z t).2) w') = 0 ∧
      L (jacobiDerivative Γ (g.path z t).1 (k' • (g.path z t).2) w') = 0 at hj
    rw [hhere] at hj
    have hu : coordinateDot m (k • (g.path z t).2) = 0 := by
      rw [← dotCLM_apply, map_smul, hj.1, smul_zero]
    have hno := hρsub htest ν (ec (k • (g.path z t).2)) hν hU
    simp only [ec.symm_apply_apply] at hno
    apply hno rfl rfl hu
    intro z hz
    have hh := hj.2 k z (by simpa only [L, dotCLM_apply] using hz)
    simpa only [L, dotCLM_apply] using hh
  have hmiss : x ∉ H := outside_hull_of_no_chord s G x
    (ha x hcentroid) (fun a hA b hB => (hseg (a,b) hA hB).1) hNo
  have hqQ : q ∈ Qₐ := by rw [← hQ]; exact mem_image_of_mem shift hxQ
  have hnH : q ∉ Hₐ := by
    rw [← hH]
    rintro ⟨z,hz,he⟩
    exact hmiss (shift.injective (show shift z = shift x from he) ▸ hz)
  have hiₐ : (interior Qₐ).Nonempty := by
    rw [← hQ,← shift.image_interior]
    exact hi.image _
  have hcompact : IsCompact Qₐ := by rw [← hQ]; exact hc.image shift.continuous
  have hNoₐ : ∀ a ∈ Qₐ, ∀ b ∈ Qₐ, a ≠ b →
      ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q := by
    rw [← hQ]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne t ht
    have hab : a ≠ b := fun he => hne (congrArg shift he)
    rw [show g.segment (shift a,shift b) t = s.segment (a,b) t + point from
      (hnear a b ha hb).1.2.2.2 t]
    exact fun h => hNo a ha b hb hab t ht (add_right_cancel h)
  obtain ⟨N,b,hb,hN,hpair⟩ :=
    metric_unit_support metric q m (metric_posDef (hQA q hqQ)) hm
  have hconeN : tangentCone Qₐ q = {u | 0 ≤ metricPairing metric q N u} := by
    rw [hconeQ]
    ext u
    change (0 ≤ L u) ↔ 0 ≤ metricPairing metric q N u
    rw [hpair, mul_nonneg_iff_of_pos_left hb, show L u = coordinateDot m u from dotCLM_apply _ _]
  have hNotClosed : ¬ IsClosed Hₐ := by
    intro h
    have hEq : Qₐ = Hₐ := h.closure_eq
    exact hnH (hEq ▸ hqQ)
  exact ⟨hNotClosed, hcompact, hiₐ, hQA, (fun a ha b hb => hQAseg a b ha hb),
    (fun a ha b hb => hMin a b ha hb), q, ⟨hqQ, hnH⟩, N, hN, hconeN, hNoₐ⟩

theorem chenTeo_has_nonclosed_three_point_hulls :
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        ¬ IsClosed (shortHull g (triangle g r)) ∧ IsCompact (closure (shortHull g (triangle g r))) := by
  obtain ⟨g⟩ := exists_metric_shortExponential (metric_posDef point_domain)
    (fun i j => metric_smooth point_domain i j 2)
  exact ⟨g,(eventually_chenTeo_hull_missing_contact g).mono fun _ h => ⟨h.1,h.2.1⟩⟩

end ChenTeo
