import EinsteinKahlerCap
import GibbonsHawkingNonclosed

/-! The local repeated-Weyl criterion after supplying the conformal Kähler
chart from the classical structure theorem. -/

open Filter Set Metric
open scoped Topology InnerProductSpace Matrix BigOperators

namespace KKM.EinsteinRepeatedHull

open GaussLemma ShortGeodesicChart ParallelJacobi EinsteinRepeatedJacobi
  EinsteinChordCalibration EinsteinKahlerAxis EinsteinKahlerCap WeylJacobiCompression
  MaximizingHullContact EinsteinPolarChord ShortHullTrapping HullInterpolation
  ProductHullContact TangentChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chart form of the conformal Kähler input and its simple Weyl eigenform.
The scale function is the logarithm of the conformal length factor. -/
structure KahlerWeylAt (m hat : MetricConnection E) (κ : ℝ)
    (I : E → E →L[ℝ] E) (f : E → ℝ) (G : E → E)
    (simple repeated : E → ℝ) (x : E) : Prop where
  domain : m.domain ∈ 𝓝 x
  hat_domain : x ∈ hat.domain
  metric_smooth : ContDiffAt ℝ 2 m.g x
  symbols_diff : DifferentiableAt ℝ m.Γ x
  complex_diff : DifferentiableAt ℝ I x
  complex_sq : ∀ v, I x (I x v) = -v
  complex_isometric : ∀ v w, m.g x (I x v) (I x w) = m.g x v w
  scale_diff : DifferentiableAt ℝ f x
  scale : hat.g =ᶠ[𝓝 x] fun y => Real.exp (2*f y) • m.g y
  gradient : ∀ v, m.g x (G x) v = fderiv ℝ f x v
  parallel : ∀ v w, covariantEnd hat.Γ I x v w = 0
  blocks : ∃ (e : I4 → E) (n : I3 → ℝ), MetricFrame (m.g x) e ∧
    (∀ i j, m.g x (e i) (e j) = if i = j then 1 else 0) ∧ n ⬝ᵥ n = 1 ∧
    ricci m.Γ x e = κ • ContinuousLinearMap.id ℝ E ∧
    (∀ i j, GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) (-1) (-1) i j = 0) ∧
    GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) 1 1 =
      repeatedBlock n (simple x) (repeated x) ∧
    ∀ i j, m.g x (I x (e i)) (e j) =
      ∑ k, n k * GibbonsHawkingFamily.selfDualCoeff k i j

private theorem chart_spectral {m hat : MetricConnection E} {κ : ℝ}
    {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ} {x : E}
    (h : KahlerWeylAt m hat κ I f G simple repeated x)
    (T : E ≃L[ℝ] E) (hT : ∀ v w, m.g x (T v) (T w) = ⟪v,w⟫_ℝ)
    (u : E) (hu : ⟪u,u⟫_ℝ = 1) (s : ℝ) :
    let w := T.symm (I x (T u))
    let J := T.symm.toContinuousLinearMap.comp
      ((curvatureOperator m.Γ x (s • T u)).comp T.toContinuousLinearMap)
    ⟪w,w⟫_ℝ = 1 ∧ ⟪u,w⟫_ℝ = 0 ∧
      (∀ v z, ⟪v,J z⟫_ℝ = ⟪J v,z⟫_ℝ) ∧
      ∀ v, ⟪u,v⟫_ℝ = 0 →
        J v = (s^2*(κ/3+repeated x/2)) • v +
          ((s^2*((simple x-repeated x)/2))*⟪w,v⟫_ℝ) • w := by
  obtain ⟨e,n,he,ho,hn,hRic,hm,hp,hform⟩ := h.blocks
  have hAxis := axis_of_normalized_weyl_form (m.g x) e he
    (m.symmetric _ (mem_of_mem_nhds h.domain)) (I x) n hform (T u)
  simp only [hAxis]
  exact transported_repeated_jacobi m h.domain h.metric_smooth h.symbols_diff e he ho κ
    (simple x) (repeated x) n hn hRic hm hp T hT u hu s

private theorem tendsto_eval_id {ι : Type*} {l : Filter ι} {R : ι → E →L[ℝ] E} {v : ι → E}
    {w : E} (hR : Tendsto R l (𝓝 (ContinuousLinearMap.id ℝ E))) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => R i (v i)) l (𝓝 w) := by
  have h : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  simpa only [ContinuousLinearMap.id_apply] using h.continuousAt.tendsto.comp (hR.prodMk_nhds hv)

private theorem normalize_positive_smul (v : E) (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) :
    ‖s • v‖⁻¹ • (s • v) = v := by
  simp [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hv,smul_smul,hs.ne']

variable [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
/-- Apply the signed polar exclusion to the actual short-hull chords, with
their spectral data, axis derivative, and normal all in the same frame. -/
theorem no_repeated_hull_contact_family {ι : Type*} {l : Filter ι} [l.NeBot]
    {m hat : MetricConnection E} {κ : ℝ}
    {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hAt : ∀ᶠ x in 𝓝 0, KahlerWeylAt m hat κ I f G simple repeated x)
    (hG : ContinuousAt G 0)
    (hsgn : (∀ᶠ x in 𝓝 0, repeated x < simple x) ∨ (∀ᶠ x in 𝓝 0, simple x < repeated x))
    (L : E →L[ℝ] E) (gen : ι → Set E) (radius : ι → ℝ) (z : ι → E × E)
    (hz : Tendsto z l (𝓝 (0, (0 : E))))
    (hballs : ∀ᶠ i in l, gen i ⊆ coordinateBall (ContinuousLinearEquiv.refl ℝ E) 0 (radius i) ∧
      ∀ ab : E × E, ab.1 ∈ coordinateBall (ContinuousLinearEquiv.refl ℝ E) 0 (radius i) →
        ab.2 ∈ coordinateBall (ContinuousLinearEquiv.refl ℝ E) 0 (radius i) →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1,
          g.segment ab t ∈ coordinateBall (ContinuousLinearEquiv.refl ℝ E) 0 (radius i))
    (hpath : ∀ᶠ i in l, ∀ t ∈ Icc 0 1, (g.path (z i) t).1 ∈ closure (shortHull g (gen i)))
    (P : ∀ i, ParallelFrame (fun t => m.Γ (g.path (z i) t).1 (g.path (z i) t).2))
    (a : ι → ℝ) (ha : ∀ᶠ i in l, a i ∈ Ioo 0 1)
    (hv : ∀ᶠ i in l, (z i).2 ≠ 0) (ν : ι → E) {ν₀ U₀ : E}
    {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (hn : Tendsto ν l (𝓝 ν₀)) (hU₀ : ‖U₀‖ = 1)
    (hU : Tendsto (fun i => ‖(g.path (z i) (a i)).2‖⁻¹ • (g.path (z i) (a i)).2) l (𝓝 U₀))
    (hν : ∀ᶠ i in l,
      let K := outward (tangentCone (closure (shortHull g (gen i))) (g.path (z i) (a i)).1)
      ν i ∈ K ∧ 0 ≤ ε i ∧ ∀ n ∈ K, ‖L n‖ ≤ ε i * ‖n‖)
    (hIU₀ : L (I 0 U₀) ≠ 0)
    (hmix : ⟪I 0 U₀,ν₀⟫_ℝ = 0 →
      let d₀ := axisVelocity (innerSL ℝ) (I 0) (G 0) U₀
      ⟪d₀,ν₀⟫_ℝ ≠ 0 ∧ L d₀ ≠ 0) :
    False := by
  let q i t := (g.path (z i) t).1
  let vel i t := (g.path (z i) t).2
  let K i := tangentCone (closure (shortHull g (gen i))) (q i (a i))
  have hdom : m.domain ∈ 𝓝 (0 : E) := hAt.mono fun _ h => mem_of_mem_nhds h.domain
  have hAt₀ := hAt.self_of_nhds
  have hsym : ∀ᶠ y : E in 𝓝 0, ∀ u v, m.Γ y u v = m.Γ y v u :=
    hAt.mono fun y hy => m.torsion_free y (mem_of_mem_nhds hy.domain)
  obtain ⟨A,_,hA,hFA,hRA⟩ := exists_radial_calibration g hdom hΓon h0
  let e i := A (z i).1
  let s i := ‖(e i).symm (z i).2‖
  let u i := (s i)⁻¹ • (e i).symm (z i).2
  let T i := calibratedChord g A (z i) (P i)
  let R i := (T i (a i)).symm.toContinuousLinearMap
  let F i := (T i (a i)).toContinuousLinearMap
  let w i t := (T i t).symm (I (q i t) (T i t (u i)))
  let x i := ContinuousLinearMap.adjoint (F i) (ν i)
  let d i := R i (axisVelocity (m.g (q i (a i))) (I (q i (a i))) (G (q i (a i))) (T i (a i) (u i)))
  let c i t := (s i)^2*(κ/3+repeated (q i t)/2)
  let α i t := (s i)^2*((simple (q i t)-repeated (q i t))/2)
  have hfirst : Tendsto (fun i => (z i).1) l (𝓝 0) := continuous_fst.continuousAt.tendsto.comp hz
  have hnear := hz.eventually (g.stays_near _ hAt)
  have hsourced := hz.eventually (g.source_open.mem_nhds g.rest_mem)
  have hha := ha.mono fun _ h => Ioo_subset_Icc_self h
  obtain ⟨hF,hR,_⟩ := shrinking_calibrated_chords g hdom hΓ.continuousAt A hA hFA hRA hz P hha
  have hcalib : ∀ᶠ i in l, ∀ t ∈ Icc 0 1, ∀ v w,
      m.g (q i t) (T i t v) (T i t w) = ⟪v,w⟫_ℝ := by
    filter_upwards [hsourced,hnear,hfirst.eventually hA] with i hi hh he t ht
    exact calibratedChord_pairing g A hi (P i) (fun t ht => mem_of_mem_nhds (hh t ht).domain)
      he ht
  have hcal : ∀ᶠ i in l, 0 < s i ∧ ⟪u i,u i⟫_ℝ = 1 ∧
      (∀ t ∈ Icc 0 1, vel i t = s i • T i t (u i)) ∧ HasDerivAt (w i) (s i • d i) (a i) := by
    filter_upwards [ha, hv, hsourced, hnear, hfirst.eventually hA] with i hi hvi hzi hk hAi
    have H := hk (a i) (Ioo_subset_Icc_self hi)
    exact calibrated_chord_axis_derivative g A hzi hvi (P i)
      (fun t ht => mem_of_mem_nhds (hk t ht).domain) hAi hi I (G (q i (a i)))
      H.hat_domain H.complex_diff H.complex_sq H.complex_isometric H.scale_diff.hasFDerivAt
      H.scale H.gradient H.parallel
  have hq : Tendsto (fun i => q i (a i)) l (𝓝 0) := by
    intro b hb
    change ∀ᶠ i in l, q i (a i) ∈ b
    filter_upwards [hz.eventually (g.stays_near b hb),hha] with i hi ht
    exact hi _ ht
  have hu : Tendsto u l (𝓝 U₀) := by
    have hV := tendsto_eval_id hR hU
    have hnormalize := (hV.norm.inv₀ (by rw [hU₀]; exact one_ne_zero)).smul hV
    have hlim : Tendsto (fun i => ‖R i (‖vel i (a i)‖⁻¹ • vel i (a i))‖⁻¹ •
        R i (‖vel i (a i)‖⁻¹ • vel i (a i))) l (𝓝 U₀) := by
      simpa only [hU₀,inv_one,one_smul] using hnormalize
    apply hlim.congr'
    filter_upwards [hcal,hha] with i hi hti
    have hvi : vel i (a i) ≠ 0 := by
      rw [hi.2.2.1 _ hti]
      apply smul_ne_zero hi.1.ne'
      intro hz
      have hzero := (T i (a i)).injective (hz.trans (map_zero _).symm)
      rw [hzero,inner_zero_left] at hi
      exact (zero_ne_one hi.2.1).elim
    have hnorm : ‖u i‖ = 1 := by
      have hh := hi.2.1
      rw [real_inner_self_eq_norm_sq] at hh
      nlinarith only [hh,norm_nonneg (u i)]
    have he : R i (‖vel i (a i)‖⁻¹ • vel i (a i)) =
        (‖vel i (a i)‖⁻¹ * s i) • u i := by
      rw [map_smul]
      conv_lhs => arg 2; arg 2; rw [hi.2.2.1 _ hti]
      simp only [R,map_smul,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply,smul_smul]
    rw [he]
    exact normalize_positive_smul _ hnorm (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hvi)) hi.1)
  have hUt := tendsto_eval_id hF hu
  have hIlim := hAt₀.complex_diff.continuousAt.tendsto.comp hq
  have hIU : Tendsto (fun i => I (q i (a i)) (T i (a i) (u i))) l (𝓝 (I 0 U₀)) := by
    have hh : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hh.continuousAt.tendsto.comp (hIlim.prodMk_nhds hUt)
  have hw : Tendsto (fun i => w i (a i)) l (𝓝 (I 0 U₀)) := tendsto_eval_id hR hIU
  have hB0 : m.g (0 : E) = (innerSL ℝ : Pairing E) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    exact h0 v
  have hd : Tendsto d l (𝓝 (axisVelocity (innerSL ℝ) (I 0) (G 0) U₀)) := by
    rw [← hB0]
    have hmetric : ContinuousAt m.g (0 : E) := hAt₀.metric_smooth.continuousAt
    exact normalized_axis_velocity_tendsto (hmetric.tendsto.comp hq)
      hIlim (hG.tendsto.comp hq) hUt hR
  have hx : Tendsto x l (𝓝 ν₀) := by
    have h := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.continuousAt.tendsto.comp hF
    rw [ContinuousLinearMap.adjoint_id] at h
    exact tendsto_eval_id h hn
  obtain ⟨δ,hδ,hconf⟩ := confinement_under_converging_frames (Q := K) (P := L) (T := F)
    hR hε (hν.mono fun i hi => ⟨fun v => (T i (a i)).apply_symm_apply v, hi.2⟩)
  have hsg : (∀ᶠ i in l, ∀ᶠ t in 𝓝 (a i), 0 < α i t) ∨
      (∀ᶠ i in l, ∀ᶠ t in 𝓝 (a i), α i t < 0) := by
    rcases hsgn with hsgn | hsgn
    · left
      filter_upwards [hcal,ha,hz.eventually (g.stays_near _ hsgn)] with i hi ha hs
      filter_upwards [Icc_mem_nhds ha.1 ha.2] with t ht
      exact mul_pos (sq_pos_of_pos hi.1) (by linarith only [hs t ht])
    · right
      filter_upwards [hcal,ha,hz.eventually (g.stays_near _ hsgn)] with i hi ha hs
      filter_upwards [Icc_mem_nhds ha.1 ha.2] with t ht
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hi.1) (by linarith only [hs t ht])
  apply no_confined_shortHull_chord_family g hΓ hsym L gen radius z hz hballs hpath P e a s w c α
    x d hδ hw hx hd hIU₀ hmix hsg
  filter_upwards [ha,hcal,hcalib,hν,hconf,hnear] with i hi hc hp hn hf hk
  have hFt (t : ℝ) (ht : t ∈ Icc 0 1) :
      (T i t).toContinuousLinearMap = (P i).P t ∘L (e i).toContinuousLinearMap := by
    change (calibratedChord g A (z i) (P i) t).toContinuousLinearMap = _
    rw [calibratedChord,dif_pos ht]
    rfl
  have hRt (t : ℝ) (ht : t ∈ Icc 0 1) (v : E) :
      (T i t).symm v = (e i).symm ((P i).Q t v) := by
    change (calibratedChord g A (z i) (P i) t).symm v = _
    rw [calibratedChord,dif_pos ht]
    rfl
  let Rv := (e i).symm ((P i).Q (a i) (vel i (a i)))
  have hRv : Rv = s i • u i := by
    rw [show Rv = (T i (a i)).symm (vel i (a i)) from (hRt _ (Ioo_subset_Icc_self hi) _).symm,
      hc.2.2.1 _ (Ioo_subset_Icc_self hi),map_smul,ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨hi,?_,?_,hc.2.2.2,hc.1,?_⟩
  · rw [← hFt _ (Ioo_subset_Icc_self hi)]
    exact support_under_frame (F i) hn.1
  · rw [← hFt _ (Ioo_subset_Icc_self hi)]
    exact hf
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hJ := chart_spectral (hk t ht') (T i t) (hp t ht') (u i) hc.2.1 (s i)
    let V := curvatureOperator m.Γ (q i t) (vel i t)
    have heq (v : E) :
        ((e i).symm.toContinuousLinearMap ∘L (P i).Q t ∘L
          V ∘L ((P i).P t ∘L (e i).toContinuousLinearMap)) v =
        (T i t).symm ((curvatureOperator m.Γ (q i t) (s i • T i t (u i))) (T i t v)) := by
      rw [← hc.2.2.1 t ht',hRt t ht']
      simp only [ContinuousLinearMap.comp_apply,← hFt t ht',V,ContinuousLinearEquiv.coe_coe]
    obtain ⟨hw1,hwo,hsymJ,hform⟩ := hJ
    have hperp (v : E) : ⟪Rv,v⟫_ℝ = 0 ↔ ⟪u i,v⟫_ℝ = 0 := by
      rw [hRv,real_inner_smul_left,mul_eq_zero]
      simp only [hc.1.ne',false_or]
    refine ⟨?_,?_,hw1,?_⟩
    · intro v z
      simpa only [ContinuousLinearMap.comp_apply] using
        (show ⟪v,((e i).symm.toContinuousLinearMap ∘L (P i).Q t ∘L
            V ∘L ((P i).P t ∘L (e i).toContinuousLinearMap)) z⟫_ℝ =
          ⟪((e i).symm.toContinuousLinearMap ∘L (P i).Q t ∘L
            V ∘L ((P i).P t ∘L (e i).toContinuousLinearMap)) v,z⟫_ℝ by
          rw [heq,heq]
          exact hsymJ v z)
    · change ⟪Rv,w i t⟫_ℝ = 0
      exact (hperp _).2 hwo
    · intro v hv
      change ⟪Rv,v⟫_ℝ = 0 at hv
      change ((e i).symm.toContinuousLinearMap ∘L (P i).Q t ∘L
        V ∘L ((P i).P t ∘L (e i).toContinuousLinearMap)) v = _
      rw [heq]
      exact hform v ((hperp _).1 hv)

omit [FiniteDimensional ℝ E] in
private theorem base_phase_tendsto {m : MetricConnection E}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) {ι : Type*} {l : Filter ι}
    {b d : ι → E} (hb : Tendsto b l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => g.endpointChart.symm (b i,d i)) l (𝓝 (0, (0 : E))) := by
  have hz := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hz
  have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  exact hz ▸ H.tendsto.comp (hb.prodMk_nhds hd)

omit [FiniteDimensional ℝ E] in
private theorem neq_segment_seed {m : MetricConnection E}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    {b d : E} (h : (b,d) ∈ g.segmentDomain) (hne : b ≠ d) :
    (g.endpointChart.symm (b,d)).2 ≠ 0 := by
  intro hz
  have hq := g.inverse_initial_position h.1.1
  have hphase : g.endpointChart.symm (b,d) = (b,0) := Prod.ext hq hz
  have hstay := g.stationary b (hphase ▸ h.1.2) 1 (by simp)
  apply hne
  have hh := g.segment_one h
  change (g.path (g.endpointChart.symm (b,d)) 1).1 = d at hh
  rwa [hphase,hstay] at hh

set_option maxHeartbeats 1600000 in
/-- Every objective maximizer is an omitted extreme point when the
two limiting Jacobi powers cannot both remain normal in the chosen cap. -/
theorem polar_extreme_corner {m : MetricConnection E}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (hmetric : ∀ᶠ x in 𝓝 (0 : E), m.domain ∈ 𝓝 x ∧ ContDiffAt ℝ 2 m.g x)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    {u v n : E} (huv : OrthonormalPair u v) (hn : ‖n‖ = 1) (hnN : plane u v n = 0)
    {η : ℝ} (hη : 0 < η)
    (hTest : ∀ U ν : E, ‖U‖ = 1 → ‖ν‖ = 1 → normal u v U = 0 →
      plane u v ν = 0 → ‖ν - n‖ ≤ η →
      let J := curvatureOperator m.Γ 0 U
      plane u v (J ν) ≠ 0 ∨ plane u v (J (J ν)) ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (corner g r u v)
      let Q := closure H
      let y := plane u v (cornerCompetitor g r u v)
      IsCompact Q ∧ Q.Nonempty ∧
        ∀ q ∈ Q, IsMaxOn (objective u v (-(M • n)) y r A) Q q → q ∉ H ∧
          ∀ b ∈ Q, ∀ d ∈ Q, b ≠ d → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q := by
  classical
  let gen r := corner g r u v
  let Q r := closure (shortHull g (gen r))
  let Y r := plane u v (cornerCompetitor g r u v)
  let NoChord r q := ∀ b ∈ Q r, ∀ d ∈ Q r, b ≠ d →
    ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q
  obtain ⟨M,hM,A,hA,D,hD,B,hB,K,hK,hcontact⟩ :=
    eventually_all_corner_maximizing_contacts g hΓ huv hn hnN hη
  obtain ⟨R,_,_,_,hslab⟩ := eventually_corner_slab g hΓ huv
  obtain ⟨ρ,hρ,hρdom⟩ := Metric.mem_nhds_iff.mp hmetric.self_of_nhds.1
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, R*r < ρ := by
    have h := (continuous_const (y := R)).mul continuous_id
    exact nhdsWithin_le_nhds (h.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using hρ)))
  let Good r := ∀ q ∈ Q r, IsMaxOn (objective u v (-(M • n)) (Y r) r A) (Q r) q → NoChord r q
  have hgood : ∀ᶠ r in 𝓝[>] 0, Good r := by
    by_contra hf
    let Bad : Set ℝ := {r | 0 < r ∧ R*r < ρ ∧
      (∀ t ∈ Q r, ‖t‖ ≤ R*r) ∧
      (∀ b ∈ Q r, ∀ d ∈ Q r, (b,d) ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment (b,d) t ∈ Q r) ∧
      ∃ y q ν : E, q ∈ Q r ∧ plane u v y = y ∧
        IsMaxOn (objective u v (-(M • n)) y r A) (Q r) q ∧
        ‖halfGradient u v (-(M • n)) y r A q‖ ≤ B*r^2 ∧
        ν ∈ outward (tangentCone (Q r) q) ∧ ‖ν‖ = 1 ∧ ‖ν-n‖ ≤ η ∧
        (∀ w ∈ outward (tangentCone (Q r) q), ‖plane u v w‖ ≤ D*r*‖w‖) ∧
        (∀ q₀ ∈ Q r, ‖m.Γ q₀‖ ≤ K) ∧
        ∃ b ∈ Q r, ∃ d ∈ Q r, b ≠ d ∧ ∃ t ∈ Ioo 0 1, g.segment (b,d) t = q}
    have hfb : ∃ᶠ r in 𝓝[>] 0, ¬ Good r := not_eventually.mp hf
    have hbad : ∃ᶠ r in 𝓝[>] 0, r ∈ Bad := by
      apply ((hfb.and_eventually hcontact).and_eventually (hslab.and (hsmall.and self_mem_nhdsWithin))).mono
      rintro r ⟨⟨hng, hmax⟩, hs, hsmall, hr⟩
      change ¬ (∀ q ∈ Q r, IsMaxOn (objective u v (-(M • n)) (Y r) r A) (Q r) q → NoChord r q) at hng
      push_neg at hng
      obtain ⟨q,hq,hm,hx⟩ := hng
      obtain ⟨ν,_,hgrad,hout,hnorm,hcap,hconf,hΓK⟩ := hmax.2.2.2 q hq hm
      change ¬ (∀ b ∈ Q r, ∀ d ∈ Q r, b ≠ d → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q) at hx
      push_neg at hx
      exact ⟨hr,hsmall,fun t ht => (hs.2.2 t ht).1,fun b hb d hd => hs.2.1 (b,d) hb hd,
        Y r,q,ν,hq,hmax.2.2.1,hm,hgrad,hout,hnorm,hcap,hconf,hΓK,hx⟩
    let l := (𝓝[>] (0 : ℝ)) ⊓ 𝓟 Bad
    haveI : l.NeBot := frequently_mem_iff_neBot.mp hbad
    obtain ⟨r₀,hr₀⟩ := exists_seq_tendsto l
    obtain ⟨hrNear,hrBad⟩ := tendsto_inf.mp hr₀
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_principal.mp hrBad)
    let r i := r₀ (i + N)
    have hr : Tendsto r atTop (𝓝 (0 : ℝ)) :=
      (hrNear.comp (tendsto_add_atTop_nat N)).mono_right nhdsWithin_le_nhds
    have hb (i : ℕ) : r i ∈ Bad := hN (i + N) (by omega)
    have hsize (i : ℕ) (t : E) (ht : t ∈ Q (r i)) : ‖t‖ ≤ R*r i := (hb i).2.2.1 t ht
    have hdom (i : ℕ) (t : E) (ht : t ∈ Q (r i)) : t ∈ m.domain := by
      apply hρdom
      rw [mem_ball,dist_zero_right]
      exact (hsize i t ht).trans_lt (hb i).2.1
    choose y q ν hq hy hmax hgrad hout hνnorm hνcap hνconf hΓK hchord using fun i => (hb i).2.2.2.2
    choose b' hb' d hd hne a ha hhit using hchord
    have hs (i : ℕ) := (hb i).2.2.2.1 _ (hb' i) _ (hd i)
    let z i := g.endpointChart.symm (b' i,d i)
    have hzS (i : ℕ) : z i ∈ g.source := (hs i).1.1.2
    have hz0 (i : ℕ) : (z i).2 ≠ 0 := neq_segment_seed g (hs i).1 (hne i)
    have hpath (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) :
        (g.path (z i) t).1 ∈ Q (r i) := (hs i).2 t ht
    have hzero {x : ℕ → E} (hx : ∀ i, x i ∈ Q (r i)) : Tendsto x atTop (𝓝 (0 : E)) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => hsize i _ (hx i))
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := R)).mul hr)
    have hz := base_phase_tendsto g (hzero hb') (hzero hd)
    let V i := (g.path (z i) (a i)).2
    let U i := ‖V i‖⁻¹ • V i
    have hdP : plane u v (-(M • n)) = 0 := by rw [map_neg,map_smul,hnN,smul_zero,neg_zero]
    have hvel (i : ℕ) : V i ≠ 0 := by
      obtain ⟨P⟩ := short_geodesic_parallelFrame g (hzS i)
        hΓon (fun t ht => hdom i _ (hpath i t ht))
      rw [show V i = (P.P (a i)) (z i).2 from
        short_chord_velocity_parallel g (hzS i) P (Ioo_subset_Icc_self (ha i))]
      intro he
      have h := congrArg (P.Q (a i)) he
      rw [P.QP _ (Ioo_subset_Icc_self (ha i)),map_zero] at h
      exact hz0 i h
    have hbound (i : ℕ) : ‖U i‖ = 1 ∧ ‖ν i‖ = 1 ∧ ‖ν i-n‖ ≤ η ∧
        ‖plane u v (ν i)‖ ≤ D*r i ∧ ‖normal u v (U i)‖^2 ≤ (A+B*K)*(r i)^2 := by
      have ht : (g.path (z i) (a i)).1 = q i := hhit i
      obtain ⟨h₁,h₂⟩ := normalized_chord_bound (hvel i)
        (short_chord_normal_velocity_bound g huv hdP (hy i) hA.le (hzS i) (ha i)
          (hpath i) (ht.symm ▸ hmax i) (ht.symm ▸ hgrad i) (hΓK i _ (hpath i _ (Ioo_subset_Icc_self (ha i)))))
      exact ⟨h₁,hνnorm i,hνcap i,by simpa only [hνnorm i,mul_one] using hνconf i _ (hout i),h₂⟩
    obtain ⟨φ,U₀,ν₀,hφ,hUl,hνl,hU₀,hν₀,hcap,hνN,hUN⟩ :=
      subsequence_limiting_contact_directions hr hbound
    have hpow := limiting_chord_polar_powers g hΓ hΓon hmetric h0
      (hz.comp hφ.tendsto_atTop) (Q ∘ r ∘ φ) (a ∘ φ)
      (Eventually.of_forall fun i => ⟨fun b _ h₁ h₂ => ((hb (φ i)).2.2.2.1 b.1 h₁ b.2 h₂).2,
        hpath (φ i),ha (φ i)⟩) (plane u v) hνl
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := D)).mul (hr.comp hφ.tendsto_atTop))
      hUl (Eventually.of_forall fun i => by
        have ht : (g.path (z (φ i)) (a (φ i))).1 = q (φ i) := hhit (φ i)
        dsimp only [Function.comp_apply]
        rw [ht]
        exact ⟨hout (φ i),mul_nonneg hD (hb (φ i)).1.le,hνconf (φ i)⟩)
    exact (hTest U₀ ν₀ hU₀ hν₀ hUN hνN hcap).elim (fun h => h hpow.1) (fun h => h hpow.2)
  refine ⟨M,hM,A,hA,?_⟩
  filter_upwards [hgood,hslab,hcontact] with r hg hs hc
  refine ⟨hs.1,hc.1,?_⟩
  intro q hq hmax
  have hno := hg q hq hmax
  obtain ⟨_,haway,_⟩ := hc.2.2.2 q hq hmax
  exact ⟨KKM.GibbonsHawkingFamily.outside_hull_of_no_chord g (gen r) q haway
    (fun b hb d hd => (hs.2.1 (b,d) hb hd).1) hno,hno⟩

set_option maxHeartbeats 1200000 in
/-- For the equal-curvature product tensor the maximizer selected in the
mixed generator plane is extreme and missing from the short hull. -/
theorem equal_product_extreme_corner {m : MetricConnection E}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (hmetric : ∀ᶠ x in 𝓝 (0 : E), m.domain ∈ 𝓝 x ∧ ContDiffAt ℝ 2 m.g x)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ) (F : ProductHullContact.V ≃ₗ[ℝ] E)
    (hF : ∀ x y, ⟪F x,F y⟫_ℝ = ProductHullContact.pairing x y) {κ : ℝ} (hk : κ ≠ 0)
    (hJ : ∀ x y, curvatureOperator m.Γ 0 (F x) (F y) = F (ProductHullContact.productJacobi κ x y)) :
    let u := F (ProductHullContact.plane 1 0)
    let v := F (ProductHullContact.plane 0 1)
    let n := -F (ProductHullContact.normal (Real.sqrt 2/2) (Real.sqrt 2/2))
    ∃ M : ℝ, 0 < M ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (corner g r u v)
      let Q := closure H
      let y := plane u v (cornerCompetitor g r u v)
      IsCompact Q ∧ Q.Nonempty ∧
        ∀ q ∈ Q, IsMaxOn (objective u v (-(M • n)) y r A) Q q → q ∉ H ∧
          ∀ b ∈ Q, ∀ d ∈ Q, b ≠ d → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q := by
  let p := ProductHullContact.plane
  let N := ProductHullContact.normal
  let Pair := ProductHullContact.pairing
  let u := F (p 1 0)
  let v := F (p 0 1)
  let c := Real.sqrt 2 / 2
  let n := -F (N c c)
  have hc₂ : c^2 = 1/2 := by
    dsimp only [c]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc : 1/8 < c := by nlinarith
  have huu : ⟪u,u⟫_ℝ = 1 := by norm_num [u,p,hF,pairing_plane]
  have hvv : ⟪v,v⟫_ℝ = 1 := by norm_num [v,p,hF,pairing_plane]
  have huv₀ : ⟪u,v⟫_ℝ = 0 := by norm_num [u,v,p,hF,pairing_plane]
  have huv : OrthonormalPair u v := ⟨huu,hvv,huv₀⟩
  have hn : ‖n‖ = 1 := by
    have h : ⟪n,n⟫_ℝ = 1 := by
      rw [show ⟪n,n⟫_ℝ = c*c + c*c from by simp only [n,N,inner_neg_left,inner_neg_right,neg_neg,hF,pairing_normal]]
      nlinarith
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg n]
  have hnN : plane u v n = 0 := by
    have h₁ : ⟪u,n⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simp only [n,u,N,p,inner_neg_left,hF,plane_normal_orthogonal,neg_zero]
    have h₂ : ⟪v,n⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simp only [n,v,N,p,inner_neg_left,hF,plane_normal_orthogonal,neg_zero]
    simp [MaximizingHullContact.plane,h₁,h₂]
  refine polar_extreme_corner g hΓ hΓon hmetric h0 huv hn hnN (η := 1/8) (by norm_num) ?_
  intro U ν hU hν hUN hνN hcap
  let x := ⟪u,U⟫_ℝ
  let y := ⟪v,U⟫_ℝ
  let a := Pair (F.symm ν) (N 1 0)
  let b := Pair (F.symm ν) (N 0 1)
  have hlinear (s t : ℝ) : F (p s t) = s • u + t • v := by
    have h : p s t = s • p 1 0 + t • p 0 1 := by
      simp only [p,ProductHullContact.plane,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
      apply Prod.ext <;> apply Prod.ext <;> ring
    rw [h,map_add,map_smul,map_smul]
  have hU' : U = F (p x y) := by
    rw [hlinear, ← show plane u v U = x • u + y • v from rfl]
    exact sub_eq_zero.mp hUN
  have hxy : x^2 + y^2 = 1 := by
    have h := congrArg (fun z => ⟪z,z⟫_ℝ) hU'
    change ⟪U,U⟫_ℝ = ⟪F (p x y),F (p x y)⟫_ℝ at h
    rw [real_inner_self_eq_norm_sq,hU,hF] at h
    change (1 : ℝ)^2 = ProductHullContact.pairing (ProductHullContact.plane x y)
      (ProductHullContact.plane x y) at h
    rw [pairing_plane] at h
    nlinarith
  have hproj (z : E) (hz : plane u v z = 0) : ⟪u,z⟫_ℝ = 0 ∧ ⟪v,z⟫_ℝ = 0 := by
    have h₁ := congrArg (fun w => ⟪u,w⟫_ℝ) hz
    have h₂ := congrArg (fun w => ⟪v,w⟫_ℝ) hz
    have hvu : ⟪v,u⟫_ℝ = 0 := (real_inner_comm _ _).trans huv₀
    exact ⟨by simpa [MaximizingHullContact.plane,inner_add_right,real_inner_smul_right,huu,huv₀] using h₁,
      by simpa [MaximizingHullContact.plane,inner_add_right,real_inner_smul_right,hvv,hvu] using h₂⟩
  have hν' : ν = F (N a b) := by
    have h₁ : Pair (F.symm ν) (p 1 0) = 0 := by
      exact (hF _ _).symm.trans (by simpa [u,real_inner_comm ν (F (p 1 0))] using (hproj ν hνN).1)
    have h₂ : Pair (F.symm ν) (p 0 1) = 0 := by
      exact (hF _ _).symm.trans (by simpa [v,real_inner_comm ν (F (p 0 1))] using (hproj ν hνN).2)
    have hd := mixed_decomposition (F.symm ν)
    change p (Pair (F.symm ν) (p 1 0)) (Pair (F.symm ν) (p 0 1)) + N a b = F.symm ν at hd
    rw [h₁,h₂,show p 0 0 = 0 from by norm_num [p,ProductHullContact.plane],zero_add] at hd
    rw [hd,F.apply_symm_apply]
  have hnonzero (s t : ℝ) (hst : (s,t) = (1,0) ∨ (s,t) = (0,1))
      (hcoef : ⟪ν,F (N s t)⟫_ℝ = if s = 1 then a else b) : (if s = 1 then a else b) ≠ 0 := by
    have hunit : ‖F (N s t)‖ = 1 := by
      have hh : ⟪F (N s t),F (N s t)⟫_ℝ = 1 := by
        rcases hst with h | h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> norm_num [N,hF,pairing_normal]
      rw [real_inner_self_eq_norm_sq] at hh
      nlinarith [norm_nonneg (F (N s t))]
    have hnc : ⟪n,F (N s t)⟫_ℝ = -c := by
      rcases hst with h | h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> norm_num [n,N,hF,pairing_normal]
    intro he
    have hh := abs_real_inner_le_norm (ν-n) (F (N s t))
    rw [hunit,mul_one,inner_sub_left,hcoef,he,hnc,zero_sub,neg_neg,abs_of_nonneg hc₀] at hh
    exact (not_lt_of_ge (hh.trans hcap)) hc
  have ha : a ≠ 0 := by
    have he : ⟪ν,F (N 1 0)⟫_ℝ = a := by simpa using hF (F.symm ν) (N 1 0)
    simpa using hnonzero 1 0 (Or.inl rfl) (by simpa using he)
  have hb : b ≠ 0 := by
    have he : ⟪ν,F (N 0 1)⟫_ℝ = b := by simpa using hF (F.symm ν) (N 0 1)
    simpa using hnonzero 0 1 (Or.inr rfl) (by simpa using he)
  change plane u v (curvatureOperator m.Γ 0 U ν) ≠ 0 ∨
    plane u v (curvatureOperator m.Γ 0 U (curvatureOperator m.Γ 0 U ν)) ≠ 0
  simp only [hU',hν',hJ]
  have hzero (w : ProductHullContact.V) (hw : plane u v (F w) = 0) : Pair w (p (-y) x) = 0 := by
    have hP := hproj _ hw
    have hu : ⟪F w,u⟫_ℝ = 0 := (real_inner_comm _ _).trans hP.1
    have hv : ⟪F w,v⟫_ℝ = 0 := (real_inner_comm _ _).trans hP.2
    rw [← show ⟪F w,F (p (-y) x)⟫_ℝ = Pair w (p (-y) x) from hF _ _,hlinear,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,hu,hv,mul_zero,mul_zero,add_zero]
  by_cases h₁ : plane u v (F (ProductHullContact.productJacobi κ (p x y) (N a b))) = 0
  · exact Or.inr fun h₂ => two_powers_exclude_mixed_normal hk hxy ha hb (hzero _ h₁) (hzero _ h₂)
  · exact Or.inl h₁

set_option maxHeartbeats 1600000 in
/-- In the normalized metric chart of Theorem 21, the two generator directions
give compact closed hulls with an extreme point missing from the ordinary hull.
The conformal Kähler structure is the input supplied by the classical theorem. -/
theorem repeated_weyl_local_hulls {m hat : MetricConnection E} (hdim : Module.finrank ℝ E = 4)
    {κ : ℝ} {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hAt : ∀ᶠ x in 𝓝 0, KahlerWeylAt m hat κ I f G simple repeated x)
    (hG : ContinuousAt G 0) (hG0 : G 0 ≠ 0)
    (hsgn : (∀ᶠ x in 𝓝 0, repeated x < simple x) ∨ (∀ᶠ x in 𝓝 0, simple x < repeated x)) :
    ∃ u v : E, OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (corner g r u v)
      IsCompact (closure H) ∧ ∃ q ∈ closure H, q ∉ H ∧
        ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
          ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q := by
  classical
  have hh := hAt.self_of_nhds
  obtain ⟨u,v,n,huv,hn,hnN,hcap⟩ := exists_generator_cap hdim (I 0)
    (fun v w => by simpa only [h0] using hh.complex_isometric v w) hh.complex_sq hG0
  let gen r := corner g r u v
  let Q r := closure (shortHull g (gen r))
  let NoChord r q := ∀ b ∈ Q r, ∀ d ∈ Q r, b ≠ d →
    ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q
  let Good r := ∃ q ∈ Q r, q ∉ gen r ∧ NoChord r q
  obtain ⟨M,hM,B,hB,D,hD,F,hF,K,hK,hcontact⟩ :=
    eventually_corner_maximizing_contacts g hΓ huv hn hnN (η := 1/4) (by norm_num)
  obtain ⟨K₀,hK₀,C₀,hC₀,hslab⟩ := eventually_corner_slab g hΓ huv
  obtain ⟨R,hR,htrap⟩ := exists_coordinateBalls_trapping (ContinuousLinearEquiv.refl ℝ E) g hΓ.continuousAt
  have hneigh : m.domain ∈ 𝓝 (0 : E) := hAt.mono fun _ h => mem_of_mem_nhds h.domain
  obtain ⟨ρ,hρ,hρdom⟩ := Metric.mem_nhds_iff.mp hneigh
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, K₀ * r < min ρ R := by
    have h : Tendsto (fun r : ℝ => K₀*r) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [id_eq,mul_zero] using
        (((continuous_const (y := K₀)).mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto
    exact (h.eventually (Iio_mem_nhds (lt_min hρ hR))).filter_mono nhdsWithin_le_nhds
  have hgood : ∀ᶠ r in 𝓝[>] 0, Good r := by
    apply Classical.byContradiction
    intro hf
    let Bad : Set ℝ := {r | 0 < r ∧ K₀ * r < min ρ R ∧
      (∀ t ∈ Q r, ‖t‖ ≤ K₀*r) ∧
      (∀ a ∈ Q r, ∀ b ∈ Q r, (a,b) ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment (a,b) t ∈ Q r) ∧
      ∃ y q ν : E, q ∈ Q r ∧ plane u v y = y ∧
        IsMaxOn (objective u v (-(M • n)) y r B) (Q r) q ∧
        ‖halfGradient u v (-(M • n)) y r B q‖ ≤ F*r^2 ∧
        ν ∈ outward (tangentCone (Q r) q) ∧ ‖ν‖ = 1 ∧ ‖ν-n‖ ≤ 1/4 ∧
        (∀ m ∈ outward (tangentCone (Q r) q), ‖plane u v m‖ ≤ D*r*‖m‖) ∧
        (∀ q₀ ∈ Q r, ‖m.Γ q₀‖ ≤ K) ∧
        ∃ b ∈ Q r, ∃ d ∈ Q r, b ≠ d ∧ ∃ a ∈ Ioo 0 (1 : ℝ), g.segment (b,d) a = q }
    have hf' : ∃ᶠ r in 𝓝[>] 0, ¬ Good r := not_eventually.mp hf
    have hb : ∃ᶠ r in 𝓝[>] 0, r ∈ Bad := by
      apply ((hf'.and_eventually hcontact).and_eventually
        (hslab.and (hsmall.and self_mem_nhdsWithin))).mono
      rintro r ⟨⟨hf, hc⟩, hs, hsmall, hr⟩
      obtain ⟨y,q,ν,hq,haway,hy,hmax,hgrad,hout,hnorm,hnear,hconf,hΓB⟩ := hc
      have hc : ¬ NoChord r q := fun H => hf ⟨q,hq,haway,H⟩
      change ¬ (∀ b ∈ Q r, ∀ d ∈ Q r, b ≠ d →
        ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (b,d) t ≠ q) at hc
      push_neg at hc
      exact ⟨hr,hsmall,fun t ht => (hs.2.2 t ht).1,fun a ha b hb => hs.2.1 (a,b) ha hb,
        y,q,ν,hq,hy,hmax,hgrad,hout,hnorm,hnear,hconf,hΓB,hc⟩
    let l := (𝓝[>] (0 : ℝ)) ⊓ 𝓟 Bad
    haveI : l.NeBot := frequently_mem_iff_neBot.mp hb
    obtain ⟨r₀,hr₀⟩ := exists_seq_tendsto l
    obtain ⟨hrNear,hrBad⟩ := tendsto_inf.mp hr₀
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_principal.mp hrBad)
    let r i := r₀ (i + N)
    have hr : Tendsto r atTop (𝓝 (0 : ℝ)) :=
      (hrNear.comp (tendsto_add_atTop_nat N)).mono_right nhdsWithin_le_nhds
    have hbad (i : ℕ) : r i ∈ Bad := hN (i + N) (by omega)
    have hsize (i : ℕ) (x : E) (hx : x ∈ Q (r i)) : ‖x‖ ≤ K₀ * r i := (hbad i).2.2.1 x hx
    have hdom (i : ℕ) (x : E) (hx : x ∈ Q (r i)) : x ∈ m.domain := by
      apply hρdom
      rw [mem_ball,dist_zero_right]
      exact (hsize i x hx).trans_lt ((hbad i).2.1.trans_le (min_le_left _ _))
    choose y q ν hq hy hmax hgrad hout hνnorm hνcap hνconf hΓbound hchord using
      fun i => (hbad i).2.2.2.2
    choose b hb d hd hne a ha hcontact using hchord
    have hseg (i : ℕ) : (b i,d i) ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment (b i,d i) t ∈ Q (r i) :=
      (hbad i).2.2.2.1 _ (hb i) _ (hd i)
    let z i := g.endpointChart.symm (b i,d i)
    have hzS (i : ℕ) : z i ∈ g.source := (hseg i).1.1.2
    have hz0 (i : ℕ) : (z i).2 ≠ 0 := neq_segment_seed g (hseg i).1 (hne i)
    have hpath (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) :
        (g.path (z i) t).1 ∈ Q (r i) := (hseg i).2 t ht
    let P (i : ℕ) := Classical.choice (short_geodesic_parallelFrame g (hzS i) hΓon
      (fun t ht => hdom i _ (hpath i t ht)))
    have hzero {x : ℕ → E} (hx : ∀ i, x i ∈ Q (r i)) : Tendsto x atTop (𝓝 (0 : E)) := by
      have hKr := (tendsto_const_nhds (x := K₀)).mul hr
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => hsize i _ (hx i))
        (by simpa only [mul_zero] using hKr)
    have hz := base_phase_tendsto g (hzero hb) (hzero hd)
    let V i := (g.path (z i) (a i)).2
    let U i := ‖V i‖⁻¹ • V i
    have hdP : plane u v (-(M • n)) = 0 := by rw [map_neg,map_smul,hnN,smul_zero,neg_zero]
    have hvel (i : ℕ) : V i ≠ 0 := by
      rw [show V i = (P i).P (a i) (z i).2 from
        short_chord_velocity_parallel g (hzS i) (P i) (Ioo_subset_Icc_self (ha i))]
      intro he
      have H := congrArg ((P i).Q (a i)) he
      rw [(P i).QP _ (Ioo_subset_Icc_self (ha i)),map_zero] at H
      exact hz0 i H
    have hbound (i : ℕ) : ‖U i‖ = 1 ∧ ‖ν i‖ = 1 ∧ ‖ν i-n‖ ≤ 1/4 ∧
        ‖plane u v (ν i)‖ ≤ D*r i ∧ ‖normal u v (U i)‖^2 ≤ (B+F*K)*(r i)^2 := by
      have ht : (g.path (z i) (a i)).1 = q i := hcontact i
      obtain ⟨h₁,h₂⟩ := normalized_chord_bound (hvel i)
        (short_chord_normal_velocity_bound g huv hdP (hy i) hB.le (hzS i) (ha i)
          (hpath i) (ht.symm ▸ hmax i) (ht.symm ▸ hgrad i) (hΓbound i _ (hpath i _ (Ioo_subset_Icc_self (ha i)))))
      exact ⟨h₁,hνnorm i,hνcap i,by simpa only [hνnorm i,mul_one] using hνconf i _ (hout i),h₂⟩
    obtain ⟨φ,U₀,ν₀,hφ,hUl,hνl,hU₀,hν₀,hcap₀,hνN,hUN⟩ :=
      subsequence_limiting_contact_directions hr hbound
    obtain ⟨hw,hmixed⟩ := hcap U₀ ν₀ (by rw [real_inner_self_eq_norm_sq,hU₀,one_pow])
      (sub_eq_zero.mp hUN).symm hνN hcap₀
    have hw₀ : plane u v (I 0 U₀) ≠ 0 := by
      intro h
      rw [h,norm_zero] at hw
      exact (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).ne' hw.symm
    have hballs (i : ℕ) : gen (r i) ⊆ coordinateBall (ContinuousLinearEquiv.refl ℝ E) 0 R := by
      intro x hx
      have h := hsize i x (subset_closure (subset_shortHull g (gen (r i)) hx))
      change dist x (0 : E) ≤ R
      rw [dist_zero_right]
      exact h.trans ((hbad i).2.1.le.trans (min_le_right _ _))
    exact no_repeated_hull_contact_family g hΓ hΓon h0 hAt hG hsgn (plane u v)
      (gen ∘ r ∘ φ) (fun _ => R) (z ∘ φ) (hz.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun i => ⟨hballs (φ i),htrap _ le_rfl⟩)
      (Eventually.of_forall fun i => hpath (φ i))
      (fun i => P (φ i)) (a ∘ φ) (Eventually.of_forall fun i => ha (φ i))
      (Eventually.of_forall fun i => hz0 (φ i)) (ν ∘ φ)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := D)).mul (hr.comp hφ.tendsto_atTop))
      hνl hU₀ hUl (Eventually.of_forall fun i => by
        have ht : (g.path (z (φ i)) (a (φ i))).1 = q (φ i) := hcontact (φ i)
        dsimp only [Function.comp_apply]
        rw [ht]
        exact ⟨hout (φ i),mul_nonneg hD (hbad (φ i)).1.le,hνconf (φ i)⟩) hw₀ hmixed
  refine ⟨u,v,huv,?_⟩
  filter_upwards [hgood,hslab] with r hg hs
  obtain ⟨q,hq,haway,hno⟩ := hg
  exact ⟨hs.1,q,hq,KKM.GibbonsHawkingFamily.outside_hull_of_no_chord g (gen r) q haway
    (fun b hb d hd => (hs.2.1 (b,d) hb hd).1) hno,hno⟩

end KKM.EinsteinRepeatedHull

#print axioms KKM.EinsteinRepeatedHull.no_repeated_hull_contact_family
#print axioms KKM.EinsteinRepeatedHull.polar_extreme_corner
#print axioms KKM.EinsteinRepeatedHull.equal_product_extreme_corner
#print axioms KKM.EinsteinRepeatedHull.repeated_weyl_local_hulls
