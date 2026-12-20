import ShortGeodesicChart
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Gauss's identity from a differentiable geodesic variation. The variation
derivatives and equality of mixed partials are stated as inputs.
-/

open Filter Set
open scoped Topology NNReal

namespace KKM.GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A metric and connection expressed in one coordinate chart. -/
structure MetricConnection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  Γ : E → E →L[ℝ] E →L[ℝ] E
  dg : E → E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)
  deriv : ∀ x ∈ domain, HasFDerivAt g (dg x) x
  symmetric : ∀ x ∈ domain, ∀ u v, g x u v = g x v u
  torsion_free : ∀ x ∈ domain, ∀ u v, Γ x u v = Γ x v u
  compatible : ∀ x ∈ domain, ∀ u v w,
    dg x u v w = g x (Γ x u v) w + g x v (Γ x u w)

variable (m : MetricConnection E)

/-- Differentiate a moving metric pairing along a chart curve. -/
theorem MetricConnection.pairing_deriv {q u v : ℝ → E} {q' u' v' : E} {t : ℝ} {S : Set ℝ}
    (hq : HasDerivWithinAt q q' S t) (hmem : q t ∈ m.domain)
    (hu : HasDerivWithinAt u u' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun s => m.g (q s) (u s) (v s))
      (m.g (q t) (u' + m.Γ (q t) q' (u t)) (v t) +
        m.g (q t) (u t) (v' + m.Γ (q t) q' (v t))) S t := by
  have hg := HasFDerivAt.comp_hasDerivWithinAt
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) t (m.deriv (q t) hmem) hq
  have h := (hg.clm_apply hu).clm_apply hv
  convert h using 1
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply, map_add, m.compatible (q t) hmem]
  ring

/-- Zero derivative on a closed interval gives equality with the value at
its left endpoint. This is used for speed and for the Gauss pairing. -/
private theorem eq_at_zero_of_deriv_zero {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt f 0 (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc 0 1) : f t = f 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ 0 by simp)) t ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- A geodesic with the specified chart velocity has constant squared speed. -/
theorem MetricConnection.geodesic_speed_sq {q u : ℝ → E}
    (hmem : ∀ t ∈ Icc 0 (1 : ℝ), q t ∈ m.domain)
    (hq : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt q (u t) (Icc 0 1) t)
    (hu : ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt u (-(m.Γ (q t) (u t) (u t))) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    m.g (q t) (u t) (u t) = m.g (q 0) (u 0) (u 0) := by
  apply eq_at_zero_of_deriv_zero _ ht
  intro s hs
  simpa only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, add_zero] using
    m.pairing_deriv (hq s hs) (hmem s hs) (hu s hs) (hu s hs)

variable {m}

/-- The scalar Gauss identity for a variation with fixed initial point and
initial velocities v + s w. The mixed derivative of the variation is the
common input to the time and variation derivatives below. -/
theorem gauss_pairing {q u : ℝ → ℝ → E} {Y W : ℝ → E} {p v w : E}
    (hpoint : ∀ᶠ s in 𝓝 (0 : ℝ), q s 0 = p)
    (hvelocity : ∀ᶠ s in 𝓝 (0 : ℝ), u s 0 = v + s • w)
    (hgeo : ∀ᶠ s in 𝓝 (0 : ℝ),
      (∀ t ∈ Icc 0 (1 : ℝ), q s t ∈ m.domain) ∧
      (∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt (q s) (u s t) (Icc 0 1) t) ∧
      ∀ t ∈ Icc 0 (1 : ℝ),
        HasDerivWithinAt (u s) (-(m.Γ (q s t) (u s t) (u s t))) (Icc 0 1) t)
    (hY : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivAt (fun s => q s t) (Y t) 0)
    (hW : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivAt (fun s => u s t) (W t) 0)
    (hYt : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y (W t) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    m.g (q 0 t) (u 0 t) (Y t) = t * m.g p v w := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hmem, hq, hu⟩ := hgeo.self_of_nhds
  have hp : p ∈ m.domain := hpoint.self_of_nhds ▸ hmem 0 h0
  have hs (s : ℝ) (hs' : s ∈ Icc 0 1) :
      m.g (q 0 s) (u 0 s) (W s + m.Γ (q 0 s) (u 0 s) (Y s)) = m.g p v w := by
    have heq : (fun a => m.g (q a s) (u a s) (u a s)) =ᶠ[𝓝 (0 : ℝ)]
        fun a => m.g p (v + a • w) (v + a • w) := by
      filter_upwards [hgeo, hpoint, hvelocity] with a ha hp' hv'
      rw [m.geodesic_speed_sq ha.1 ha.2.1 ha.2.2 hs', hp', hv']
    have hleft := m.pairing_deriv (S := univ)
      (hY s hs').hasDerivWithinAt (hmem s hs')
      (hW s hs').hasDerivWithinAt (hW s hs').hasDerivWithinAt
    have hleft' := hleft.hasDerivAt univ_mem
    have hv' : HasDerivAt (fun a : ℝ => v + a • w) w 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hright₁ : HasDerivAt (fun a : ℝ => m.g p (v + a • w)) (m.g p w) 0 :=
      (m.g p).hasFDerivAt.comp_hasDerivAt (x := 0) hv'
    have hright := hright₁.clm_apply hv'
    have hd := hleft'.unique (hright.congr_of_eventuallyEq heq)
    simp only [ContinuousLinearMap.flip_apply, zero_smul, add_zero] at hd
    rw [m.symmetric (q 0 s) (hmem s hs') (W s + m.Γ (q 0 s) (Y s) (u 0 s)) (u 0 s),
      m.torsion_free (q 0 s) (hmem s hs') (Y s) (u 0 s), m.symmetric p hp w v] at hd
    linarith
  have hconst (s : ℝ) (hs' : s ∈ Icc 0 1) :
      HasDerivWithinAt (fun a => m.g (q 0 a) (u 0 a) (Y a) - a * m.g p v w)
        0 (Icc 0 1) s := by
    have hpair := m.pairing_deriv (hq s hs') (hmem s hs') (hu s hs') (hYt s hs')
    simp only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, zero_add, hs s hs'] at hpair
    have hlin : HasDerivWithinAt (fun a : ℝ => a * m.g p v w) (m.g p v w) (Icc 0 1) s := by
      simpa using ((hasDerivAt_id s).mul_const (m.g p v w)).hasDerivWithinAt (s := Icc 0 1)
    simpa only [sub_self] using hpair.sub hlin
  have hY0 : Y 0 = 0 := (hY 0 h0).unique
    ((hasDerivAt_const (x := (0 : ℝ)) (c := p)).congr_of_eventuallyEq hpoint)
  have hh := eq_at_zero_of_deriv_zero hconst ht
  simp only [hY0, map_zero, zero_mul, sub_zero, sub_eq_zero] at hh
  exact hh

open KKM.ShortGeodesicChart

/-- All phase points of a sufficiently short trajectory stay near the
rest state, uniformly on the unit interval. -/
theorem shortExponential_phase_stays_near {A : E × E → E} {p : E}
    (g : ShortExponential A p) {S : Set (E × E)} (hS : S ∈ 𝓝 (p, (0 : E))) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ t ∈ Icc 0 (1 : ℝ), g.path z t ∈ S := by
  let T := Icc (0 : ℝ) 1
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : ContinuousOn (fun q : (E × E) × T => g.path q.1 q.2)
      (g.source ×ˢ (univ : Set T)) :=
    g.continuous_path.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, q.2.property⟩)
  have hsmall : ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ t ∈ (univ : Set T), g.path z t ∈ S := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hcont := (hc ((p, 0), t) ⟨g.rest_mem, mem_univ _⟩).continuousAt
      ((g.source_open.prod isOpen_univ).mem_nhds ⟨g.rest_mem, mem_univ _⟩)
    have hn := hcont.tendsto
    rw [show g.path (p, 0) t = (p, 0) from g.stationary p g.rest_mem t t.property] at hn
    exact hn.eventually hS
  filter_upwards [hsmall] with z hz t ht
  exact hz ⟨t, ht⟩ (mem_univ _)

/-- Constant speed for the constructed short geodesic inside the metric
chart. It uses only the time derivatives of the ODE path. -/
theorem shortExponential_speed_sq {p v : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hv : (p, v) ∈ g.source)
    (hstay : ∀ t ∈ Icc 0 (1 : ℝ), (g.path (p, v) t).1 ∈ m.domain)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    m.g (g.path (p, v) t).1 (g.path (p, v) t).2 (g.path (p, v) t).2 = m.g p v v := by
  calc
    _ = m.g (g.path (p, v) 0).1 (g.path (p, v) 0).2 (g.path (p, v) 0).2 := by
      apply m.geodesic_speed_sq hstay _ _ ht
      · intro t ht
        exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hv t ht)
      · intro t ht
        exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hv t ht)
    _ = _ := by rw [g.initial _ hv]

/-- ODE uniqueness identifies time rescaling with the corresponding
rescaling of the initial velocity. -/
theorem shortExponential_rescale {A : E × E → E} {p v : E}
    (g : ShortExponential A p)
    (hquadratic : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s ^ 2 • A (x, v))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hv : (p, v) ∈ g.source) (hav : (p, a • v) ∈ g.source)
    {S : Set (E × E)} {K : ℝ≥0} (hL : LipschitzOnWith K (spray A) S)
    (hmem : ∀ t ∈ Icc 0 (1 : ℝ), g.path (p, a • v) t ∈ S)
    (hscaled : ∀ t ∈ Icc 0 (1 : ℝ),
      ((g.path (p, v) (a * t)).1, a • (g.path (p, v) (a * t)).2) ∈ S) :
    ∀ t ∈ Icc 0 (1 : ℝ),
      g.path (p, a • v) t = ((g.path (p, v) (a * t)).1, a • (g.path (p, v) (a * t)).2) := by
  let scale : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (a • ContinuousLinearMap.snd ℝ E E)
  have hscale (z : E × E) : scale z = (z.1, a • z.2) := rfl
  let f (t : ℝ) := scale (g.path (p, v) (a * t))
  have hmaps : MapsTo (fun t : ℝ => a * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨mul_nonneg ha.1 ht.1, (mul_le_of_le_one_right ha.1 ht.2).trans ha.2⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt f (spray A (f t)) (Icc 0 1) t := by
    have hdt : HasDerivWithinAt (fun t : ℝ => a * t) a (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt
    have hd := (g.follows _ hv _ (hmaps ht)).scomp t hdt hmaps
    have hh := scale.hasFDerivAt.comp_hasDerivWithinAt t hd
    convert hh using 1
    rw [map_smul]
    change spray A (scale (g.path (p, v) (a * t))) =
      a • scale (spray A (g.path (p, v) (a * t)))
    rw [hscale, spray, hquadratic, hscale]
    simp only [hscale, Prod.smul_mk, pow_two, smul_smul, spray]
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => spray A) (s := fun _ => S)
    (fun _ _ => hL)
    (fun t ht => (g.follows _ hav t ht).continuousWithinAt)
    (fun t ht => (g.follows _ hav t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hmem t (Ico_subset_Icc_self ht))
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hscaled t (Ico_subset_Icc_self ht))
    (by simp only [f, mul_zero, g.initial _ hav, g.initial _ hv, hscale])
  exact heq

/-- A locally Lipschitz quadratic spray has the radial endpoint identity
for every sufficiently small initial velocity. -/
theorem shortExponential_eventual_radial {A : E × E → E} {p : E}
    (g : ShortExponential A p)
    (hquadratic : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s ^ 2 • A (x, v))
    (hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ t ∈ Icc 0 (1 : ℝ),
      g.endpoint (p, t • v) = (g.path (p, v) t).1 := by
  obtain ⟨K, S, hS, hL⟩ := hL
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hS
  have hnear := shortExponential_phase_stays_near g (Metric.ball_mem_nhds (p, (0 : E)) hR)
  have hcont : ContinuousAt (fun v : E => (p, v)) 0 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hs : ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source := g.source_open.mem_nhds g.rest_mem
  have hsmall := hcont.tendsto.eventually (hs.and hnear)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv t ht
  have hscaled_point {z : E × E} (hz : z ∈ Metric.ball (p, (0 : E)) R) :
      (z.1, t • z.2) ∈ Metric.ball (p, (0 : E)) R := by
    change dist (z.1, t • z.2) (p, (0 : E)) < R
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hz
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ⟨hz.1, (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz.2⟩
  have htv : t • v ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  have ha (s : ℝ) (hs : s ∈ Icc 0 1) : t * s ∈ Icc 0 1 :=
    ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩
  have heq := shortExponential_rescale g hquadratic ht (hball hv).1 (hball htv).1 hL
    (fun s hs => hsub ((hball htv).2 s hs))
    (fun s hs => hsub (hscaled_point ((hball hv).2 _ (ha s hs))))
    1 ⟨zero_le_one, le_rfl⟩
  simpa only [ShortExponential.endpoint, mul_one] using congrArg Prod.fst heq

/-- The terminal velocity is the radial differential of the endpoint. -/
theorem shortExponential_endpoint_radial {A : E × E → E} {center p v : E}
    (g : ShortExponential A center) (hv : (p, v) ∈ g.source) {D : E →L[ℝ] E}
    (hD : HasFDerivAt (fun z => g.endpoint (p, z)) D v)
    (hrescale : ∀ t ∈ Icc 0 (1 : ℝ), g.endpoint (p, t • v) = (g.path (p, v) t).1) :
    D v = (g.path (p, v) 1).2 := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have harg : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (1 : ℝ)).smul_const v)
  have hD' : HasFDerivAt (fun z => g.endpoint (p, z)) D ((1 : ℝ) • v) := by
    simpa only [one_smul] using hD
  have h₁ := (hD'.comp_hasDerivAt 1 harg).hasDerivWithinAt (s := Icc 0 1)
  have h₂ := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 1 (g.follows _ hv _ h1)
  have h₂' : HasDerivWithinAt (fun t => (g.path (p, v) t).1) (g.path (p, v) 1).2 (Icc 0 1) 1 := h₂
  have huniq := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 1 h1
  exact ((h₁.congr_of_mem (fun t ht => (hrescale t ht).symm) h1).derivWithin huniq).symm.trans
    (h₂'.derivWithin huniq)

/-- Gauss's identity for the actual ODE paths, given their derivatives
under changes of initial velocity. -/
theorem shortExponential_gauss {center p v w : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) center)
    {Y W : ℝ → E} {D : E →L[ℝ] E}
    (hsource : ∀ᶠ s in 𝓝 (0 : ℝ), (p, v + s • w) ∈ g.source)
    (hrescale : ∀ t ∈ Icc 0 (1 : ℝ), g.endpoint (p, t • v) = (g.path (p, v) t).1)
    (hstay : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (1 : ℝ),
      (g.path (p, v + s • w) t).1 ∈ m.domain)
    (hY : ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivAt (fun s : ℝ => (g.path (p, v + s • w) t).1) (Y t) 0)
    (hW : ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivAt (fun s : ℝ => (g.path (p, v + s • w) t).2) (W t) 0)
    (hYt : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y (W t) (Icc 0 1) t)
    (hD : HasFDerivAt (fun z => g.endpoint (p, z)) D v) :
    m.g (g.endpoint (p, v)) (D v) (D w) = m.g p v w := by
  have hv : (p, v) ∈ g.source := by
    simpa only [zero_smul, add_zero] using hsource.self_of_nhds
  rw [shortExponential_endpoint_radial g hv hD hrescale]
  have hd : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hDw : HasDerivAt (fun s : ℝ => (g.path (p, v + s • w) 1).1) (D w) 0 :=
    by
      have hD' : HasFDerivAt (fun z => g.endpoint (p, z)) D (v + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hD
      exact hD'.comp_hasDerivAt 0 hd
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hY1 := (hY 1 h1).unique hDw
  have hpoint : ∀ᶠ s in 𝓝 (0 : ℝ), (g.path (p, v + s • w) 0).1 = p :=
    hsource.mono fun s hs => congrArg Prod.fst (g.initial _ hs)
  have hvel : ∀ᶠ s in 𝓝 (0 : ℝ), (g.path (p, v + s • w) 0).2 = v + s • w :=
    hsource.mono fun s hs => congrArg Prod.snd (g.initial _ hs)
  have hg := gauss_pairing (m := m) hpoint hvel (by
    filter_upwards [hsource, hstay] with s hs hm
    refine ⟨hm, ?_, ?_⟩
    · intro t ht
      exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hs t ht)
    · intro t ht
      exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hs t ht))
    hY hW hYt h1
  simpa only [zero_smul, add_zero, hY1, one_mul, ShortExponential.endpoint] using hg

end KKM.GaussLemma

#print axioms KKM.GaussLemma.shortExponential_phase_stays_near
#print axioms KKM.GaussLemma.shortExponential_speed_sq
#print axioms KKM.GaussLemma.shortExponential_rescale
#print axioms KKM.GaussLemma.shortExponential_eventual_radial
#print axioms KKM.GaussLemma.shortExponential_endpoint_radial
#print axioms KKM.GaussLemma.gauss_pairing
#print axioms KKM.GaussLemma.shortExponential_gauss

