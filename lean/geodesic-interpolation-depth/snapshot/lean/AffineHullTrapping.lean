import ShortHullTrapping
import GaussLemma
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Compact affine traps and invariance of the local hull under shrinking. -/

open Set Filter Metric
open scoped Topology InnerProductSpace NNReal unitInterval

namespace KKM.AffineHullTrapping

open ShortGeodesicChart GaussLemma ShortHullTrapping HullInterpolation HullStageDescent

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [CompleteSpace E] in
theorem christoffel_locallyLipschitz {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (hΓ : ContDiffAt ℝ 1 Γ p) :
    ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray (christoffelAcceleration Γ)) S := by
  have h₁ := hΓ.comp (p, (0 : E))
    (contDiffAt_fst : ContDiffAt ℝ 1 (Prod.fst : E × E → E) (p, 0))
  have h₂ : ContDiffAt ℝ 1 (Prod.snd : E × E → E) (p, 0) := contDiffAt_snd
  exact (h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)).exists_lipschitzOnWith

theorem inverse_tendsto_rest {A : E × E → E} {p : E} (g : ShortExponential A p) :
    Tendsto g.endpointChart.symm (𝓝 (p, p)) (𝓝 (p, (0 : E))) := by
  have h := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at h
  simpa only [h] using (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto

/-- Independently constructed short endpoint charts for the same spray give
the same affinely parametrized segment on a neighborhood of the diagonal point. -/
theorem eventually_segment_agreement
    {A : E × E → E} {p : E} (g g' : ShortExponential A p)
    (hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ ab in 𝓝 (p, p), ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
      EqOn (g.segment ab) (g'.segment ab) (Icc 0 1) := by
  obtain ⟨K, S, hS, hL⟩ := hL
  have hphase : ∀ᶠ z in 𝓝 (p, (0 : E)),
      z ∈ g'.endpointChart.source ∧ EqOn (g.path z) (g'.path z) (Icc 0 1) := by
    filter_upwards [g.source_open.mem_nhds g.rest_mem,
      g'.source_open.mem_nhds g'.rest_mem,
      g'.endpointChart.open_source.mem_nhds g'.endpointChart_rest_mem,
      shortExponential_phase_stays_near g hS, shortExponential_phase_stays_near g' hS]
      with z hz hz' hzD hg hg'
    refine ⟨hzD, ?_⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => spray A) (s := fun _ => S)
      (fun _ _ => hL)
      (fun t ht => (g.follows z hz t ht).continuousWithinAt)
      (fun t ht => (g.follows z hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hg t (Ico_subset_Icc_self ht))
      (fun t ht => (g'.follows z hz' t ht).continuousWithinAt)
      (fun t ht => (g'.follows z hz' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hg' t (Ico_subset_Icc_self ht))
      ((g.initial z hz).trans (g'.initial z hz').symm)
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    g'.segmentDomain_open.mem_nhds g'.segmentDomain_base,
    (inverse_tendsto_rest g).eventually hphase] with ab hab hab' h
  let z := g.endpointChart.symm ab
  have hz : g'.endpointChart z = ab := by
    calc
      _ = g.endpointChart z := by
        rw [g'.endpointChart_apply, g.endpointChart_apply, ShortExponential.endpoint,
          ShortExponential.endpoint, h.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)]
      _ = _ := g.endpointChart.right_inv hab.1.1
  have hinv : g'.endpointChart.symm ab = z := by
    rw [← hz, g'.endpointChart.left_inv h.1]
  refine ⟨hab, hab', fun t ht => ?_⟩
  change (g.path z t).1 = (g'.path (g'.endpointChart.symm ab) t).1
  rw [hinv, h.2 ht]

/-- Both charts select the same segment for endpoints in the trap,
and the entire segment stays in the trap. -/
def CommonTrap {A : E × E → E} {p : E} (g g' : ShortExponential A p) (B : Set E) : Prop :=
  ∀ ab : E × E, ab.1 ∈ B → ab.2 ∈ B →
    ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ B ∧ g.segment ab t = g'.segment ab t

private noncomputable def radialCoefficient (e : E ≃L[ℝ] F)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p q : E) : ℝ :=
  ‖e (q - p)‖ * (‖e.toContinuousLinearMap‖ *
    (‖Γ q‖ * ‖e.symm.toContinuousLinearMap‖ ^ 2))

omit [CompleteSpace E] in
private theorem radialCoefficient_small (e : E ≃L[ℝ] F)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E} (hΓ : ContinuousAt Γ p) :
    ∀ᶠ q in 𝓝 p, radialCoefficient e Γ p q ≤ 1 / 2 := by
  have h₀ : radialCoefficient e Γ p p = 0 := by simp [radialCoefficient]
  have hnorm : Continuous (fun B : E →L[ℝ] E →L[ℝ] E => ‖B‖) :=
    @continuous_norm (E →L[ℝ] E →L[ℝ] E) inferInstance
  have hg : ContinuousAt (fun q => ‖Γ q‖) p := hnorm.continuousAt.comp hΓ
  have he : ContinuousAt (fun q => ‖e (q - p)‖) p :=
    (e.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).norm
  have h : ContinuousAt (radialCoefficient e Γ p) p :=
    he.mul (continuousAt_const.mul (hg.mul continuousAt_const))
  have hn := h.tendsto
  rw [h₀] at hn
  exact (hn.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono (fun _ hq => hq.le)

private theorem radial_coercive (e : E ≃L[ℝ] F)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    {ab : E × E} (hab : ab ∈ g.segmentDomain)
    (hsmall : ∀ t ∈ Icc 0 (1 : ℝ), radialCoefficient e Γ p (g.segment ab t) ≤ 1 / 2) :
    ∀ t ∈ Ioo 0 (1 : ℝ),
      ‖e (g.path (g.endpointChart.symm ab) t).2‖ ^ 2 ≤
        deriv (deriv (fun s => ‖e (g.segment ab s - p)‖ ^ 2)) t := by
  let γ := g.path (g.endpointChart.symm ab)
  let x (s : ℝ) := e ((γ s).1 - p)
  let v (s : ℝ) := e (γ s).2
  let a (s : ℝ) := e (christoffelAcceleration Γ (γ s))
  have hx (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt x (v s) s := by
    have hd : HasDerivWithinAt (fun u => (γ u).1) (γ s).2 (Icc 0 1) s :=
      (g.follows _ hab.1.2 s (Ioo_subset_Icc_self hs)).fst
    have ht := hd.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (ht.sub_const p)
  have hv (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt v (a s) s := by
    have hd : HasDerivWithinAt (fun u => (γ u).2)
        (christoffelAcceleration Γ (γ s)) (Icc 0 1) s :=
      (g.follows _ hab.1.2 s (Ioo_subset_Icc_self hs)).snd
    have ht := hd.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s ht
  intro t ht
  let d (s : ℝ) := 2 * ⟪x s, v s⟫_ℝ
  have heq : d =ᶠ[𝓝 t] deriv (fun s => ‖x s‖ ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((hx s hs).norm_sq).deriv.symm
  have hd : HasDerivAt d (2 * (‖v t‖ ^ 2 + ⟪x t, a t⟫_ℝ)) t := by
    simpa only [d, real_inner_self_eq_norm_sq, add_comm] using (((hx t ht).inner ℝ (hv t ht)).const_mul 2)
  change ‖v t‖ ^ 2 ≤ deriv (deriv (fun s => ‖x s‖ ^ 2)) t
  rw [(hd.congr_of_eventuallyEq heq.symm).deriv]
  have hw : ‖(γ t).2‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖v t‖ := by
    simpa only [v, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      e.symm.toContinuousLinearMap.le_opNorm (v t)
  have ha : ‖a t‖ ≤ ‖e.toContinuousLinearMap‖ * (‖Γ (γ t).1‖ * ‖(γ t).2‖ ^ 2) := by
    change ‖e (-(Γ (γ t).1 (γ t).2 (γ t).2))‖ ≤ _
    rw [map_neg, norm_neg]
    refine (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa only [pow_two, mul_assoc] using (Γ (γ t).1).le_opNorm₂ (γ t).2 (γ t).2
  have hbound : ‖x t‖ * ‖a t‖ ≤ (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by
    calc
      _ ≤ ‖x t‖ * (‖e.toContinuousLinearMap‖ *
          (‖Γ (γ t).1‖ * (‖e.symm.toContinuousLinearMap‖ * ‖v t‖) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (ha.trans ?_) (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (norm_nonneg (Γ (γ t).1))
      _ = radialCoefficient e Γ p (γ t).1 * ‖v t‖ ^ 2 := by
        simp only [radialCoefficient, x, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall t (Ioo_subset_Icc_self ht)) (sq_nonneg _)
  linarith only [hbound, (abs_le.mp (abs_real_inner_le_norm (x t) (a t))).1]

/-- All sufficiently small closed auxiliary Euclidean balls are compact
common traps for two choices of the local endpoint chart. Their radii can
be chosen inside any given neighborhood of the chart center. -/
theorem exists_common_trapping_balls [ProperSpace F] (e : E ≃L[ℝ] F)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (g g' : ShortExponential (christoffelAcceleration Γ) p) (hΓ : ContDiffAt ℝ 1 Γ p)
    {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      let B := coordinateBall e p r
      B ∈ 𝓝 p ∧ B ⊆ U ∧ IsCompact B ∧ CommonTrap g g' B ∧
        ∀ ab : E × E, ab.1 ∈ B → ab.2 ∈ B → ∀ t ∈ Ioo 0 (1 : ℝ),
          ‖e (g.path (g.endpointChart.symm ab) t).2‖ ^ 2 ≤
            deriv (deriv (fun s => ‖e (g.segment ab s - p)‖ ^ 2)) t := by
  obtain ⟨R₀, hR₀, htrap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  have hagree := eventually_segment_agreement g g' (christoffel_locallyLipschitz hΓ)
  have hL := radialCoefficient_small e hΓ.continuousAt
  have hlocal : ∀ᶠ ab : E × E in 𝓝 (p, p),
      ab.1 ∈ U ∧ radialCoefficient e Γ p ab.1 ≤ 1 / 2 ∧
      ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
        EqOn (g.segment ab) (g'.segment ab) (Icc 0 1) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hU,
      continuous_fst.continuousAt.tendsto.eventually hL, hagree] with ab hU' hL' heq
    exact ⟨hU', hL', heq⟩
  let f (z : F × F) := (e.symm z.1, e.symm z.2)
  have hf : Continuous f := (e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd)
  have hflim : Tendsto f (𝓝 (e p, e p)) (𝓝 (p, p)) := by
    simpa only [f, e.symm_apply_apply] using (hf.continuousAt (x := (e p, e p))).tendsto
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hflim.eventually hlocal)
  refine ⟨min R₀ (ρ / 2), lt_min hR₀ (half_pos hρ), ?_⟩
  intro r hr hrR
  let B := coordinateBall e p r
  have hpB : B ∈ 𝓝 p := mem_of_superset
    ((e.continuous.continuousAt (x := p)).tendsto.eventually (ball_mem_nhds (e p) hr))
    (fun _ hy => ball_subset_closedBall hy)
  have hpair (ab : E × E) (ha : ab.1 ∈ B) (hb : ab.2 ∈ B) :
      ab.1 ∈ U ∧ radialCoefficient e Γ p ab.1 ≤ 1 / 2 ∧
      ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
        EqOn (g.segment ab) (g'.segment ab) (Icc 0 1) := by
    have hmem : (e ab.1, e ab.2) ∈ ball (e p, e p) ρ := by
      change max (dist (e ab.1) (e p)) (dist (e ab.2) (e p)) < ρ
      exact (max_le_iff.mpr ⟨ha, hb⟩).trans_lt
        ((hrR.trans (min_le_right _ _)).trans_lt (half_lt_self hρ))
    simpa only [mem_setOf_eq, f, e.symm_apply_apply, Prod.eta] using hρsub hmem
  have hB : CommonTrap g g' B := by
    intro ab ha hb
    obtain ⟨_, _, hd, hd', heq⟩ := hpair ab ha hb
    exact ⟨hd, hd', fun t ht => ⟨(htrap r (hrR.trans (min_le_left _ _)) ab ha hb).2 t ht, heq ht⟩⟩
  refine ⟨hpB, fun x hx => (hpair (x, x) hx hx).1, coordinateBall_compact e p r, hB, ?_⟩
  intro ab ha hb
  obtain ⟨hd, _, hstay⟩ := hB ab ha hb
  apply radial_coercive e g hd
  intro t ht
  exact (hpair (g.segment ab t, g.segment ab t) (hstay t ht).1 (hstay t ht).1).2.1

/-- Select a short segment only if its entire trace is in the chosen
neighborhood. An unavailable segment leaves the first endpoint in place. -/
noncomputable def neighborhoodInterp {A : E × E → E} {p : E}
    (g : ShortExponential A p) (U : Set E) (x y : E) (t : I) : E := by
  classical
  exact if (x, y) ∈ g.segmentDomain ∧ MapsTo (g.segment (x, y)) (Icc 0 1) U then
    g.segment (x, y) t else x

private theorem neighborhoodInterp_eq {A : E × E → E} {p x y : E}
    {g : ShortExponential A p} {U : Set E} {t : I}
    (hd : (x, y) ∈ g.segmentDomain) (hU : MapsTo (g.segment (x, y)) (Icc 0 1) U) :
    neighborhoodInterp g U x y t = g.segment (x, y) t := by
  classical
  have h : (x, y) ∈ g.segmentDomain ∧ MapsTo (g.segment (x, y)) (Icc 0 1) U := ⟨hd, hU⟩
  simp only [neighborhoodInterp, if_pos h]

/-- Any two neighborhoods containing the common trap induce the same
stage of every finite depth, for generators in the trap. -/
theorem stages_agree_under_shrinking {A : E × E → E} {p : E}
    {g g' : ShortExponential A p} {B U V G : Set E}
    (hB : CommonTrap g g' B) (hU : B ⊆ U) (hV : B ⊆ V) (hG : G ⊆ B) (n : ℕ) :
    stage (neighborhoodInterp g U) G n = stage (neighborhoodInterp g' V) G n ∧
      stage (neighborhoodInterp g U) G n ⊆ B := by
  let S : Set B := Subtype.val ⁻¹' G
  let seg (x y : B) (t : I) : B :=
    ⟨g.segment (x.1, y.1) t, ((hB (x.1, y.1) x.2 y.2).2.2 t t.2).1⟩
  have hS : Subtype.val '' S = G := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      exact ⟨⟨x, hG hx⟩, hx, rfl⟩
  have h₁ (x y : B) (t : I) :
      (seg x y t).1 = neighborhoodInterp g U x.1 y.1 t := by
    obtain ⟨hd, _, hstay⟩ := hB (x.1, y.1) x.2 y.2
    exact (neighborhoodInterp_eq hd (fun u hu => hU (hstay u hu).1)).symm
  have h₂ (x y : B) (t : I) :
      (seg x y t).1 = neighborhoodInterp g' V x.1 y.1 t := by
    obtain ⟨_, hd, hstay⟩ := hB (x.1, y.1) x.2 y.2
    rw [neighborhoodInterp_eq hd (fun u hu => hV ((hstay u hu).2 ▸ (hstay u hu).1))]
    exact (hstay t t.2).2
  have he₁ := image_stage_of_interpolation seg S Subtype.val
    (neighborhoodInterp g U) h₁ n
  have he₂ := image_stage_of_interpolation seg S Subtype.val
    (neighborhoodInterp g' V) h₂ n
  rw [hS] at he₁ he₂
  refine ⟨he₁.symm.trans he₂, ?_⟩
  rw [← he₁]
  rintro _ ⟨x, _, rfl⟩
  exact x.2

private theorem hull_unrestricted {A : E × E → E} {p : E}
    (g : ShortExponential A p) (G : Set E) :
    hull (neighborhoodInterp g univ) G = shortHull g G := by
  classical
  unfold shortHull
  apply congrArg (fun interp : E → E → I → E => hull interp G)
  funext x y t
  simp [neighborhoodInterp, mapsTo_univ]

/-- The agreed finite stages have the same ordinary hull and the same
compact, segment-closed hull closure inside the common trap. -/
theorem compact_hulls_under_shrinking [ProperSpace F] (e : E ≃L[ℝ] F)
    {A : E × E → E} {p : E} {g g' : ShortExponential A p}
    {r : ℝ} {U V G : Set E}
    (hB : CommonTrap g g' (coordinateBall e p r))
    (hU : coordinateBall e p r ⊆ U) (hV : coordinateBall e p r ⊆ V)
    (hG : G ⊆ coordinateBall e p r) :
    let H := hull (neighborhoodInterp g U) G
    let H' := hull (neighborhoodInterp g' V) G
    H = H' ∧ closure H ⊆ coordinateBall e p r ∧ IsCompact (closure H) ∧
      ∀ ab : E × E, ab.1 ∈ closure H → ab.2 ∈ closure H →
        ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ closure H ∧
            g.segment ab t = g'.segment ab t := by
  let H := hull (neighborhoodInterp g U) G
  have hH : H = hull (neighborhoodInterp g' V) G :=
    iUnion_congr fun n => (stages_agree_under_shrinking hB hU hV hG n).1
  have hself : CommonTrap g g (coordinateBall e p r) := by
    intro ab ha hb
    obtain ⟨hd, _, hstay⟩ := hB ab ha hb
    exact ⟨hd, hd, fun t ht => ⟨(hstay t ht).1, rfl⟩⟩
  have he : H = shortHull g G := by
    rw [← hull_unrestricted g G]
    exact iUnion_congr fun n => (stages_agree_under_shrinking hself hU (subset_univ _) hG n).1
  have ht := compact_closed_shortHull e g hG (fun ab ha hb =>
    ⟨(hB ab ha hb).1, fun t ht => ((hB ab ha hb).2.2 t ht).1⟩)
  change closure (shortHull g G) ⊆ coordinateBall e p r ∧ _ at ht
  rw [← he] at ht
  refine ⟨hH, ht.1, ht.2.1, fun ab ha hb => ?_⟩
  obtain ⟨hd, hd', heq⟩ := hB ab (ht.1 ha) (ht.1 hb)
  exact ⟨hd, hd', fun t ht' => ⟨(ht.2.2 ab ha hb).2 t ht', (heq t ht').2⟩⟩

/-- A finite-dimensional affine chart admits a compact trapping
neighborhood inside any prescribed neighborhood of its center. -/
theorem exists_compact_affine_trap [FiniteDimensional ℝ E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E} (hΓ : ContDiffAt ℝ 1 Γ p)
    {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ (g : ShortExponential (christoffelAcceleration Γ) p) (B : Set E),
      B ∈ 𝓝 p ∧ B ⊆ U ∧ IsCompact B ∧ CommonTrap g g B := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential hΓ
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  obtain ⟨R, hR, h⟩ := exists_common_trapping_balls e g g hΓ hU
  obtain ⟨hn, hsub, hc, ht, _⟩ := h R hR le_rfl
  exact ⟨g, coordinateBall e p R, hn, hsub, hc, ht⟩

end KKM.AffineHullTrapping

#print axioms KKM.AffineHullTrapping.eventually_segment_agreement
#print axioms KKM.AffineHullTrapping.exists_common_trapping_balls
#print axioms KKM.AffineHullTrapping.stages_agree_under_shrinking
#print axioms KKM.AffineHullTrapping.compact_hulls_under_shrinking
#print axioms KKM.AffineHullTrapping.exists_compact_affine_trap
