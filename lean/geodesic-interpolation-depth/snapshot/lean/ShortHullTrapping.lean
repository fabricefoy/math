import HullInterpolation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Compact trapping for the finite-stage hull of short Christoffel segments. -/

open Filter Metric Set
open scoped Topology InnerProductSpace unitInterval

namespace KKM.ShortHullTrapping

open ShortGeodesicChart HullInterpolation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A Euclidean closed ball expressed in the original coordinate realization. -/
def coordinateBall (e : E ≃L[ℝ] F) (p : E) (r : ℝ) : Set E :=
  e ⁻¹' closedBall (e p) r

omit [CompleteSpace E] in
theorem coordinateBall_closed (e : E ≃L[ℝ] F) (p : E) (r : ℝ) :
    IsClosed (coordinateBall e p r) :=
  isClosed_closedBall.preimage e.continuous

omit [CompleteSpace E] in
theorem coordinateBall_compact [ProperSpace F] (e : E ≃L[ℝ] F) (p : E) (r : ℝ) :
    IsCompact (coordinateBall e p r) := by
  have h := (isCompact_closedBall (e p) r).image e.symm.continuous
  convert h using 1
  ext x
  constructor
  · exact fun hx => ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ closedBall (e p) r
    rwa [e.apply_symm_apply]

private theorem convexOn_sq_norm_of_acceleration_le {x v a : ℝ → F}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (a t) (Icc 0 1) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ * ‖a t‖ ≤ ‖v t‖ ^ 2) :
    ConvexOn ℝ (Icc 0 1) (fun t => ‖x t‖ ^ 2) := by
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hx t ht).norm_sq
  let d (t : ℝ) := 2 * ⟪x t, v t⟫_ℝ
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt d (2 * (‖v t‖ ^ 2 + ⟪x t, a t⟫_ℝ)) (Icc 0 1) t := by
    simpa only [d, real_inner_self_eq_norm_sq, add_comm] using (((hx t ht).inner ℝ (hv t ht)).const_mul 2)
  have hinter (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      Icc (0 : ℝ) 1 ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have heq (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : deriv (fun s => ‖x s‖ ^ 2) t = d t :=
    ((hf t (interior_subset ht)).hasDerivAt (hinter t ht)).deriv
  have h₂ (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      HasDerivAt (deriv (fun s => ‖x s‖ ^ 2)) (2 * (‖v t‖ ^ 2 + ⟪x t, a t⟫_ℝ)) t :=
    ((hd t (interior_subset ht)).hasDerivAt (hinter t ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun s hs => heq s hs)
  refine convexOn_of_deriv2_nonneg (convex_Icc (𝕜 := ℝ) 0 1)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  change 0 ≤ deriv (deriv (fun s => ‖x s‖ ^ 2)) t
  rw [(h₂ t ht).deriv]
  have hinner := abs_real_inner_le_norm (x t) (a t)
  have hlow := (abs_le.mp hinner).1
  linarith only [hlow, ha t (interior_subset ht)]

set_option maxHeartbeats 700000 in
/-- All sufficiently small coordinate balls are closed under the short
geodesics, with a single endpoint chart for all radii. -/
theorem exists_coordinateBalls_trapping (e : E ≃L[ℝ] F)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (hΓ : ContinuousAt Γ p) :
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ ab : E × E,
      ab.1 ∈ coordinateBall e p r → ab.2 ∈ coordinateBall e p r →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ coordinateBall e p r := by
  let L (q : E) := ‖e (q - p)‖ *
    (‖(e : E →L[ℝ] F)‖ * (‖Γ q‖ * ‖(e.symm : F →L[ℝ] E)‖ ^ 2))
  have hL : ContinuousAt L p := by
    have hnorm : Continuous (fun B : E →L[ℝ] E →L[ℝ] E => ‖B‖)  := @continuous_norm (E →L[ℝ] E →L[ℝ] E) inferInstance
    have hg : ContinuousAt (fun q => ‖Γ q‖) p := hnorm.continuousAt.comp hΓ
    have he : ContinuousAt (fun q : E => ‖e (q - p)‖) p :=
      (e.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).norm
    exact he.mul (continuousAt_const.mul (hg.mul continuousAt_const))
  have hL0 : L p = 0 := by simp [L]
  have hN : {q | L q < 1} ∈ 𝓝 p := by
    have h := hL.tendsto.eventually (Iio_mem_nhds (a := L p) (by rw [hL0]; norm_num : L p < 1))
    exact h
  have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hi
  have hinv : Tendsto g.endpointChart.symm (𝓝 (p, p)) (𝓝 (p, (0 : E))) := by
    have h := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    exact hi ▸ h.tendsto
  have hdom : ∀ᶠ ab in 𝓝 (p, p), ab ∈ g.segmentDomain :=
    g.segmentDomain_open.mem_nhds g.segmentDomain_base
  have hnear := hdom.and
    (hinv.eventually (g.stays_near _ hN))
  let f (z : F × F) := (e.symm z.1, e.symm z.2)
  have hf : Continuous f := (e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd)
  have hflim : Tendsto f (𝓝 (e p, e p)) (𝓝 (p, p)) := by
    simpa only [f, e.symm_apply_apply] using (hf.continuousAt (x := (e p, e p))).tendsto
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hflim.eventually hnear)
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro r hr ab ha hb
  have hmem : (e ab.1, e ab.2) ∈ ball (e p, e p) ρ := by
    change max (dist (e ab.1) (e p)) (dist (e ab.2) (e p)) < ρ
    exact (max_le_iff.mpr ⟨ha, hb⟩).trans_lt (hr.trans_lt (half_lt_self hρ))
  have h := hρsub hmem
  have hab : ab ∈ g.segmentDomain := by simpa [f, Prod.eta] using h.1
  let z := g.endpointChart.symm ab
  let x (t : ℝ) := e ((g.path z t).1 - p)
  let v (t : ℝ) := e (g.path z t).2
  let a (t : ℝ) := e (christoffelAcceleration Γ (g.path z t))
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt x (v t) (Icc 0 1) t := by
    have hd : HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 (Icc 0 1) t :=
      (g.follows z hab.1.2 t ht).fst
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hd.sub_const p)
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt v (a t) (Icc 0 1) t := by
    have hd : HasDerivWithinAt (fun s => (g.path z s).2)
        (christoffelAcceleration Γ (g.path z t)) (Icc 0 1) t := (g.follows z hab.1.2 t ht).snd
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L (g.path z t).1 < 1 := by
    simpa [f, z, Prod.eta] using h.2 t ht
  have hacc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖x t‖ * ‖a t‖ ≤ ‖v t‖ ^ 2 := by
    let y := (g.path z t).1
    let w := (g.path z t).2
    have hw : ‖w‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e w‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
        (e.symm : F →L[ℝ] E).le_opNorm (e w)
    have hΓw : ‖Γ y w w‖ ≤ ‖Γ y‖ * ‖w‖ ^ 2 := by
      simpa only [pow_two, mul_assoc] using (Γ y).le_opNorm₂ w w
    have ha : ‖a t‖ ≤ ‖(e : E →L[ℝ] F)‖ * (‖Γ y‖ * ‖w‖ ^ 2) := by
      change ‖e (-(Γ y w w))‖ ≤ _
      rw [map_neg, norm_neg]
      exact ((e : E →L[ℝ] F).le_opNorm (Γ y w w)).trans
        (mul_le_mul_of_nonneg_left hΓw (norm_nonneg _))
    have hw₂ := pow_le_pow_left₀ (norm_nonneg w) hw 2
    calc
      ‖x t‖ * ‖a t‖ ≤ ‖x t‖ * (‖(e : E →L[ℝ] F)‖ * (‖Γ y‖ * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ ≤ L y * ‖v t‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hw₂ (norm_nonneg (Γ y))
        have hm' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (norm_nonneg (e : E →L[ℝ] F)))
          (norm_nonneg (x t))
        simpa only [L, x, v, y, w, mul_pow, mul_assoc] using hm'
      _ ≤ ‖v t‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (hstay t ht).le
  have hc := convexOn_sq_norm_of_acceleration_le hx hv hacc
  have h0 : ‖x 0‖ ≤ r := by
    change ‖e (g.segment ab 0 - p)‖ ≤ r
    rw [g.segment_zero hab, map_sub, ← dist_eq_norm]
    exact ha
  have h1 : ‖x 1‖ ≤ r := by
    change ‖e (g.segment ab 1 - p)‖ ≤ r
    rw [g.segment_one hab, map_sub, ← dist_eq_norm]
    exact hb
  refine ⟨hab, fun t ht => ?_⟩
  have hft := hc.2 (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hft
  have hle : ‖x t‖ ^ 2 ≤ r ^ 2 := by
    have ha' := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hb' := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      _ ≤ (1 - t) * ‖x 0‖ ^ 2 + t * ‖x 1‖ ^ 2 := hft
      _ ≤ (1 - t) * r ^ 2 + t * r ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb' ht.1)
      _ = _ := by ring
  have hxt : ‖x t‖ ≤ r := by nlinarith [norm_nonneg (x t), (norm_nonneg (x 0)).trans h0]
  change dist (e (g.segment ab t)) (e p) ≤ r
  change ‖e (g.segment ab t - p)‖ ≤ r at hxt
  rwa [map_sub, ← dist_eq_norm] at hxt

/-- A compact coordinate trap contains the closed finite-stage hull,
and continuity preserves segment closure there. -/
theorem compact_closed_shortHull [ProperSpace F]
    (e : E ≃L[ℝ] F) {A : E × E → E} {p : E} (g : ShortExponential A p)
    {r : ℝ} {G : Set E} (hG : G ⊆ coordinateBall e p r)
    (htrap : ∀ ab : E × E, ab.1 ∈ coordinateBall e p r → ab.2 ∈ coordinateBall e p r →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ coordinateBall e p r) :
    let Q := closure (shortHull g G)
    Q ⊆ coordinateBall e p r ∧ IsCompact Q ∧
    ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q := by
  classical
  let B := coordinateBall e p r
  let J := shortHull g G
  have hJ : J ⊆ B := by
    apply HullStageDescent.hull_minimal _ _ hG
    intro a ha b hb t
    obtain ⟨hd, ht⟩ := htrap (a, b) ha hb
    simpa only [hd, if_pos] using ht t t.property
  have hQ : closure J ⊆ B := closure_minimal hJ (coordinateBall_closed e p r)
  refine ⟨hQ, (coordinateBall_compact e p r).of_isClosed_subset isClosed_closure hQ, ?_⟩
  intro ab ha hb
  have hab := (htrap ab (hQ ha) (hQ hb)).1
  refine ⟨hab, fun t ht => ?_⟩
  have hd : ContinuousOn (fun w : E × E => g.segment w t) g.segmentDomain :=
    g.segment_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun w hw => ⟨hw, ht⟩)
  have hsub : J ×ˢ J ⊆ g.segmentDomain :=
    fun w hw => (htrap w (hJ hw.1) (hJ hw.2)).1
  have hm : MapsTo (fun w : E × E => g.segment w t) (J ×ˢ J) J :=
    fun w hw => shortHull_segmentClosed g G w (hsub hw) hw.1 hw.2 t ht
  have hcl : ab ∈ closure (J ×ˢ J) := by
    rw [closure_prod_eq]
    exact ⟨ha, hb⟩
  exact ((hd ab hab).mono hsub).mem_closure hcl hm

end KKM.ShortHullTrapping


#print axioms KKM.ShortHullTrapping.exists_coordinateBalls_trapping
#print axioms KKM.ShortHullTrapping.compact_closed_shortHull
