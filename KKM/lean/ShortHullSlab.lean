import ShortHullTrapping
import ShortSegmentMinimization

/-! Quadratic position bounds and convex barriers for short Christoffel segments. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.ShortHullSlab

open ShortGeodesicChart HullInterpolation ShortHullTrapping ShortSegmentMinimization GaussLemma VariationalFlow
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Γ : E → E →L[ℝ] E →L[ℝ] E}

omit [CompleteSpace E] in
private theorem acc_bound (z : E × E) :
    ‖christoffelAcceleration Γ z‖ ≤ ‖Γ z.1‖ * ‖z.2‖ ^ 2 := by
  simpa only [christoffelAcceleration, norm_neg, pow_two, mul_assoc] using
    (Γ z.1).le_opNorm₂ z.2 z.2

omit [CompleteSpace E] in
set_option maxHeartbeats 600000 in
private theorem eventual_endpoint_error
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ z : E × E in 𝓝 0,
      ‖g.endpoint z - (z.1 + z.2)‖ ≤ C * ‖z‖ ^ 2 := by
  have hV : ContDiffAt ℝ 1 (spray (christoffelAcceleration Γ)) ((0 : E), (0 : E)) :=
    (christoffel_spray_contDiffAt hΓ).of_le (by norm_num)
  obtain ⟨K, S, hS, hK⟩ := hV.exists_lipschitzOnWith
  let M := ‖Γ 0‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnb : ∀ᶠ z : E × E in 𝓝 (0 : E × E),
      g.path z '' Icc (0 : ℝ) 1 ⊆ S ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ (g.path z t).1‖ < M := by
    have hh := shortExponential_phase_stays_near g hS
    have hΓ' : {x : E | ‖Γ x‖ < M} ∈ 𝓝 (0 : E) := by
      have h : ‖Γ (0 : E)‖ < M := by dsimp [M]; linarith
      have hn : ContinuousAt (fun x : E => ‖Γ x‖) 0 :=
        (@continuous_norm (E →L[ℝ] E →L[ℝ] E) inferInstance).continuousAt.comp hΓ.continuousAt
      exact hn.tendsto (Iio_mem_nhds (a := ‖Γ (0 : E)‖) h)
    filter_upwards [hh, g.stays_near _ hΓ'] with z hz hz'
    exact ⟨by rintro _ ⟨t, ht, rfl⟩; exact hz t ht, hz'⟩
  refine ⟨M * Real.exp K ^ 2, by positivity, ?_⟩
  filter_upwards [g.source_open.mem_nhds g.rest_mem, hnb] with z hz hsmall
  have hS0 : ((0 : E), (0 : E)) ∈ S := mem_of_mem_nhds hS
  have hrest (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := g.stationary 0 g.rest_mem t ht
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hd := g.follows z hz
  have hd0 := g.follows (0, 0) g.rest_mem
  have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(g.path z t).2‖ ≤ Real.exp K * ‖z‖ := by
    have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => spray (christoffelAcceleration Γ)) (s := fun _ => S) (K := K)
      (fun _ _ => hK)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hsmall.1 ⟨t, Ico_subset_Icc_self ht, rfl⟩)
      (fun t ht => (hd0 t ht).continuousWithinAt)
      (fun t ht => (hd0 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => by rw [hrest t (Ico_subset_Icc_self ht)]; exact hS0)
      (show dist (g.path z 0) (g.path (0, 0) 0) ≤ dist z 0 by
        rw [g.initial z hz, g.initial _ g.rest_mem]; rfl) t ht
    rw [hrest t ht, show ((0 : E), (0 : E)) = 0 by rfl, dist_zero_right, dist_zero_right] at h
    calc
      _ ≤ ‖g.path z t‖ := norm_snd_le _
      _ ≤ _ := h.trans (by
        rw [mul_comm (Real.exp K)]
        gcongr
        simpa using mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖christoffelAcceleration Γ (g.path z t)‖ ≤ (M * Real.exp K ^ 2) * ‖z‖ ^ 2 := by
    refine (acc_bound _).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (hsmall.2 t ht).le
      (pow_le_pow_left₀ (norm_nonneg _) (hvel t ht) 2) (sq_nonneg _) hM
  have hvel' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(g.path z t).2 - z.2‖ ≤ (M * Real.exp K ^ 2) * ‖z‖ ^ 2 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hd s hs).snd) (fun s hs => ha s (Ico_subset_Icc_self hs)) t ht
    rw [g.initial z hz, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)
  let f (t : ℝ) := (g.path z t).1 - t • z.2
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f ((g.path z t).2 - z.2) (Icc 0 1) t := by
    have hp : HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 (Icc 0 1) t :=
      (hd t ht).fst
    simpa only [f, id_eq, one_smul] using hp.sub
      (((hasDerivAt_id t).smul_const z.2).hasDerivWithinAt (s := Icc 0 1))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hf
    (fun s hs => hvel' s (Ico_subset_Icc_self hs))
  have heq : f 1 - f 0 = g.endpoint z - (z.1 + z.2) := by
    simp only [f, one_smul, zero_smul, sub_zero, g.initial z hz, ShortExponential.endpoint]
    abel
  rwa [heq] at h

/-- Uniform quadratic straight-displacement errors for the exponential and the moving logarithm. -/
theorem exists_quadratic_errors
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ v : E, ‖v‖ < δ → ‖g.endpoint (0, v) - v‖ ≤ C * ‖v‖ ^ 2) ∧
      ∀ x y : E, max ‖x‖ ‖y‖ < δ →
        ‖pairLog g x y - (y - x)‖ ≤ C * (max ‖x‖ ‖y‖) ^ 2 := by
  obtain ⟨B, hB, herror⟩ := eventual_endpoint_error g hΓ
  have hinv := endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)
  obtain ⟨K, U, hU, hK⟩ := hinv.exists_lipschitzOnWith
  have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hi
  change g.endpointChart.symm (0, 0) = (0, 0) at hi
  have hlim : Tendsto g.endpointChart.symm (𝓝 ((0 : E), (0 : E))) (𝓝 (0 : E × E)) :=
    by simpa only [hi] using hinv.continuousAt.tendsto
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (inter_mem (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
      (inter_mem herror (hlim.eventually herror))))
  let C := B * (1 + (K : ℝ) ^ 2)
  refine ⟨C, by dsimp [C]; positivity, d, hd, ?_, ?_⟩
  · intro v hv
    have hz : ((0 : E), v) ∈ ball (0 : E × E) d := by
      simpa [mem_ball, Prod.norm_def, max_eq_right (norm_nonneg v)] using hv
    have hh := (hsub hz).2.2.1
    change ‖g.endpoint (0, v) - ((0 : E) + v)‖ ≤ B * ‖((0 : E), v)‖ ^ 2 at hh
    simp only [zero_add, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)] at hh
    apply hh.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    dsimp [C]
    have hn := mul_nonneg hB (sq_nonneg (K : ℝ))
    linarith
  · intro x y hxy
    have hz : (x,y) ∈ ball (0 : E × E) d := by simpa [mem_ball, Prod.norm_def] using hxy
    have hh := hsub hz
    let z := g.endpointChart.symm (x, y)
    have hnorm := hK.dist_le_mul (x,y) hh.1 (0,0) (mem_of_mem_nhds hU)
    rw [hi, show ((0 : E), (0 : E)) = 0 by rfl, dist_zero_right, dist_zero_right] at hnorm
    have hright := g.endpointChart.right_inv hh.2.1
    rw [g.endpointChart_apply] at hright
    have hx : z.1 = x := congrArg Prod.fst hright
    have hy : g.endpoint z = y := congrArg Prod.snd hright
    have he : z.2 - (y - x) = -(g.endpoint z - (z.1 + z.2)) := by rw [hx, hy]; abel
    change ‖z.2 - (y - x)‖ ≤ _
    rw [he, norm_neg]
    calc
      _ ≤ B * ‖z‖ ^ 2 := hh.2.2.2
      _ ≤ B * ((K : ℝ) * ‖(x,y)‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hB
      _ ≤ _ := by
        rw [Prod.norm_def, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)

set_option maxHeartbeats 800000 in
/-- A small coordinate ball admits both signs of a quadratic convex barrier
for any fixed transverse covector. The coefficient is independent of the radius. -/
theorem exists_convex_barriers (e : E ≃L[ℝ] F) (l : E →L[ℝ] ℝ)
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContinuousAt Γ 0) :
    ∃ C ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ ab : E × E,
      ab.1 ∈ coordinateBall e 0 r → ab.2 ∈ coordinateBall e 0 r →
        ab ∈ g.segmentDomain ∧
        (∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ coordinateBall e 0 r) ∧
        ∀ s : ℝ, |s| ≤ 1 → ConvexOn ℝ (Icc 0 1)
          (fun t => s * l (g.segment ab t) + C * ‖e (g.segment ab t)‖ ^ 2) := by
  let M := ‖Γ 0‖ + 1
  let D := M * ‖(e.symm : F →L[ℝ] E)‖ ^ 2
  let A := ‖(e : E →L[ℝ] F)‖ * D
  let C := ‖l‖ * D
  have hD : 0 ≤ D := by dsimp [D, M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hD
  have hΓ' : {x : E | ‖Γ x‖ < M} ∈ 𝓝 (0 : E) := by
    have h : ‖Γ (0 : E)‖ < M := by dsimp [M]; linarith
    have hn : ContinuousAt (fun x : E => ‖Γ x‖) 0 :=
      (@continuous_norm (E →L[ℝ] E →L[ℝ] E) inferInstance).continuousAt.comp hΓ
    exact hn.tendsto (Iio_mem_nhds (a := ‖Γ (0 : E)‖) h)
  have hU : e.symm ⁻¹' {x : E | ‖Γ x‖ < M} ∈ 𝓝 (0 : F) := by
    have h := e.symm.continuous.continuousAt (x := (0 : F)).tendsto
    rw [e.symm.map_zero] at h
    exact h.eventually hΓ'
  obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R, hR, htrap⟩ := exists_coordinateBalls_trapping e g hΓ
  refine ⟨C, hC, min (min R (d / 2)) (1 / (2 * (A + 1))),
    lt_min (lt_min hR (half_pos hd)) (by positivity), ?_⟩
  intro r hr ab ha hb
  obtain ⟨hab, hstay⟩ := htrap r (hr.trans ((min_le_left _ _).trans (min_le_left _ _))) ab ha hb
  refine ⟨hab, hstay, ?_⟩
  intro s hs
  let z := g.endpointChart.symm ab
  let x (t : ℝ) := (g.path z t).1
  let v (t : ℝ) := (g.path z t).2
  let a (t : ℝ) := christoffelAcceleration Γ (g.path z t)
  let f (t : ℝ) := s * l (x t) + C * ‖e (x t)‖ ^ 2
  let f' (t : ℝ) := s * l (v t) + C * (2 * ⟪e (x t), e (v t)⟫_ℝ)
  let f'' (t : ℝ) := s * l (a t) + C * (2 * (‖e (v t)‖ ^ 2 + ⟪e (x t), e (a t)⟫_ℝ))
  have hx t ht : HasDerivWithinAt x (v t) (Icc 0 1) t := (g.follows z hab.1.2 t ht).fst
  have hv t ht : HasDerivWithinAt v (a t) (Icc 0 1) t := (g.follows z hab.1.2 t ht).snd
  have he (t : ℝ) (ht : t ∈ Icc 0 1) :=
    (e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have he' (t : ℝ) (ht : t ∈ Icc 0 1) :=
    (e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
  have hf t ht : HasDerivWithinAt f (f' t) (Icc 0 1) t :=
    ((l.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).const_mul s).add
      ((he t ht).norm_sq.const_mul C)
  have hf' (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt f' (f'' t) (Icc 0 1) t := by
    apply ((l.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)).const_mul s).add
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq, add_comm] using
      ((((he t ht).inner ℝ (he' t ht)).const_mul 2).const_mul C)
  have hpos t (ht : t ∈ Icc 0 1) : 0 ≤ f'' t := by
    have hball : ‖e (x t)‖ ≤ r := by
      simpa only [coordinateBall, mem_preimage, e.map_zero, mem_closedBall, dist_zero_right]
        using hstay t ht
    have hrA : r * A ≤ 1 / 2 := by
      have hh := hr.trans (min_le_right _ _)
      have hh' := (le_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).mp hh
      nlinarith only [hh', (norm_nonneg (e (x t))).trans hball]
    have hΓb : ‖Γ (x t)‖ ≤ M := by
      have h := hdb (show e (x t) ∈ ball (0 : F) d by
        rw [mem_ball, dist_zero_right]
        exact (hball.trans (hr.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans_lt
          (half_lt_self hd))
      change ‖Γ (e.symm (e (x t)))‖ < M at h
      rw [e.symm_apply_apply] at h
      exact h.le
    have heV : ‖v t‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e (v t)‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
        (e.symm : F →L[ℝ] E).le_opNorm (e (v t))
    have haV : ‖a t‖ ≤ D * ‖e (v t)‖ ^ 2 := calc
      _ ≤ ‖Γ (x t)‖ * ‖v t‖ ^ 2 := acc_bound (g.path z t)
      _ ≤ M * (‖(e.symm : F →L[ℝ] E)‖ * ‖e (v t)‖) ^ 2 :=
        mul_le_mul hΓb (pow_le_pow_left₀ (norm_nonneg _) heV 2) (sq_nonneg _) (by dsimp [M]; positivity)
      _ = _ := by rw [mul_pow]; ring
    have haE : ‖e (a t)‖ ≤ A * ‖e (v t)‖ ^ 2 := by
      simpa only [A, mul_assoc] using ((e : E →L[ℝ] F).le_opNorm (a t)).trans
        (mul_le_mul_of_nonneg_left haV (norm_nonneg _))
    have hprod : ‖e (x t)‖ * ‖e (a t)‖ ≤ (1 / 2 : ℝ) * ‖e (v t)‖ ^ 2 := calc
      _ ≤ r * (A * ‖e (v t)‖ ^ 2) := mul_le_mul hball haE (norm_nonneg _) ((norm_nonneg _).trans hball)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrA (sq_nonneg _)
    have hinner : -(‖e (v t)‖ ^ 2 / 2) ≤ ⟪e (x t), e (a t)⟫_ℝ := by
      have := (abs_le.mp (abs_real_inner_le_norm (e (x t)) (e (a t)))).1
      linarith
    have hl : |s * l (a t)| ≤ C * ‖e (v t)‖ ^ 2 := calc
      _ ≤ 1 * |l (a t)| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul, ← Real.norm_eq_abs]
        simpa only [C, mul_assoc] using (l.le_opNorm (a t)).trans
          (mul_le_mul_of_nonneg_left haV (norm_nonneg _))
    have hh := mul_le_mul_of_nonneg_left hinner hC
    dsimp [f'']
    linarith [(abs_le.mp hl).1]
  have hinter (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      Icc (0 : ℝ) 1 ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have heq t (ht : t ∈ interior (Icc (0 : ℝ) 1)) : deriv f t = f' t :=
    ((hf t (interior_subset ht)).hasDerivAt (hinter t ht)).deriv
  have h₂ t (ht : t ∈ interior (Icc (0 : ℝ) 1)) : HasDerivAt (deriv f) (f'' t) t :=
    ((hf' t (interior_subset ht)).hasDerivAt (hinter t ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun u hu => heq u hu)
  exact convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      change 0 ≤ deriv (deriv f) t
      rw [(h₂ t ht).deriv]
      exact hpos t (interior_subset ht))

/-- The two convex barrier sublevels containing the generators contain the closed hull. -/
theorem slab_of_generators (e : E ≃L[ℝ] F) (l : E →L[ℝ] ℝ)
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    {G : Set E} {r C B : ℝ} (hC : 0 ≤ C)
    (hG : ∀ x ∈ G, x ∈ coordinateBall e 0 r ∧ |l x| ≤ B)
    (htrap : ∀ ab : E × E, ab.1 ∈ coordinateBall e 0 r → ab.2 ∈ coordinateBall e 0 r →
        ab ∈ g.segmentDomain ∧
        (∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ coordinateBall e 0 r) ∧
        ∀ s : ℝ, |s| ≤ 1 → ConvexOn ℝ (Icc 0 1)
          (fun t => s * l (g.segment ab t) + C * ‖e (g.segment ab t)‖ ^ 2)) :
    ∀ x ∈ closure (shortHull g G), |l x| ≤ B + C * r ^ 2 := by
  classical
  let L s := coordinateBall e 0 r ∩ {x : E | s * l x + C * ‖e x‖ ^ 2 ≤ B + C * r ^ 2}
  have hsub (s : ℝ) (hs : |s| ≤ 1) : closure (shortHull g G) ⊆ L s := by
    have hclosed : IsClosed (L s) :=
      (coordinateBall_closed e 0 r).inter (isClosed_le (by fun_prop) continuous_const)
    apply closure_minimal _ hclosed
    apply HullStageDescent.hull_minimal
    · intro x hx
      obtain ⟨hb, hl⟩ := hG x hx
      have hb' : ‖e x‖ ≤ r := by
        simpa only [coordinateBall, mem_preimage, e.map_zero, mem_closedBall, dist_zero_right] using hb
      refine ⟨hb, ?_⟩
      change s * l x + C * ‖e x‖ ^ 2 ≤ _
      have h : s * l x ≤ |l x| := (le_abs_self (s * l x)).trans (by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg (l x)))
      exact add_le_add (h.trans hl) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hb' 2) hC)
    · intro a ha b hb t
      obtain ⟨hd, hball, hv⟩ := htrap (a, b) ha.1 hb.1
      change (if (a, b) ∈ g.segmentDomain then g.segment (a, b) (t : ℝ) else a) ∈ L s
      rw [if_pos hd]
      refine ⟨hball t t.property, ?_⟩
      have ht := t.property
      change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 at ht
      have hc := (hv s hs).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 (t : ℝ))
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, g.segment_zero hd, g.segment_one hd] at hc
      change s * l (g.segment (a, b) t) + C * ‖e (g.segment (a, b) t)‖ ^ 2 ≤ _
      have ha' : s * l a + C * ‖e a‖ ^ 2 ≤ B + C * r ^ 2 := ha.2
      have hb' : s * l b + C * ‖e b‖ ^ 2 ≤ B + C * r ^ 2 := hb.2
      exact hc.trans (by
        have h := add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hb' ht.1)
        linarith)
  intro x hx
  have hp := (hsub 1 (by norm_num) hx).2
  have hm := (hsub (-1) (by norm_num) hx).2
  change 1 * l x + C * ‖e x‖ ^ 2 ≤ B + C * r ^ 2 at hp
  change -1 * l x + C * ‖e x‖ ^ 2 ≤ B + C * r ^ 2 at hm
  exact abs_le.mpr ⟨by linarith [mul_nonneg hC (sq_nonneg ‖e x‖)],
    by linarith [mul_nonneg hC (sq_nonneg ‖e x‖)]⟩

/-- The prescribed triangle has a linearly small hull and a quadratic slab in
each coordinate direction that annihilates its generator plane. -/
theorem exists_scaled_hull_slab [ProperSpace F] (e : E ≃L[ℝ] F) (l : E →L[ℝ] ℝ)
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : E) (hv : l v = 0) (hw : l w = 0) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g {(-r) • v, r • v, g.endpoint (0, r • w)}),
        ‖x‖ ≤ K * r ∧ |l x| ≤ K * r ^ 2 := by
  obtain ⟨B, hB, d, hd, hExp, _⟩ := exists_quadratic_errors g hΓ
  obtain ⟨C, hC, R, hR, htrap⟩ := exists_convex_barriers e l g hΓ.continuousAt
  let L := ‖e v‖ + ‖(e : E →L[ℝ] F)‖ * (‖w‖ + B * ‖w‖ ^ 2) + 1
  let D := ‖l‖ * (B * ‖w‖ ^ 2) + C * L ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨‖(e.symm : F →L[ℝ] E)‖ * L + D, by positivity, ?_⟩
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖w‖ < d :=
    (((continuous_id.mul continuous_const).continuousAt (x := (0 : ℝ))).tendsto.eventually
      (show Set.Iio d ∈ 𝓝 ((0 : ℝ) * ‖w‖) by simpa only [zero_mul] using Iio_mem_nhds hd)
      ).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ r : ℝ in 𝓝[>] 0, L * r < R :=
    (((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto.eventually
      (show Set.Iio R ∈ 𝓝 (L * (0 : ℝ)) by simpa only [mul_zero] using Iio_mem_nhds hR)
      ).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h₁, h₂, h₃] with r hr hr₁ hr₂ hr₃
  have hrp : 0 < r := hr
  let G : Set E := {(-r) • v, r • v, g.endpoint (0, r • w)}
  let Q := closure (shortHull g G)
  have he := hExp (r • w) (by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hrp])
  have he' : ‖g.endpoint (0, r • w) - r • w‖ ≤ (B * ‖w‖ ^ 2) * r ^ 2 := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_pow, mul_comm (r ^ 2), mul_assoc]
      using he
  have hbound : ‖g.endpoint (0, r • w)‖ ≤ (‖w‖ + B * ‖w‖ ^ 2) * r := by
    have hn := norm_add_le (g.endpoint (0, r • w) - r • w) (r • w)
    rw [sub_add_cancel] at hn
    have hh := hn.trans (add_le_add_right he' ‖r • w‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp] at hh
    have hrq : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hrp.le (sub_nonneg.mpr hr₁.le)]
    have hi := mul_le_mul_of_nonneg_left hrq (mul_nonneg hB (sq_nonneg ‖w‖))
    linarith
  have hG (x : E) (hx : x ∈ G) :
      x ∈ coordinateBall e 0 (L * r) ∧ |l x| ≤ (‖l‖ * (B * ‖w‖ ^ 2)) * r ^ 2 := by
    have hbase : r * ‖e v‖ ≤ L * r :=
      mul_comm r ‖e v‖ ▸ mul_le_mul_of_nonneg_right
        (by dsimp [L]; linarith [show 0 ≤ ‖(e : E →L[ℝ] F)‖ * (‖w‖ + B * ‖w‖ ^ 2) by positivity] : ‖e v‖ ≤ L) hrp.le
    rcases hx with (rfl | rfl | rfl)
    · constructor
      · simpa only [coordinateBall, mem_preimage, map_smul, map_zero, mem_closedBall,
          dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hrp] using hbase
      · simp only [map_smul, hv, smul_zero, abs_zero]
        positivity
    · constructor
      · simpa only [coordinateBall, mem_preimage, map_smul, map_zero, mem_closedBall,
          dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hrp] using hbase
      · simp only [map_smul, hv, smul_zero, abs_zero]
        positivity
    · constructor
      · have hb := ((e : E →L[ℝ] F).le_opNorm (g.endpoint (0, r • w))).trans
          (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))
        simp only [coordinateBall, mem_preimage, map_zero, mem_closedBall, dist_zero_right]
        exact hb.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith [norm_nonneg (e v)]) hrp.le)
      · have hl : l (g.endpoint (0, r • w) - r • w) = l (g.endpoint (0, r • w)) := by
          simp [hw]
        rw [← hl, ← Real.norm_eq_abs]
        exact (l.le_opNorm _).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left he' (norm_nonneg _))
  have htr := htrap (L * r) hr₃.le
  intro x hx
  have hQ : Q ⊆ coordinateBall e 0 (L * r) := by
    exact (compact_closed_shortHull e g (fun y hy => (hG y hy).1)
      (fun ab ha hb => ⟨(htr ab ha hb).1, (htr ab ha hb).2.1⟩)).1
  have hx' : ‖e x‖ ≤ L * r := by
    simpa only [coordinateBall, mem_preimage, map_zero, mem_closedBall, dist_zero_right] using hQ hx
  refine ⟨?_, ?_⟩
  · have hh := (e.symm : F →L[ℝ] E).le_opNorm (e x)
    change ‖e.symm (e x)‖ ≤ _ at hh
    rw [e.symm_apply_apply] at hh
    have hk := mul_le_mul_of_nonneg_left hx' (norm_nonneg (e.symm : F →L[ℝ] E))
    linarith [mul_nonneg hD hrp.le]
  · have hh := slab_of_generators e l g hC hG htr x hx
    dsimp [D]
    rw [mul_pow] at hh
    linarith [mul_nonneg (mul_nonneg (norm_nonneg (e.symm : F →L[ℝ] E)) hL) (sq_nonneg r)]

#print axioms exists_quadratic_errors
#print axioms exists_scaled_hull_slab

end KKM.ShortHullSlab
