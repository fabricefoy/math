import CoupledQuarticRegularity

/-! Actual endpoint fields for the coupled quartic, with a common parallel
frame for the forward, reversed and coincident subintervals. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal

namespace KKM.CoupledQuarticSpray

open KKM.AffineSubchord KKM.ShortGeodesicChart ShortExponential KKM.GaussLemma
open KKM.ParallelJacobi KKM.EndpointJacobi KKM.SprayMidpointSemigroup KKM.AffineMidpointExpansion
noncomputable section

private theorem velocityCoeff_contDiffAt {F : Phase → Point} {z : Phase}
    (h : ContDiffAt ℝ 2 F z) : ContDiffAt ℝ 1 (velocityCoeff F) z := by
  unfold velocityCoeff
  exact (((compL ℝ Point Phase Point).flip (inr ℝ Point Point)).contDiff.contDiffAt.comp _
    (h.fderiv_right (m := 1) (by norm_num))).const_smul _

private theorem curvature_continuousAt {F : Phase → Point} {z : Phase}
    (h : ContDiffAt ℝ 2 F z) : ContinuousAt (curvature F) z := by
  have hB := velocityCoeff_contDiffAt h
  let C := (compL ℝ Point Phase Point).flip (inl ℝ Point Point)
  have hC₀ : ContinuousAt C (fderiv ℝ F z) := C.continuous.continuousAt
  have hc : ContinuousAt (fun w => C (fderiv ℝ F w)) z :=
    hC₀.comp (h.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hC : ContinuousAt (positionCoeff F) z := hc.neg
  have hB' := (hB.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hS : ContinuousAt (spray F) z := continuous_snd.continuousAt.prodMk h.continuousAt
  have hh : ContinuousAt (fun w => fderiv ℝ (velocityCoeff F) w (spray F w)) z :=
    isBoundedBilinearMap_apply.continuous.continuousAt.comp (hB'.prodMk hS)
  exact (hC.sub hh).sub (hB.continuousAt.pow 2)

private theorem velocityCoeff_dilation {F : Phase → Point}
    (hquad : ∀ (x v : Point) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    {c : ℝ} (hc : c ≠ 0) {z : Phase} (hF : DifferentiableAt ℝ F z) :
    velocityCoeff F (velocityDilation c z) = c • velocityCoeff F z := by
  rw [velocityCoeff, homogeneous_fderiv_velocity hquad hc hF, velocityCoeff]
  apply ContinuousLinearMap.ext
  intro w
  simp only [comp_apply, smul_apply, inr_apply, velocityDilation_apply, map_smul, smul_zero,
    smul_smul]
  rw [show ((0 : Point), c⁻¹ • w) = c⁻¹ • (0,w) by simp, map_smul, smul_smul]
  congr 1
  field_simp
  ring

private theorem positionCoeff_dilation {F : Phase → Point}
    (hquad : ∀ (x v : Point) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    {c : ℝ} (hc : c ≠ 0) {z : Phase} (hF : DifferentiableAt ℝ F z) :
    positionCoeff F (velocityDilation c z) = c^2 • positionCoeff F z := by
  rw [positionCoeff, homogeneous_fderiv_velocity hquad hc hF, positionCoeff]
  ext w
  simp only [comp_apply, smul_apply, inl_apply, velocityDilation_apply, smul_zero, neg_apply, smul_neg]

private theorem curvature_dilation {F : Phase → Point}
    (hquad : ∀ (x v : Point) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    {c : ℝ} (hc : c ≠ 0) {z : Phase} (hF : ContDiffAt ℝ 2 F z)
    (hFc : ContDiffAt ℝ 2 F (velocityDilation c z)) :
    curvature F (velocityDilation c z) = c^2 • curvature F z := by
  have hd := (velocityCoeff_contDiffAt hF).differentiableAt le_rfl
  have he := (velocityCoeff_contDiffAt hFc).differentiableAt le_rfl
  have hcl : HasFDerivAt (velocityDilation c) (velocityDilation c) z :=
    (velocityDilation (E := Point) c).hasFDerivAt
  have hEq := ((hd.hasFDerivAt.const_smul c).congr_of_eventuallyEq
    ((hF.eventually (by norm_num)).mono fun w hw => velocityCoeff_dilation hquad hc
      (hw.differentiableAt (by norm_num)))).fderiv
  have hB := ((he.hasFDerivAt.comp z hcl).fderiv).symm.trans hEq
  have hB' := congrArg (fun L : Phase →L[ℝ] End Point => L (spray F z)) hB
  have hph : spray F (velocityDilation c z) = c • velocityDilation c (spray F z) := by
    rcases z with ⟨x,v⟩
    change (c • v, F (x,c • v)) = (c • v, c • c • F (x,v))
    rw [hquad, smul_smul, pow_two]
  rw [curvature, curvature, positionCoeff_dilation hquad hc (hF.differentiableAt (by norm_num)),
    velocityCoeff_dilation hquad hc (hF.differentiableAt (by norm_num)), hph, map_smul]
  rw [show fderiv ℝ (velocityCoeff F) (velocityDilation c z) (velocityDilation c (spray F z)) =
      c • fderiv ℝ (velocityCoeff F) z (spray F z) from hB']
  simp only [pow_two, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_sub]

private abbrev I : Set ℝ := Icc 0 1

private theorem ht0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
private theorem ht1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
private theorem htm : (1/2 : ℝ) ∈ I := by norm_num [I]

private theorem affine_time_maps {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    MapsTo (fun u : ℝ => s + (t-s)*u) I I := by
  intro u hu
  have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hs ht (sub_nonneg.mpr hu.2) hu.1
    (show 1-u+u=1 by ring)
  convert h using 1
  simp only [smul_eq_mul]
  ring

private theorem endpoint_field_on_interval {F : Phase → Point}
    (hquad : ∀ (x v : Point) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    {g : ShortExponential F 0} {γ : ℝ → Phase}
    (P : ParallelFrame (fun u => velocityCoeff F (γ u)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {D : ℝ → Phase →L[ℝ] Phase}
    (hD : ∀ u ∈ I, HasFDerivAt
      (fun ab => g.path (g.endpointChart.symm ab) u) (D u) ((γ s).1, (γ t).1))
    (hY : ∀ w : Point, let Y := fun u => D u (0, P.P t w)
      IsPhaseJacobi g (g.endpointChart.symm ((γ s).1, (γ t).1)) Y ∧
        (Y 0).1 = 0 ∧ (Y 1).1 = P.P t w)
    (hsub : EqOn (g.path (g.endpointChart.symm ((γ s).1, (γ t).1))) (affinePhase γ s t) I)
    (hflow : ∀ u ∈ I, HasDerivWithinAt γ (spray F (γ u)) I u)
    (hγ : ∀ u ∈ I, ContDiffAt ℝ 2 F (γ u))
    (hσ : ∀ u ∈ I, t ≠ s → ContDiffAt ℝ 2 F (affinePhase γ s t u))
    (hrest : HasFDerivAt F (0 : Phase →L[ℝ] Point) ((γ s).1, 0)) :
    DifferentiableAt ℝ (midpoint g (γ s).1) (γ t).1 ∧
    midpoint g (γ s).1 (γ t).1 = (γ ((s + t) / 2)).1 ∧
    ∀ w : Point, ∃ y dy : ℝ → Point, y 0 = 0 ∧ y 1 = w ∧
      y (1 / 2) = P.Q ((s + t) / 2)
        (fderiv ℝ (midpoint g (γ s).1) (γ t).1 (P.P t w)) ∧
      ∀ u ∈ I, let r := s + (t-s)*u
        HasDerivWithinAt y (dy u) I u ∧
        HasDerivWithinAt dy (-((t-s)^2) • P.Q r (curvature F (γ r) (P.P r (y u)))) I u := by
  let l := t-s
  let τ (u : ℝ) := s + l*u
  let σ := affinePhase γ s t
  have hτ := affine_time_maps hs ht
  have hτ1 : τ 1 = t := by dsimp [τ,l]; ring
  have hτm : τ (1/2) = (s+t)/2 := by dsimp [τ,l]; ring
  have hd := ((fst ℝ Point Point).hasFDerivAt.comp ((γ s).1,(γ t).1) (hD _ htm)).comp (γ t).1
    ((hasFDerivAt_const (γ s).1 (γ t).1).prodMk (hasFDerivAt_id (γ t).1))
  change HasFDerivAt (midpoint g (γ s).1) _ (γ t).1 at hd
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · change (g.path (g.endpointChart.symm ((γ s).1, (γ t).1)) (1/2)).1 = _
    rw [hsub htm, ← hτm]
    rfl
  intro w
  let Y := fun u => D u (0, P.P t w)
  obtain ⟨hV,h0,h1⟩ := hY w
  have hV' (u : ℝ) (hu : u ∈ I) :
      HasDerivWithinAt Y (fderiv ℝ (spray F) (σ u) (Y u)) I u := by
    have h := hV u hu
    rwa [hsub hu] at h
  let y (u : ℝ) := P.Q (τ u) (Y u).1
  let dy (u : ℝ) := P.Q (τ u) ((Y u).2 + velocityCoeff F (σ u) (Y u).1)
  refine ⟨y,dy, ?_, ?_, ?_, ?_⟩
  · change P.Q (τ 0) (Y 0).1 = _
    rw [h0, map_zero]
  · change P.Q (τ 1) (Y 1).1 = _
    rw [hτ1,h1,P.QP _ ht]
  · change P.Q (τ (1/2)) (Y (1/2)).1 = _
    rw [hτm,hd.fderiv]
    rfl
  by_cases hts : t = s
  · have hl : l = 0 := sub_eq_zero.mpr hts
    have hτc (u : ℝ) : τ u = s := by simp [τ,hl]
    have hσc (u : ℝ) : σ u = ((γ s).1,0) := by simp [σ,affinePhase,hts]
    have hB0 (u : ℝ) : velocityCoeff F (σ u) = 0 := by
      simp [hσc,velocityCoeff,hrest.fderiv]
    have hfst (u : ℝ) (hu : u ∈ I) :
        HasDerivWithinAt (fun u => (Y u).1) (Y u).2 I u := by
      have H := hV' u hu
      rw [hσc, fderiv_phase hrest.differentiableAt, hrest.fderiv] at H
      exact (fst ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt u H
    have hsnd (u : ℝ) (hu : u ∈ I) :
        HasDerivWithinAt (fun u => (Y u).2) 0 I u := by
      have H := hV' u hu
      rw [hσc, fderiv_phase hrest.differentiableAt, hrest.fderiv] at H
      exact (snd ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt u H
    intro u hu
    constructor
    · simpa only [y,dy,hτc,hB0,zero_apply,add_zero] using
        (P.Q s).hasFDerivAt.comp_hasDerivWithinAt u (hfst u hu)
    · simpa only [dy,hτc,hB0,zero_apply,add_zero,map_zero,hts,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),
        neg_zero,zero_smul] using (P.Q s).hasFDerivAt.comp_hasDerivWithinAt u (hsnd u hu)
  · have hl : l ≠ 0 := sub_ne_zero.mpr hts
    have hBs (u : ℝ) (hu : u ∈ I) :
        velocityCoeff F (σ u) = l • velocityCoeff F (γ (τ u)) :=
      velocityCoeff_dilation hquad hl ((hγ _ (hτ hu)).differentiableAt (by norm_num))
    have hR (u : ℝ) (hu : u ∈ I) :
        curvature F (σ u) = l^2 • curvature F (γ (τ u)) :=
      curvature_dilation hquad hl (hγ _ (hτ hu)) (hσ _ hu hts)
    let R := P.reanchor (C' := fun u => velocityCoeff F (σ u)) hτ hBs
    have hQ (u : ℝ) (v : Point) : P.Q s (R.Q u v) = P.Q (τ u) v := by
      change P.Q s (P.P s (P.Q (τ u) v)) = _
      rw [P.QP _ hs]
    have hode := phase_variation_in_parallel_frame R
      (affine_path_derivative hquad hflow hs ht) (fun u hu => hσ u hu hts) hV'
    intro u hu
    let Y₁ (v : ℝ) := R.Q v (Y v).1
    let Y₂ (v : ℝ) := R.Q v ((Y v).2 + velocityCoeff F (σ v) (Y v).1)
    have hY₁ (v : ℝ) : y v = P.Q s (Y₁ v) := (hQ _ _).symm
    have hY₂ (v : ℝ) : dy v = P.Q s (Y₂ v) := (hQ _ _).symm
    refine ⟨?_, ?_⟩
    · have h := (P.Q s).hasFDerivAt.comp_hasDerivWithinAt u (hode u hu).1
      rw [← hY₂ u] at h
      exact h.congr (fun v _ => hY₁ v) (hY₁ u)
    · have h := (P.Q s).hasFDerivAt.comp_hasDerivWithinAt u (hode u hu).2
      change HasDerivWithinAt (fun v => P.Q s (Y₂ v))
        (P.Q s (-(R.Q u (curvature F (σ u) (R.P u (Y₁ u)))))) I u at h
      rw [map_neg, hQ, show R.P u (Y₁ u) = (Y u).1 from R.PQ u hu _, hR u hu,
        smul_apply, map_smul] at h
      have H := h.congr (fun v _ => hY₂ v) (hY₂ u)
      have he : P.P (τ u) (y u) = (Y u).1 := P.PQ _ (hτ hu) _
      change HasDerivWithinAt dy (-(l^2) • P.Q (τ u) (curvature F (γ (τ u))
        (P.P (τ u) (y u)))) I u
      simpa only [he, neg_smul] using H

/-- The checked endpoint derivatives on all signed subintervals of one
short nonconstant chord, in the same frame along the original chord. -/
theorem midpointFields_of_c11 {F : Phase → Point}
    (hquad : ∀ (x v : Point) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    (hc : LocalC11 F) (g : ShortExponential F 0) :
    ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ g.source ∧
      let γ := g.path z
      z.2 ≠ 0 →
      (∀ u ∈ Icc 0 (1 : ℝ), (γ u).2 ≠ 0) ∧
      (∀ s t : ℝ, s ∈ Icc 0 (1 : ℝ) → t ∈ Icc 0 (1 : ℝ) → ((γ s).1,(γ t).1) ∈ g.segmentDomain) ∧
      ∃ P : ParallelFrame (fun u => velocityCoeff F (γ u)),
        let A (u : ℝ) := (P.Q u).comp ((curvature F (γ u)).comp (P.P u))
        ContinuousOn A (Icc 0 1) ∧ MidpointFields g γ P.P P.Q A := by
  obtain ⟨ρ,hρ,L,hd,hsmooth,hrest,hLipD,hLipF⟩ := hc
  let U := ball ((0 : Point),(0 : Point)) ρ
  have hU : U ∈ 𝓝 ((0 : Point),(0 : Point)) := ball_mem_nhds _ hρ
  obtain ⟨hLD,hLV,hD⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  have hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 ((0 : Point),(0 : Point)), LipschitzOnWith K (spray F) S :=
    ⟨_,U,hU,hLV⟩
  have hAff := short_geodesic_affine_data g hquad hL
  obtain ⟨W,hWo,hW₀,hWdom,hW⟩ := endpoint_variation_of_lipschitz g ⟨L,U,hU,hLD⟩ hL
    ((show ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ U from hU).mono fun z hz => hD z hz)
  obtain ⟨δ,hδ,hδs⟩ := Metric.mem_nhds_iff.mp (g.source_open.mem_nhds g.rest_mem)
  obtain ⟨ε,hε,hεW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hW₀)
  filter_upwards [hAff, shortExponential_phase_stays_near g (ball_mem_nhds _ (lt_min hρ hδ)),
    g.stays_near _ (ball_mem_nhds _ hε)] with z hz hstay hpos
  refine ⟨hz.1, ?_⟩
  let γ := g.path z
  dsimp only
  intro hnz
  have hscaled (u : ℝ) (hu : u ∈ I) (c : ℝ) (hc : |c| ≤ 1) :
      ((γ u).1, c • (γ u).2) ∈ U ∧ ((γ u).1, c • (γ u).2) ∈ g.source := by
    have h := hstay u hu
    change dist (γ u) (0,0) < min ρ δ at h
    have h' : ‖(γ u).1‖ < min ρ δ ∧ ‖(γ u).2‖ < min ρ δ := by
      simpa only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, max_lt_iff] using h
    have hv : ‖c • (γ u).2‖ < min ρ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt h'.2
    have hb (e : ℝ) (he : min ρ δ ≤ e) : ((γ u).1, c • (γ u).2) ∈
        ball ((0 : Point),(0 : Point)) e := by
      simpa only [mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, max_lt_iff]
        using And.intro (h'.1.trans_le he) (hv.trans_le he)
    exact ⟨hb ρ (min_le_left _ _),hδs (hb δ (min_le_right _ _))⟩
  have hnonzero (u : ℝ) (hu : u ∈ I) : (γ u).2 ≠ 0 := by
    intro hzero
    have hu₀ : u ≠ 0 := by
      rintro rfl
      exact hnz (by simpa [γ,g.initial z hz.1] using hzero)
    have h := (hz.2 u hu 0 ht0).2.2 ht1
    change g.path (affinePhase γ u 0 0) 1 = affinePhase γ u 0 1 at h
    have hbase : affinePhase γ u 0 0 = ((γ u).1,0) := by simp [affinePhase,hzero]
    rw [hbase, g.stationary _ (by
      simpa using (hscaled u hu 0 (by norm_num)).2) 1 ht1] at h
    have hv : (0 : Point) = (-u) • (γ 0).2 := by
      simpa only [affinePhase, sub_zero, zero_sub, mul_one, add_neg_cancel] using congrArg Prod.snd h
    exact (smul_ne_zero (neg_ne_zero.mpr hu₀) (by simpa [γ,g.initial z hz.1] using hnz)) hv.symm
  have hγ (u : ℝ) (hu : u ∈ I) : ContDiffAt ℝ 2 F (γ u) := by
    apply hsmooth (γ u) _ (hnonzero u hu)
    simpa only [one_smul, Prod.mk.eta] using (hscaled u hu 1 (by norm_num)).1
  have hγc : ContinuousOn γ I := fun u hu => (g.follows z hz.1 u hu).continuousWithinAt
  have hBc : ContinuousOn (fun u => velocityCoeff F (γ u)) I := fun u hu =>
    (velocityCoeff_contDiffAt (hγ u hu)).continuousAt.comp_continuousWithinAt (hγc u hu)
  obtain ⟨P⟩ := exists_parallelFrame hBc
  have hpair (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) : ((γ s).1,(γ t).1) ∈ W := by
    apply hεW
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hpos s hs,hpos t ht⟩
  refine ⟨hnonzero, fun s t hs ht => hWdom (hpair s t hs ht), P, ?_, ?_⟩
  · have hPc : ContinuousOn P.P I := fun u hu => (P.Pderiv u hu).continuousWithinAt
    have hQc : ContinuousOn P.Q I := fun u hu => (P.Qderiv u hu).continuousWithinAt
    have hR : ContinuousOn (fun u => curvature F (γ u)) I := fun u hu =>
      (curvature_continuousAt (hγ u hu)).comp_continuousWithinAt (hγc u hu)
    exact hQc.clm_comp (hR.clm_comp hPc)
  · intro s t hs ht
    obtain ⟨D,hD,hW'⟩ := hW _ (hpair s t hs ht)
    have hσ (u : ℝ) (hu : u ∈ I) (hts : t ≠ s) : ContDiffAt ℝ 2 F (affinePhase γ s t u) := by
      have htime := affine_time_maps hs ht hu
      have hl : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩
      exact hsmooth _ (hscaled _ htime _ hl).1
        (smul_ne_zero (sub_ne_zero.mpr hts) (hnonzero _ htime))
    exact endpoint_field_on_interval hquad P hs ht hD
      (fun w => ⟨(hW' (0,P.P t w)).1, (hW' (0,P.P t w)).2.1, (hW' (0,P.P t w)).2.2.1⟩)
      (hz.2 s hs t ht).2.1 (g.follows z hz.1) hγ hσ (hrest _ (by
        simpa only [zero_smul] using (hscaled s hs 0 (by norm_num)).1))

/-- Nonconstant chords of the actual scaled quartic chart satisfy
the endpoint-field hypothesis of the two-midpoint support theorem. -/
theorem quartic_midpointFields (a r : ℝ) (g : ShortExponential (scaled r (acceleration a)) 0) :
    ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ g.source ∧
      let γ := g.path z
      z.2 ≠ 0 →
      (∀ u ∈ Icc 0 (1 : ℝ), (γ u).2 ≠ 0) ∧
      (∀ s t : ℝ, s ∈ Icc 0 (1 : ℝ) → t ∈ Icc 0 (1 : ℝ) → ((γ s).1,(γ t).1) ∈ g.segmentDomain) ∧
      ∃ P : ParallelFrame (fun u => velocityCoeff (scaled r (acceleration a)) (γ u)),
        ContinuousOn (transportedCurvature a r γ P.P P.Q) (Icc 0 1) ∧
        MidpointFields g γ P.P P.Q (transportedCurvature a r γ P.P P.Q) :=
  midpointFields_of_c11 (scaled_acceleration_velocity_smul a r) (scaled_acceleration_c11 a r) g

theorem exists_quartic_shortExponential (a r : ℝ) :
    Nonempty (ShortExponential (scaled r (acceleration a)) 0) := by
  obtain ⟨ρ,hρ,_,hD,_,hrest,hLip,_⟩ := scaled_acceleration_c11 a r
  exact shortExponential_of_c11 (ball_mem_nhds _ hρ) (scaled_acceleration_velocity_smul a r)
    hD (hrest 0 (mem_ball_self hρ)) hLip

theorem exists_actual_quartic_shortExponential (a : ℝ) :
    Nonempty (ShortExponential (acceleration a) 0) := by
  obtain ⟨ρ,hρ,_,hD,_,hrest,hLip,_⟩ := acceleration_c11 a
  exact shortExponential_of_c11 (ball_mem_nhds _ hρ) (acceleration_velocity_smul a)
    hD (hrest 0 (mem_ball_self hρ)) hLip

/-- The support semigroup on sufficiently short actual quartic chords,
expressed directly in the physical coordinates. -/
theorem actual_quartic_short_chord_support_semigroup (a : ℝ)
    (g : ShortExponential (acceleration a) 0) :
    ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ g.source ∧
      let γ := g.path z
      ∀ (K : Set Point) (b : ℝ), z.2 ≠ 0 → b ∈ Ioo 0 1 →
        (∀ᶠ s in 𝓝 b, (γ s).1 ∈ K) → (γ b).1 ∈ K →
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K → midpoint g ab.1 ab.2 ∈ K) →
        ∀ t : ℝ, 0 ≤ t → ∀ m : Point →L[ℝ] ℝ,
        (∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1, m w ≤ 0) →
        ∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1,
          (m.comp (NormedSpace.exp ℝ (t • curvature (acceleration a) (γ b)))) w ≤ 0 := by
  filter_upwards [midpointFields_of_c11 (acceleration_velocity_smul a) (acceleration_c11 a) g]
    with z hz
  refine ⟨hz.1, ?_⟩
  dsimp only
  intro K b hv hb hγ hq hmid t ht m hm
  obtain ⟨_,hdom,P,hA,hfields⟩ := hz.2 hv
  have hnh : Icc 0 (1 : ℝ) ∈ 𝓝 b :=
    mem_of_superset (isOpen_Ioo.mem_nhds hb) Ioo_subset_Icc_self
  exact support_semigroup_of_endpoint_fields g (g.path z) P.P P.Q _ hnh
    ((hA b (Ioo_subset_Icc_self hb)).continuousAt hnh) rfl P.PQ hfields (fun s hs t hT => hdom s t hs hT) hγ hq hmid ht m hm

/-- At each positive scale the actual short chords preserve supports for
the exponential of the unscaled curvature, with no endpoint-field input. -/
theorem scaled_quartic_short_chord_support_semigroup (a : ℝ) {r : ℝ} (hr : 0 < r)
    (g : ShortExponential (scaled r (acceleration a)) 0) :
    ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ g.source ∧
      let γ := g.path z
      ∀ (K : Set Point) (b : ℝ), z.2 ≠ 0 → b ∈ Ioo 0 1 →
        (∀ᶠ s in 𝓝 b, (γ s).1 ∈ K) → (γ b).1 ∈ K →
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K → midpoint g ab.1 ab.2 ∈ K) →
        ∀ t : ℝ, 0 ≤ t → ∀ m : Point →L[ℝ] ℝ,
        (∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1, m w ≤ 0) →
        ∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1,
          (m.comp (NormedSpace.exp ℝ (t • curvature (acceleration a) (phaseDilation r (γ b))))) w ≤ 0 := by
  obtain ⟨ρ,hρ,_,_,hsmooth,_,_,_⟩ := acceleration_c11 a
  let P₀ : Phase →L[ℝ] Phase := phaseDilation r
  have hS : P₀ ⁻¹' ball ((0 : Point),(0 : Point)) ρ ∈ 𝓝 ((0 : Point),(0 : Point)) := by
    have H := P₀.continuous.continuousAt (x := ((0 : Point),(0 : Point))).tendsto
    rw [show P₀ ((0 : Point),(0 : Point)) = 0 from P₀.map_zero] at H
    exact H (ball_mem_nhds _ hρ)
  filter_upwards [quartic_midpointFields a r g, shortExponential_phase_stays_near g hS] with z hz hnear
  refine ⟨hz.1, ?_⟩
  dsimp only
  intro K b hv hb hγ hq hmid t ht m hm
  obtain ⟨hnz,hdom,P,hA,hfields⟩ := hz.2 hv
  have hb' := Ioo_subset_Icc_self hb
  have hnh : Icc 0 (1 : ℝ) ∈ 𝓝 b := mem_of_superset (isOpen_Ioo.mem_nhds hb) Ioo_subset_Icc_self
  have hR := curvature_scaled (hsmooth _ (hnear b hb') (hnz b hb'))
  have h := support_semigroup_of_endpoint_fields g (g.path z) P.P P.Q _ hnh
    ((hA b hb').continuousAt hnh) rfl P.PQ hfields (fun s hs t hT => hdom s t hs hT)
    hγ hq hmid (t := t/r^2) (by positivity) m hm
  rw [hR, unscaled_time hr.ne'] at h
  exact h

end
end KKM.CoupledQuarticSpray
