import SprayJoinExclusions
import SmoothVariationalFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Endpoint maps through zero scale near separated flat chords. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SprayScaledEndpoints

open KKM.ShortGeodesicChart KKM.CoupledQuarticSpray KKM.VariationalFlow
open KKM.ShortSegmentMinimization KKM.AffineSubchord KKM.GaussLemma
open private homogeneous_bounds from CoupledQuarticRegularity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev ScaledPhase (E : Type*) := ℝ × (E × E)

private abbrev I := Icc (0 : ℝ) 1
private theorem zero_I : (0 : ℝ) ∈ I := by norm_num [I]
private theorem one_I : (1 : ℝ) ∈ I := by norm_num [I]

variable {A : E × E → E}

/-- Smoothness at every nonzero velocity over a position neighborhood. -/
def SmoothOffRest (A : E × E → E) : Prop :=
  ∃ R > (0 : ℝ), ∀ x v : E, ‖x‖ < R → v ≠ 0 → ContDiffAt ℝ ∞ A (x,v)

def physical (z : ScaledPhase E) : E × E := (z.1 • z.2.1,z.1 • z.2.2)

def scaledField (A : E × E → E) (z : ScaledPhase E) : ScaledPhase E :=
  (0,z.2.2,z.1 • A (z.1 • z.2.1,z.2.2))

/-- Rescale the actual physical flow, with its affine limit at scale zero. -/
def scaledPath (g : ShortExponential A 0) (z : ScaledPhase E) (t : ℝ) : ScaledPhase E :=
  if z.1 = 0 then (z.1,z.2.1+t • z.2.2,z.2.2)
  else (z.1,z.1⁻¹ • (g.path (physical z) t).1,z.1⁻¹ • (g.path (physical z) t).2)

@[simp] theorem scaledPath_zero_scale (g : ShortExponential A 0) (x v : E) (t : ℝ) :
    scaledPath g (0,x,v) t = (0,x+t • v,v) := by simp [scaledPath]

private theorem scaledPath_initial (g : ShortExponential A 0) {z : ScaledPhase E}
    (hz : physical z ∈ g.source) : scaledPath g z 0 = z := by
  by_cases hr : z.1 = 0
  · simp only [scaledPath,if_pos hr,zero_smul,add_zero,Prod.eta]
  · rw [scaledPath,if_neg hr,g.initial _ hz]
    simp [physical,smul_smul,hr]

private theorem scaledPath_follows (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    {z : ScaledPhase E} (hz : physical z ∈ g.source) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (scaledPath g z) (scaledField A (scaledPath g z t)) I t := by
  by_cases hr : z.1 = 0
  · have he : scaledPath g z = fun t => (0,z.2.1+t • z.2.2,z.2.2) := by
      funext s
      rw [scaledPath,if_pos hr,hr]
    rw [he]
    have hpos : HasDerivWithinAt (fun t : ℝ => z.2.1+t • z.2.2) z.2.2 I t := by
      simpa using (((hasDerivAt_id t).smul_const z.2.2).const_add z.2.1).hasDerivWithinAt
    simpa [scaledField] using (hasDerivWithinAt_const t I (c := (0 : ℝ))).prodMk
      (hpos.prodMk (hasDerivWithinAt_const t I (c := z.2.2)))
  · have hp := g.follows _ hz t ht
    have hx : HasDerivWithinAt (fun s => (g.path (physical z) s).1)
        (g.path (physical z) t).2 I t := hp.fst
    have hv : HasDerivWithinAt (fun s => (g.path (physical z) s).2)
        (A (g.path (physical z) t)) I t := hp.snd
    have hp' : HasDerivWithinAt
        (fun s => (z.1,z.1⁻¹ • (g.path (physical z) s).1,z.1⁻¹ • (g.path (physical z) s).2))
        (0,z.1⁻¹ • (g.path (physical z) t).2,z.1⁻¹ • A (g.path (physical z) t)) I t :=
      (hasDerivWithinAt_const t I (c := z.1)).prodMk
      (HasDerivWithinAt.prodMk (hx.const_smul z.1⁻¹) (hv.const_smul z.1⁻¹))
    have he : z.1⁻¹ • A (g.path (physical z) t) =
        z.1 • A ((g.path (physical z) t).1,z.1⁻¹ • (g.path (physical z) t).2) := by
      rw [hhom,smul_smul]
      congr 1
      field_simp
      ring
    have hpEq : scaledPath g z =
        fun s => (z.1,z.1⁻¹ • (g.path (physical z) s).1,z.1⁻¹ • (g.path (physical z) s).2) :=
      funext fun s => if_neg hr
    rw [hpEq]
    simpa [scaledField,smul_smul,hr,he] using hp'

/-- The physical velocity differs from its initial value by a uniform
quadratic error, and the displacement is bounded by twice the initial speed. -/
private theorem short_flow_bound [CompleteSpace E] (g : ShortExponential A 0)
    {ρ K : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K)
    (hacc : ∀ z ∈ ball ((0 : E),0) ρ, ‖A z‖ ≤ K*‖z.2‖^2) :
    ∀ᶠ z : E × E in 𝓝 (0,0), z ∈ g.source ∧ ∀ t ∈ I,
      ‖(g.path z t).2-z.2‖ ≤ (4*K)*‖z.2‖^2 ∧
      ‖(g.path z t).1-z.1‖ ≤ 2*‖z.2‖ := by
  let δ := min ρ (1/(2*K))
  have hKp : 0 < K := by linarith
  have hδ : 0 < δ := lt_min hρ (by positivity)
  filter_upwards [g.source_open.mem_nhds g.rest_mem,
    shortExponential_phase_stays_near g (ball_mem_nhds _ hδ)] with z hz hstay
  let v := fun s => (g.path z s).2
  have hV (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt v (A (g.path z s)) I s :=
    (g.follows z hz s hs).snd
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero_I⟩
    (ContinuousOn.norm fun t ht => (hV t ht).continuousWithinAt)
  let B := ‖v s‖
  have hBp : 0 ≤ B := norm_nonneg _
  have hmax' (t : ℝ) (ht : t ∈ I) : ‖v t‖ ≤ B := hmax ht
  have hB : B ≤ 1/(2*K) := by
    have h := hstay s hs
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,Prod.fst_zero,Prod.snd_zero,dist_zero_right] at h
    exact h.2.le.trans (min_le_right _ _)
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖A (g.path z t)‖ ≤ K*B^2 :=
    (hacc _ (ball_subset_ball (min_le_left _ _) (hstay t (Ico_subset_Icc_self ht)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax' t (Ico_subset_Icc_self ht)) _) hKp.le)
  have hvel (t : ℝ) (ht : t ∈ I) : ‖v t-z.2‖ ≤ K*B^2 := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hV hb t ht
    have h0 : v 0 = z.2 := congrArg Prod.snd (g.initial _ hz)
    rw [h0,sub_zero] at H
    exact H.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hKB : K*B ≤ 1/2 := by
    have H := (le_div_iff₀ (show 0 < 2*K by positivity)).mp hB
    nlinarith only [H]
  have hB' : B ≤ 2*‖z.2‖ := by
    have H := norm_le_norm_add_norm_sub z.2 (v s)
    rw [norm_sub_rev] at H
    have H' := mul_le_mul_of_nonneg_right hKB hBp
    change B ≤ ‖z.2‖+‖v s-z.2‖ at H
    nlinarith only [H,hvel s hs,H']
  refine ⟨hz,fun t ht => ⟨(hvel t ht).trans ?_,?_⟩⟩
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBp hB' 2) hKp.le
    exact H.trans_eq (by ring)
  · have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (g.follows z hz t ht).fst)
      (fun t ht => (hmax' t (Ico_subset_Icc_self ht)).trans hB') t ht
    rw [sub_zero] at H
    simpa only [g.initial _ hz] using H.trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ 2*‖z.2‖) ht.2)

/-- The rescaled phase at every fixed time is smooth through zero scale
near a flat initial condition with nonzero velocity. -/
theorem scaledPath_smooth [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (x v : E) (hv : v ≠ 0) {t : ℝ} (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (fun z => scaledPath g z t) (0,x,v) := by
  obtain ⟨R,hR,hsm⟩ := hsmooth
  obtain ⟨ρ,hρ,K,hK,hbound⟩ := homogeneous_bounds hhom
    (fun v hv => (hsm 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top))
  let K₀ : Set (E × E) := closedBall (0 : E) (‖x‖+3*‖v‖+4) ×ˢ closedBall v (‖v‖/2)
  let W : Set (ScaledPhase E) := {z | z.2.2 ≠ 0 ∧ ‖z.1 • z.2.1‖ < R}
  have hvo : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hKv (q : E × E) (hq : q ∈ K₀) : q.2 ≠ 0 := by
    intro he
    have h : dist q.2 v ≤ ‖v‖/2 := hq.2
    rw [he,dist_zero_left] at h
    linarith
  have hC : IsCompact K₀ := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hCv : Convex ℝ K₀ := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hWopen : IsOpen W := by
    have h₁ : IsOpen {z : ScaledPhase E | z.2.2 ≠ 0} :=
      isOpen_ne_fun (continuous_snd.snd) continuous_const
    have h₂ : Continuous (fun z : ScaledPhase E => ‖z.1 • z.2.1‖) := by fun_prop
    exact h₁.inter (isOpen_lt h₂ continuous_const)
  obtain ⟨O,T,hOo,_,hO,hT,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hC hWopen (by
      rintro ⟨r,q⟩ ⟨hr,hq⟩
      change r = 0 at hr
      subst r
      refine ⟨hKv q hq,?_⟩
      simpa using hR)
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.mp (hOo.mem_nhds (hO (mem_singleton 0)))
  let S : Set (ScaledPhase E) := closedBall (0 : ℝ) (δ/2) ×ˢ K₀
  have hSW : S ⊆ W := fun z hz =>
    hsub ⟨hδO (closedBall_subset_ball (half_lt_self hδ) hz.1),hT hz.2⟩
  have hV (z : ScaledPhase E) (hz : z ∈ W) : ContDiffAt ℝ ∞ (scaledField A) z := by
    have ha := hsm _ _ hz.2 hz.1
    have h₁ : ContDiffAt ℝ ∞ (fun z : ScaledPhase E => (z.1 • z.2.1,z.2.2)) z := by fun_prop
    have h₂ := ha.comp z h₁
    unfold scaledField
    fun_prop
  have hp : Continuous (physical (E := E)) := by unfold physical; fun_prop
  have hq : ∀ᶠ z : ScaledPhase E in 𝓝 (0,x,v), physical z ∈ g.source ∧
      ∀ τ ∈ I, ‖(g.path (physical z) τ).2-(physical z).2‖ ≤ (4*K)*‖(physical z).2‖^2 ∧
        ‖(g.path (physical z) τ).1-(physical z).1‖ ≤ 2*‖(physical z).2‖ := by
    have h := (hp.continuousAt (x := (0,x,v))).tendsto
    rw [show physical (0,x,v) = (0,0) by simp [physical]] at h
    exact h.eventually (short_flow_bound g hρ hK fun z hz => (hbound z hz).1)
  have hsc (f : ScaledPhase E → ℝ) (hf : Continuous f) {c : ℝ} (hc : f (0,x,v) < c) :
      ∀ᶠ z in 𝓝 (0,x,v), f z < c := hf.continuousAt.eventually (Iio_mem_nhds hc)
  have hstay : ∀ᶠ z : ScaledPhase E in 𝓝 (0,x,v), physical z ∈ g.source ∧
      ∀ τ ∈ I, scaledPath g z τ ∈ S := by
    filter_upwards [hq,
      hsc (fun z => |z.1|) (by fun_prop) (c := δ/2) (by simpa using half_pos hδ),
      hsc (fun z => ‖z.2.1-x‖) (by fun_prop) (c := 1) (by simp),
      hsc (fun z => ‖z.2.2‖) (by fun_prop) (c := ‖v‖+1) (by simp),
      hsc (fun z => ‖z.2.2-v‖) (by fun_prop) (c := ‖v‖/4) (by simpa using hvo),
      hsc (fun z => |z.1| *(4*K)*(‖v‖+1)^2) (by fun_prop)
        (c := ‖v‖/4) (by simpa using hvo)]
      with z hz hr hx' hv' hv'' herr
    refine ⟨hz.1,fun τ hτ => ?_⟩
    have hx'' : ‖z.2.1‖ ≤ ‖x‖+1 :=
      (by rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub x z.2.1 :
        ‖z.2.1‖ ≤ ‖x‖+‖z.2.1-x‖).trans (add_le_add_left hx'.le _)
    have hr' : z.1 ∈ closedBall (0 : ℝ) (δ/2) := by
      simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hr.le
    by_cases hzr : z.1 = 0
    · simp only [scaledPath,if_pos hzr]
      refine ⟨hr',?_,?_⟩
      · rw [mem_closedBall,dist_zero_right]
        have H := norm_add_le z.2.1 (τ • z.2.2)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1] at H
        have H' := mul_le_of_le_one_left (norm_nonneg z.2.2) hτ.2
        linarith only [H,H',hx'',hv',hvo]
      · change dist z.2.2 v ≤ ‖v‖/2
        rw [dist_eq_norm]
        linarith only [hv'',hvo]
    · simp only [scaledPath,if_neg hzr]
      refine ⟨hr',?_,?_⟩
      · have H := (hz.2 τ hτ).2
        change ‖(g.path (physical z) τ).1-z.1 • z.2.1‖ ≤ 2*‖z.1 • z.2.2‖ at H
        have He : (g.path (physical z) τ).1-z.1 • z.2.1 =
            z.1 • (z.1⁻¹ • (g.path (physical z) τ).1-z.2.1) := by
          simp [smul_sub,smul_smul,hzr]
        rw [He,norm_smul,norm_smul,Real.norm_eq_abs] at H
        have Hd := le_of_mul_le_mul_left (show |z.1| *‖z.1⁻¹ • (g.path (physical z) τ).1-z.2.1‖ ≤
            |z.1| *(2*‖z.2.2‖) by simpa only [mul_left_comm] using H) (abs_pos.mpr hzr)
        rw [mem_closedBall,dist_zero_right]
        linarith only [norm_le_norm_add_norm_sub z.2.1 (z.1⁻¹ • (g.path (physical z) τ).1), norm_sub_rev z.2.1 (z.1⁻¹ • (g.path (physical z) τ).1),
          Hd,hx'',hv',hvo]
      · have H := (hz.2 τ hτ).1
        change ‖(g.path (physical z) τ).2-z.1 • z.2.2‖ ≤ (4*K)*‖z.1 • z.2.2‖^2 at H
        have He : (g.path (physical z) τ).2-z.1 • z.2.2 =
            z.1 • (z.1⁻¹ • (g.path (physical z) τ).2-z.2.2) := by
          simp [smul_sub,smul_smul,hzr]
        rw [He,norm_smul,norm_smul,Real.norm_eq_abs] at H
        have Hd := le_of_mul_le_mul_left (show |z.1| *‖z.1⁻¹ • (g.path (physical z) τ).2-z.2.2‖ ≤
            |z.1| *(|z.1| *(4*K)*‖z.2.2‖^2) by convert H using 1; ring) (abs_pos.mpr hzr)
        have He' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv'.le 2)
          (by positivity : 0 ≤ |z.1| *(4*K))
        change dist (z.1⁻¹ • (g.path (physical z) τ).2) v ≤ ‖v‖/2
        rw [dist_eq_norm]
        have Ht := norm_add_le (z.1⁻¹ • (g.path (physical z) τ).2-z.2.2) (z.2.2-v)
        rw [sub_add_sub_cancel] at Ht
        linarith only [Ht,Hd,He',herr,hv'']
  obtain ⟨U,hU,hUo,hU₀⟩ := _root_.eventually_nhds_iff.mp hstay
  have H := smooth_flow (by norm_num : (0 : ℝ) ≤ 1)
    ((isCompact_closedBall _ _).prod hC) ((convex_closedBall _ _).prod hCv)
    hUo hSW hV (fun z hz τ hτ => (hU z hz).2 τ hτ)
    (fun z hz => scaledPath_initial g (hU z hz).1)
    (fun z hz τ hτ => scaledPath_follows g hhom (hU z hz).1 hτ) ht
  exact H.contDiffAt (hUo.mem_nhds hU₀)


/-- The scaled endpoint map keeps the scale and the initial position. -/
def scaledEndpoint (g : ShortExponential A 0) (z : ScaledPhase E) : ScaledPhase E :=
  (z.1,z.2.1,(scaledPath g z 1).2.1)

@[simp] theorem scaledEndpoint_zero (g : ShortExponential A 0) (x v : E) :
    scaledEndpoint g (0,x,v) = (0,x,x+v) := by simp [scaledEndpoint]

theorem scaledEndpoint_smooth [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (x v : E) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (scaledEndpoint g) (0,x,v) := by
  have H := scaledPath_smooth g hhom hsmooth x v hv one_I
  unfold scaledEndpoint
  fun_prop

/-- On the zero-scale slice the differential in both spatial arguments
is that of the flat endpoint map. The scale column is unrestricted. -/
private theorem endpoint_invertible_derivative
    (g : ShortExponential A 0) {x v : E}
    (h : DifferentiableAt ℝ (scaledEndpoint g) (0,x,v)) :
    ∃ D : ScaledPhase E ≃L[ℝ] ScaledPhase E,
      HasFDerivAt (scaledEndpoint g) (D : ScaledPhase E →L[ℝ] ScaledPhase E) (0,x,v) := by
  let L := fderiv ℝ (scaledEndpoint g) (0,x,v)
  let J := ShortExponential.endpointLinear (E := E)
  let B := (snd ℝ ℝ (E × E)).comp (L.comp (inl ℝ ℝ (E × E)))
  let D := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd J B
  refine ⟨D,?_⟩
  have hL : HasFDerivAt (scaledEndpoint g) L (0,x,v) := h.hasFDerivAt
  have hfst (z : ScaledPhase E) : (L z).1 = z.1 := by
    have hf := (fst ℝ ℝ (E × E)).hasFDerivAt.comp (0,x,v) hL
    exact congrArg (fun M : ScaledPhase E →L[ℝ] ℝ => M z)
      (hf.unique (show HasFDerivAt (fun z : ScaledPhase E => z.1) (fst ℝ ℝ (E × E)) (0,x,v)
        from (fst ℝ ℝ (E × E)).hasFDerivAt))
  have hzero (w : E × E) : L (0,w) = (0,J w) := by
    have H := hL.comp (x,v) (inr ℝ ℝ (E × E)).hasFDerivAt
    have H' : HasFDerivAt (scaledEndpoint g ∘ inr ℝ ℝ (E × E))
        ((inr ℝ ℝ (E × E)).comp (J : (E × E) →L[ℝ] (E × E))) (x,v) := by
      have H' := ((inr ℝ ℝ (E × E)).comp (J : (E × E) →L[ℝ] (E × E))).hasFDerivAt (x := (x,v))
      convert H' using 1
      funext q
      change scaledEndpoint g (0,q.1,q.2) = (0,q.1,q.2+q.1)
      rw [scaledEndpoint_zero,add_comm q.1]
    exact congrArg (fun M : (E × E) →L[ℝ] ScaledPhase E => M w) (H.unique H')
  have he : (D : ScaledPhase E →L[ℝ] ScaledPhase E) = L := by
    apply ContinuousLinearMap.ext
    intro z
    have hd : L z = L (0,z.2)+L (z.1,0) := by rw [← map_add]; simp
    change (z.1,J z.2+(L (z.1,0)).2) = L z
    rw [hd,hzero]
    exact Prod.ext (by simpa using (hfst (z.1,0)).symm) rfl
  rwa [he]

/-- The physical short logarithm divided by the scale, with its flat value
at scale zero. -/
def scaledLog [CompleteSpace E] (g : ShortExponential A 0) (z : ScaledPhase E) : E :=
  if z.1 = 0 then z.2.2-z.2.1
  else z.1⁻¹ • pairLog g (z.1 • z.2.1) (z.1 • z.2.2)

@[simp] theorem scaledLog_zero [CompleteSpace E] (g : ShortExponential A 0) (x y : E) :
    scaledLog g (0,x,y) = y-x := by simp [scaledLog]

/-- Invert the smooth scaled endpoint map and identify its spatial component
with the logarithm of the actual short-chord chart at every nonzero scale. -/
theorem scaledLog_smooth [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (x y : E) (hxy : y ≠ x) :
    ContDiffAt ℝ ∞ (scaledLog g) (0,x,y) := by
  let z₀ : ScaledPhase E := (0,x,y-x)
  have h₀ : scaledEndpoint g z₀ = (0,x,y) := by simp [z₀,add_comm x]
  have hF : ContDiffAt ℝ ∞ (scaledEndpoint g) z₀ :=
    scaledEndpoint_smooth g hhom hsmooth x (y-x) (sub_ne_zero.mpr hxy)
  obtain ⟨D,hD⟩ := endpoint_invertible_derivative g (hF.differentiableAt (by simp))
  let e := hF.toPartialHomeomorph (scaledEndpoint g) hD (by simp)
  have hmem : z₀ ∈ e.source := hF.mem_toPartialHomeomorph_source hD (by simp)
  have he : ContDiffAt ℝ ∞ e.symm (0,x,y) := by
    rw [← h₀]
    exact hF.to_localInverse hD (by simp)
  have htarget : (0,x,y) ∈ e.target := by
    have ht := e.map_source hmem
    change scaledEndpoint g z₀ ∈ e.target at ht
    rwa [h₀] at ht
  have he₀ : e.symm (0,x,y) = z₀ := by
    rw [← h₀]
    exact e.left_inv hmem
  have hpre : Tendsto (fun z => physical (e.symm z)) (𝓝 (0,x,y)) (𝓝 (0,0)) := by
    have hp : Continuous (physical (E := E)) := by unfold physical; fun_prop
    have h := hp.continuousAt.tendsto.comp he.continuousAt.tendsto
    simpa [he₀,z₀,physical] using h
  refine ((snd ℝ E E).contDiff.contDiffAt.comp _ ((snd ℝ ℝ (E × E)).contDiff.contDiffAt.comp _ he)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds htarget,
    hpre.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)]
    with z hz hchart
  let w := e.symm z
  have hw : scaledEndpoint g w = z := e.right_inv hz
  have hr : w.1 = z.1 := by simpa only [scaledEndpoint] using congrArg Prod.fst hw
  have hx : w.2.1 = z.2.1 := by
    simpa only [scaledEndpoint] using congrArg (fun q : ScaledPhase E => q.2.1) hw
  have hy : (scaledPath g w 1).2.1 = z.2.2 := congrArg (fun q : ScaledPhase E => q.2.2) hw
  change scaledLog g z = w.2.2
  symm
  by_cases hr' : z.1 = 0
  · have hw' : w.1 = 0 := hr.trans hr'
    simp only [scaledPath,if_pos hw',one_smul,hx] at hy
    simp only [scaledLog,if_pos hr']
    rw [← hy,add_sub_cancel_left]
  · have hw' : w.1 ≠ 0 := fun h => hr' (hr.symm.trans h)
    have h₁ : g.endpointChart (physical w) = (z.1 • z.2.1,z.1 • z.2.2) := by
      rw [g.endpointChart_apply]
      apply Prod.ext
      · simp [physical,hr,hx]
      · simp only [scaledPath,if_neg hw'] at hy
        have hv := congrArg (fun q : E => w.1 • q) hy
        simpa [smul_smul,hr',ShortExponential.endpoint,hr] using hv
    have h₂ := g.endpointChart.left_inv hchart
    rw [h₁] at h₂
    rw [scaledLog,if_neg hr',pairLog,h₂]
    change w.2.2 = z.1⁻¹ • (w.1 • w.2.2)
    rw [hr,smul_smul,inv_mul_cancel₀ hr',one_smul]


/-- Position and tangent on the actual scaled base segment. -/
def scaledBase [CompleteSpace E] (g : ShortExponential A 0) (a b : E) (p : ℝ × ℝ) : E × E :=
  (scaledPath g (p.1,a,scaledLog g (p.1,a,b)) p.2).2

@[simp] theorem scaledBase_zero [CompleteSpace E] (g : ShortExponential A 0) (a b : E) (t : ℝ) :
    scaledBase g a b (0,t) = (a+t • (b-a),b-a) := by simp [scaledBase]


/-- The scaled base uses exactly the phase of the endpoint-selected physical
chord, at every affine parameter. -/
theorem scaledBase_actual [CompleteSpace E] (g : ShortExponential A 0) (a b : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (r • a,r • b) ∈ g.segmentDomain ∧
      ∀ t : ℝ,
        let z := g.path (g.endpointChart.symm (r • a,r • b)) t
        scaledBase g a b (r,t) = (r⁻¹ • z.1,r⁻¹ • z.2) := by
  have ht : Tendsto (fun r : ℝ => (r • a,r • b)) (𝓝[>] 0) (𝓝 (0,0)) := by
    have hc : Continuous (fun r : ℝ => (r • a,r • b)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with r hd hr
  have hn : r ≠ 0 := ne_of_gt hr
  have h₁ : physical (r,a,scaledLog g (r,a,b)) = g.endpointChart.symm (r • a,r • b) := by
    have hf := g.inverse_initial_position hd.1.1
    simpa only [physical,scaledLog,if_neg hn,smul_smul,mul_inv_cancel₀ hn,one_smul,pairLog] using
      (Prod.ext hf.symm rfl : (r • a,(g.endpointChart.symm (r • a,r • b)).2) = _)
  exact ⟨hd,fun t => by simp only [scaledBase,scaledPath,if_neg hn,h₁]⟩

theorem scaledBase_smooth [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (a b : E) (hab : b ≠ a) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (scaledBase g a b) (0,t₀) := by
  let w (p : ℝ × ℝ) := scaledLog g (p.1,a,b)
  let phase (p : ℝ × ℝ) : ScaledPhase E := (p.1,a,p.2 • w p)
  let Y (p : ℝ × ℝ) := scaledPath g (phase p) 1
  have hlog := scaledLog_smooth g hhom hsmooth a b hab
  let q (p : ℝ × ℝ) : ScaledPhase E := (p.1,a,b)
  have hqs : ContDiffAt ℝ ∞ q (0,t₀) := by unfold q; fun_prop
  have hws : ContDiffAt ℝ ∞ w (0,t₀) :=
    (show ContDiffAt ℝ ∞ (scaledLog g) (q (0,t₀)) from hlog).comp (0,t₀) hqs
  have hps : ContDiffAt ℝ ∞ phase (0,t₀) := by unfold phase; fun_prop
  have hp₀ : phase (0,t₀) = (0,a,t₀ • (b-a)) := by simp [phase,w]
  have hYs : ContDiffAt ℝ ∞ Y (0,t₀) := by
    have hY := scaledPath_smooth g hhom hsmooth a _ (smul_ne_zero ht₀.1.ne' (sub_ne_zero.mpr hab)) one_I
    rw [← hp₀] at hY
    exact hY.comp _ hps
  have hreg := homogeneous_c11 hhom (fun v hv => by
    obtain ⟨R,hR,hs⟩ := hsmooth
    exact (hs 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨ρ,hρ,_,hd,_,_,hLipD,hLipF⟩ := hreg
  obtain ⟨_,hLip,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  have hAff := short_geodesic_affine_data g hhom ⟨_,_,ball_mem_nhds _ hρ,hLip⟩
  let oldPhase (p : ℝ × ℝ) := physical (p.1,a,w p)
  have hOld : ContinuousAt oldPhase (0,t₀) := by unfold oldPhase physical; fun_prop
  have hOld₀ : oldPhase (0,t₀) = (0,0) := by simp [oldPhase,physical]
  have hEv := hOld.tendsto
  rw [hOld₀] at hEv
  have hscale : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((Y p).2.1,p.2⁻¹ • (Y p).2.2)) (0,t₀) := by
    have hn : ((0,t₀) : ℝ × ℝ).2 ≠ 0 := ht₀.1.ne'
    have hi : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2⁻¹) (0,t₀) :=
      contDiffAt_snd.inv hn
    exact hYs.snd.fst.prodMk (hi.smul hYs.snd.snd)
  refine hscale.congr_of_eventuallyEq ?_
  filter_upwards [hEv.eventually hAff,
    (continuous_snd.continuousAt (x := ((0,t₀) : ℝ × ℝ))).eventually (isOpen_Ioo.mem_nhds ht₀)]
    with p hp hp'
  have hpt : p.2 ∈ Ioo (0 : ℝ) 1 := hp'
  by_cases hr : p.1 = 0
  · simp [Y,phase,w,scaledBase,scaledPath,hr,scaledLog,smul_smul,hpt.1.ne']
  · have H := (hp.2 0 zero_I p.2 (Ioo_subset_Icc_self hpt)).2.2 one_I
    have hZ : affinePhase (g.path (oldPhase p)) 0 p.2 0 = physical (phase p) := by
      simp only [affinePhase,sub_zero,mul_zero,add_zero,g.initial _ hp.1]
      simp [oldPhase,physical,phase,smul_comm p.2 p.1 (w p)]
    rw [hZ] at H
    have h' : g.path (physical (phase p)) 1 =
        ((g.path (oldPhase p) p.2).1,p.2 • (g.path (oldPhase p) p.2).2) := by
      simpa [affinePhase] using H
    simp [Y,phase,scaledBase,scaledPath,hr,← show oldPhase p = physical (p.1,a,w p) from rfl,
      h',smul_smul,hpt.1.ne',w]
    rw [show p.2⁻¹ * (p.1⁻¹*p.2) = p.1⁻¹ by
      calc p.2⁻¹ * (p.1⁻¹*p.2) = (p.2⁻¹ * p.2)*p.1⁻¹ := by ring
           _ = p.1⁻¹ := by simp [hpt.1.ne']]


open KKM.SprayFiveArcDescent

abbrev Coord3 := Fin 3 → ℝ

/-- The determinant covector has the direction of the normal to the join
plane. Dividing by its norm has no effect on the zero contact test. -/
def volumeNormal (v u : Coord3) : Coord3 →L[ℝ] ℝ :=
  (v 1*u 2-v 2*u 1) • proj 0 +
    (v 2*u 0-v 0*u 2) • proj 1 +
    (v 0*u 1-v 1*u 0) • proj 2

theorem volumeNormal_apply (v u w : Coord3) :
    volumeNormal v u w = (v 1*u 2-v 2*u 1)*w 0 +
      (v 2*u 0-v 0*u 2)*w 1 + (v 0*u 1-v 1*u 0)*w 2 := by
  simp [volumeNormal]

theorem volumeNormal_annihilates (v u : Coord3) :
    volumeNormal v u v = 0 ∧ volumeNormal v u u = 0 := by
  constructor <;> rw [volumeNormal_apply] <;> ring

private theorem volumeNormal_slide (a b c : Coord3) (t : ℝ) :
    volumeNormal (b-a) (c-(a+t • (b-a))) = volumeNormal (b-a) (c-a) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [volumeNormal_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The unnormalized signed contact equation for the actual apex logarithm
and tangent of the actual base. The acceleration is A = −2G. -/
def apexFootEquation {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (a b c : Coord3) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let Y := scaledBase g a b p
  let u := scaledLog g (p.1,Y.1,c)
  let Xu := (p.1 • Y.1,u)
  let Xv := (p.1 • Y.1,Y.2)
  (-σ/2) * volumeNormal Y.2 u (fderiv ℝ A Xu (0,Y.2)-fderiv ℝ A Xv (0,u))

def flatProfile (A : Coord3 × Coord3 → Coord3) (a b c : Coord3) (σ : ℝ) (w : Coord3) : ℝ :=
  (-σ/2)*volumeNormal (b-a) (c-a) (A (0,w))

private theorem flatProfile_fderiv {A : Coord3 × Coord3 → Coord3} {a b c : Coord3}
    {σ : ℝ} {w : Coord3} (h : DifferentiableAt ℝ A (0,w)) (d : Coord3) :
    fderiv ℝ (flatProfile A a b c σ) w d =
      (-σ/2)*volumeNormal (b-a) (c-a) (fderiv ℝ A (0,w) (0,d)) := by
  have h₁ := h.hasFDerivAt.comp w (inr ℝ Coord3 Coord3).hasFDerivAt
  have h₂ := (volumeNormal (b-a) (c-a)).hasFDerivAt.comp w h₁
  have h₃ := h₂.const_smul (-σ/2)
  have he := congrArg (fun D : Coord3 →L[ℝ] ℝ => D d) h₃.fderiv
  exact he


/-- Identify the algebraic expression with the signed contact residual of
the actual two tangent directions. The determinant covector fixes its scale. -/
theorem apexFootEquation_eq_residual {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0) (a b c : Coord3) (σ : ℝ) (p : ℝ × ℝ)
    (hU : DifferentiableAt ℝ A (p.1 • (scaledBase g a b p).1,
      scaledLog g (p.1,(scaledBase g a b p).1,c)))
    (hV : DifferentiableAt ℝ A (p.1 • (scaledBase g a b p).1,(scaledBase g a b p).2)) :
    let Y := scaledBase g a b p
    let u := scaledLog g (p.1,Y.1,c)
    let P := fun w => (-σ/2)*volumeNormal Y.2 u (A (p.1 • Y.1,w))
    apexFootEquation g a b c σ p = contactResidual P u Y.2 := by
  let Y := scaledBase g a b p
  let u := scaledLog g (p.1,Y.1,c)
  let X := p.1 • Y.1
  let V := Y.2
  let P := fun w => (-σ/2)*volumeNormal V u (A (X,w))
  change apexFootEquation g a b c σ p = contactResidual P u V
  have hd {w : Coord3} (h : DifferentiableAt ℝ A (X,w)) (k : Coord3) :
      fderiv ℝ P w k = (-σ/2)*volumeNormal V u (fderiv ℝ A (X,w) (0,k)) := by
    have hf : HasFDerivAt (fun w : Coord3 => (X,w)) (inr ℝ Coord3 Coord3) w := by
      convert (hasFDerivAt_const X w).prodMk (hasFDerivAt_id w) using 1
    have h₁ := h.hasFDerivAt.comp w hf
    have h₂ := ((volumeNormal V u).hasFDerivAt.comp w h₁).const_smul (-σ/2)
    exact congrArg (fun L : Coord3 →L[ℝ] ℝ => L k) h₂.fderiv
  rw [contactResidual,hd hU,hd hV]
  change (-σ/2)*volumeNormal V u (fderiv ℝ A (X,u) (0,V)-fderiv ℝ A (X,V) (0,u)) = _
  rw [map_sub,mul_sub]

theorem apexFootEquation_zero {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (a b c : Coord3) (σ t : ℝ) (hU : DifferentiableAt ℝ A (0,c-(a+t • (b-a))))
    (hV : DifferentiableAt ℝ A (0,b-a)) :
    apexFootEquation g a b c σ (0,t) =
      contactResidual (flatProfile A a b c σ) (c-(a+t • (b-a))) (b-a) := by
  simp only [apexFootEquation,scaledBase_zero,scaledLog_zero,zero_smul,volumeNormal_slide]
  rw [contactResidual,flatProfile_fderiv hU,flatProfile_fderiv hV,map_sub,mul_sub]

theorem apexFootEquation_smooth {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (a b c : Coord3) (σ : ℝ)
    (hab : b ≠ a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hc : c ≠ a+t • (b-a)) :
    ContDiffAt ℝ ∞ (apexFootEquation g a b c σ) (0,t) := by
  let Y := scaledBase g a b
  let L (p : ℝ × ℝ) : ScaledPhase Coord3 := (p.1,(Y p).1,c)
  let u (p : ℝ × ℝ) := scaledLog g (L p)
  have hY : ContDiffAt ℝ ∞ Y (0,t) := scaledBase_smooth g hhom hsmooth a b hab ht
  have hL : ContDiffAt ℝ ∞ L (0,t) := by unfold L; fun_prop
  have hL₀ : L (0,t) = (0,a+t • (b-a),c) := by simp [L,Y]
  have hu₀ : u (0,t) = c-(a+t • (b-a)) := by simp [u,hL₀]
  have hu : ContDiffAt ℝ ∞ u (0,t) := by
    have H := scaledLog_smooth g hhom hsmooth _ _ hc
    rw [← hL₀] at H
    exact H.comp (0,t) hL
  let Xu (p : ℝ × ℝ) : Coord3 × Coord3 := (p.1 • (Y p).1,u p)
  let Xv (p : ℝ × ℝ) : Coord3 × Coord3 := (p.1 • (Y p).1,(Y p).2)
  have hXu : ContDiffAt ℝ ∞ Xu (0,t) := by unfold Xu; fun_prop
  have hXv : ContDiffAt ℝ ∞ Xv (0,t) := by unfold Xv; fun_prop
  obtain ⟨R,hR,hsm⟩ := hsmooth
  have hAu : ContDiffAt ℝ ∞ A (Xu (0,t)) := by
    simpa only [Xu,zero_smul,hu₀] using hsm 0 _ (by simpa using hR) (sub_ne_zero.mpr hc)
  have hAv : ContDiffAt ℝ ∞ A (Xv (0,t)) := by
    simpa only [Xv,zero_smul,Y,scaledBase_zero] using hsm 0 _ (by simpa using hR) (sub_ne_zero.mpr hab)
  have hDu : ContDiffAt ℝ ∞ (fun p => fderiv ℝ A (Xu p)) (0,t) :=
    (hAu.fderiv_right (m := ∞) (by simp)).comp (0,t) hXu
  have hDv : ContDiffAt ℝ ∞ (fun p => fderiv ℝ A (Xv p)) (0,t) :=
    (hAv.fderiv_right (m := ∞) (by simp)).comp (0,t) hXv
  let v (p : ℝ × ℝ) := (Y p).2
  let Z (p : ℝ × ℝ) := fderiv ℝ A (Xu p) (0,v p)-fderiv ℝ A (Xv p) (0,u p)
  have hvs : ContDiffAt ℝ ∞ v (0,t) := hY.snd
  have hZ : ContDiffAt ℝ ∞ Z (0,t) := by
    have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((0 : Coord3),v p)) (0,t) := by
      exact contDiffAt_const.prodMk hvs
    have h₂ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((0 : Coord3),u p)) (0,t) := by
      exact contDiffAt_const.prodMk hu
    exact (hDu.clm_apply h₁).sub (hDv.clm_apply h₂)
  have hcoord {f : ℝ × ℝ → Coord3} (hf : ContDiffAt ℝ ∞ f (0,t)) (i : Fin 3) :
      ContDiffAt ℝ ∞ (fun p => f p i) (0,t) :=
    (proj i : Coord3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (0,t) hf
  change ContDiffAt ℝ ∞ (fun p => (-σ/2)*volumeNormal (v p) (u p) (Z p)) (0,t)
  simp only [volumeNormal_apply]
  exact contDiffAt_const.mul
    (((((hcoord hvs 1).mul (hcoord hu 2)).sub ((hcoord hvs 2).mul (hcoord hu 1))).mul (hcoord hZ 0)).add
      ((((hcoord hvs 2).mul (hcoord hu 0)).sub ((hcoord hvs 0).mul (hcoord hu 2))).mul (hcoord hZ 1)) |>.add
      ((((hcoord hvs 0).mul (hcoord hu 1)).sub ((hcoord hvs 1).mul (hcoord hu 0))).mul (hcoord hZ 2)))


/-- A symmetric quadratic contributes zero to the contact equation. -/
private theorem contactResidual_sub_quadratic {P : Coord3 → ℝ} {u v : Coord3}
    (B : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hu : DifferentiableAt ℝ P u) (hv : DifferentiableAt ℝ P v) :
    contactResidual (fun x => P x-B x x) u v = contactResidual P u v := by
  have hquad (x : Coord3) := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  have hdu := (hu.hasFDerivAt.sub (hquad u)).fderiv
  have hdv := (hv.hasFDerivAt.sub (hquad v)).fderiv
  simp only [id_eq] at hdu hdv
  rw [contactResidual,contactResidual,hdu,hdv]
  simp only [sub_apply,add_apply,comp_apply,id_apply,coe_coe,flip_apply]
  rw [hB v u]
  ring

/-- The contact data at a selected flat foot. The Hessian is taken after
subtracting a symmetric quadratic common to the two tangent directions. -/
structure SimpleFlatFoot (P : Coord3 → ℝ) (u v : Coord3) : Prop where
  contact : contactResidual P u v = 0
  transverse : ∃ (B : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ)
      (H : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ),
    (∀ x y, B x y = B y x) ∧
    fderiv ℝ (fun w => P w-B w w) v = 0 ∧
    HasFDerivAt (fderiv ℝ (fun w => P w-B w w)) H u ∧ H v v ≠ 0

private theorem apexFootEquation_simple {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (a b c : Coord3) (σ : ℝ)
    (hab : b ≠ a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hc : c ≠ a+t • (b-a))
    (hf : SimpleFlatFoot (flatProfile A a b c σ) (c-(a+t • (b-a))) (b-a)) :
    apexFootEquation g a b c σ (0,t) = 0 ∧
      fderiv ℝ (apexFootEquation g a b c σ) (0,t) (0,1) ≠ 0 := by
  let P := flatProfile A a b c σ
  let V := b-a
  let U (s : ℝ) := c-(a+s • V)
  have hsmData := hsmooth
  obtain ⟨R,hR,hA⟩ := hsmData
  have hAd {w : Coord3} (hw : w ≠ 0) : DifferentiableAt ℝ A (0,w) :=
    (hA 0 w (by simpa using hR) hw).differentiableAt (by simp)
  have hP {w : Coord3} (hw : w ≠ 0) : DifferentiableAt ℝ P w := by
    have H := (hAd hw).comp w (inr ℝ Coord3 Coord3).differentiableAt
    exact ((volumeNormal (b-a) (c-a)).differentiableAt.comp w H).const_mul _
  have hV : V ≠ 0 := sub_ne_zero.mpr hab
  have hU : U t ≠ 0 := sub_ne_zero.mpr hc
  have hUs : ∀ᶠ s in 𝓝 t, U s ≠ 0 := by
    have h : Continuous U := by unfold U; fun_prop
    exact h.continuousAt.eventually (isOpen_ne.mem_nhds hU)
  refine ⟨(apexFootEquation_zero g a b c σ t (hAd hU) (hAd hV)).trans hf.contact,?_⟩
  obtain ⟨B,H,hB,hBV,hH,hHne⟩ := hf.transverse
  let p := fun w => P w-B w w
  have hlin : HasDerivAt (fun s : ℝ => contactResidual p (U s) V) (-(H V V)) t := by
    have hf' := flat_foot_residual_derivative hH hBV
    have hs' : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
    have Hcomp := hf'.comp_of_eq t hs' (show (0 : ℝ) = (fun s : ℝ => s-t) t by simp)
    have hshift : HasDerivAt (fun s : ℝ => contactResidual p (U t-(s-t) • V) V)
        (-(H V V)) t := by simpa only [Function.comp_def,mul_one] using Hcomp
    convert hshift using 1
    funext s
    change contactResidual p (U s) V = contactResidual p (U t-(s-t) • V) V
    congr 1
    dsimp [U]
    rw [sub_smul]
    abel
  have hEq : (fun s => contactResidual p (U s) V) =ᶠ[𝓝 t]
      (fun s : ℝ => apexFootEquation g a b c σ (0,s)) := by
    filter_upwards [hUs] with s hs
    exact (contactResidual_sub_quadratic B hB (hP hs) (hP hV)).trans
      (apexFootEquation_zero g a b c σ s (hAd hs) (hAd hV)).symm
  have hσ := apexFootEquation_smooth g hhom hsmooth a b c σ hab ht hc
  have hpath : HasDerivAt (fun s : ℝ => ((0 : ℝ),s)) (0,1) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  have hD := (hσ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hpath
  have he := hD.unique (hlin.congr_of_eventuallyEq (hEq.mono fun _ he => he.symm))
  rwa [he,neg_ne_zero]

/-- At the two selected flat contacts, the actual apex-to-base equation
has one and only one root in each of two fixed disjoint open intervals,
uniformly for all sufficiently small positive scales. -/
theorem two_actual_apex_feet {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) {a b c : Coord3} (hab : b ≠ a)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) (ht : t₁ ≠ t₂)
    (hc₁ : c ≠ a+t₁ • (b-a)) (hc₂ : c ≠ a+t₂ • (b-a))
    (h₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+t₁ • (b-a))) (b-a))
    (h₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+t₂ • (b-a))) (b-a)) :
    ∃ l₁ u₁ l₂ u₂ : ℝ, l₁ < t₁ ∧ t₁ < u₁ ∧ l₂ < t₂ ∧ t₂ < u₂ ∧
      Icc l₁ u₁ ⊆ Ioo 0 1 ∧ Icc l₂ u₂ ⊆ Ioo 0 1 ∧ Disjoint (Icc l₁ u₁) (Icc l₂ u₂) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∃! s, s ∈ Ioo l₁ u₁ ∧ apexFootEquation g a b c 1 (r,s) = 0) ∧
        (∃! s, s ∈ Ioo l₂ u₂ ∧ apexFootEquation g a b c (-1) (r,s) = 0) := by
  obtain ⟨hz₁,hd₁⟩ := apexFootEquation_simple g hhom hsmooth a b c 1 hab ht₁ hc₁ h₁
  obtain ⟨hz₂,hd₂⟩ := apexFootEquation_simple g hhom hsmooth a b c (-1) hab ht₂ hc₂ h₂
  have hc := apexFootEquation_smooth g hhom hsmooth a b c
  exact two_signed_roots_persist ht₁ ht₂ ht
    ((hc 1 hab ht₁ hc₁).of_le (WithTop.coe_le_coe.mpr le_top)) hz₁ hd₁
    ((hc (-1) hab ht₂ hc₂).of_le (WithTop.coe_le_coe.mpr le_top)) hz₂ hd₂

end
end KKM.SprayScaledEndpoints

#print axioms KKM.SprayScaledEndpoints.scaledEndpoint_smooth
#print axioms KKM.SprayScaledEndpoints.scaledLog_smooth
#print axioms KKM.SprayScaledEndpoints.scaledBase_actual
#print axioms KKM.SprayScaledEndpoints.scaledBase_smooth
#print axioms KKM.SprayScaledEndpoints.apexFootEquation_eq_residual
#print axioms KKM.SprayScaledEndpoints.two_actual_apex_feet
