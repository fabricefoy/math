import SprayZeroJacobiHull
import FlatBundleTrivialization

/-! Exact chord calculations for the triangular spray with both normal profiles. -/

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology

namespace KKM.SprayTwoComponentControl

open CoupledQuarticSpray ShortGeodesicChart SixthHarmonicContact GaussLemma
open private cutoff cut_ratio_smooth speedSq_scale from SixthHarmonicContact
open private phaseProjection controlProfile from SprayQuadraticNonattainment
open private ev from CoupledQuarticCurvature

noncomputable section

private abbrev Time := Icc (0 : ℝ) 1

private def quarticEven (u : ℝ × ℝ) : ℝ := u.1^2*u.2^2/(u.1^2+u.2^2)

private def normalLift : (ℝ × ℝ) →L[ℝ] Point :=
  ContinuousLinearMap.pi ![0,0,ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ]

def normalProfile (v : Point) : Point :=
  normalLift (controlProfile (v 0,v 1),quarticEven (v 0,v 1))

/-- The position-independent acceleration with two independent normal profiles. -/
def acceleration (z : Phase) : Point :=
  (-2 * cutoff z.2) • normalProfile z.2

@[simp] private theorem normal_zero (v : Point) : normalProfile v 0 = 0 := rfl
@[simp] private theorem normal_one (v : Point) : normalProfile v 1 = 0 := rfl

private theorem normal_scale (v : Point) (k : ℝ) : normalProfile (k • v) = k^2 • normalProfile v := by
  by_cases hk : k = 0
  · subst k
    ext i
    fin_cases i <;> norm_num [normalProfile,normalLift,controlProfile,quarticEven]
  have he : (k*v 0)^2+(k*v 1)^2 = k^2*((v 0)^2+(v 1)^2) := by ring
  have h₁ : controlProfile (k*v 0,k*v 1) = k^2*controlProfile (v 0,v 1) := by
    unfold controlProfile
    dsimp only
    rw [he,show (k*v 0)*(k*v 1)^3 = k^2*(k^2*(v 0*(v 1)^3)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hk),mul_div_assoc]
  have h₂ : quarticEven (k*v 0,k*v 1) = k^2*quarticEven (v 0,v 1) := by
    unfold quarticEven
    dsimp only
    rw [he,show (k*v 0)^2*(k*v 1)^2 = k^2*(k^2*((v 0)^2*(v 1)^2)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hk),mul_div_assoc]
  simp only [normalProfile,Pi.smul_apply,smul_eq_mul,h₁,h₂]
  change normalLift (k^2*controlProfile (v 0,v 1),k^2*quarticEven (v 0,v 1)) = _
  change normalLift ((k^2 : ℝ) • (controlProfile (v 0,v 1),quarticEven (v 0,v 1))) = _
  rw [map_smul]

theorem acceleration_homogeneous (p v : Point) (k : ℝ) :
    acceleration (p,k • v) = k^2 • acceleration (p,v) := by
  by_cases hk : k = 0
  · subst k
    simp [acceleration,normalProfile,controlProfile,quarticEven]
  have hh : horizontalSq (k • v) = k^2*horizontalSq v := by
    simp only [horizontalSq,Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
  have hc : cutoff (k • v) = cutoff v := by
    unfold cutoff
    rw [speedSq_scale,hh,mul_div_mul_left _ _ (pow_ne_zero _ hk)]
  simp only [acceleration,Prod.snd,hc,normal_scale,smul_smul,mul_comm]

private theorem normal_smooth {v : Point} (hv : horizontalSq v ≠ 0) :
    ContDiffAt ℝ ∞ normalProfile v := by
  have h (i : Fin 4) : ContDiffAt ℝ ∞ (fun v : Point => v i) v :=
    (contDiff_apply ℝ ℝ i).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun v : Point => horizontalSq v) v :=
    ((h 0).pow 2).add ((h 1).pow 2)
  exact normalLift.contDiff.contDiffAt.comp v
    ((((h 0).mul ((h 1).pow 3)).div hd hv).prodMk
      ((((h 0).pow 2).mul ((h 1).pow 2)).div hd hv))

theorem acceleration_smooth {z : Phase} (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ acceleration z := by
  by_cases hh : horizontalSq z.2 = 0
  · have hc : ContinuousAt (fun w : Phase => 4*(horizontalSq w.2/speedSq w.2)-1) z :=
      (cut_ratio_smooth hz).continuousAt.comp (x := z) continuous_snd.continuousAt
    have he : ∀ᶠ w : Phase in 𝓝 z, 4*(horizontalSq w.2/speedSq w.2)-1 ≤ 0 :=
      hc.tendsto (Iic_mem_nhds (show 4*(horizontalSq z.2/speedSq z.2)-1 < 0 by simp [hh]))
    apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
    exact he.mono fun w hw => by simp [acceleration,cutoff,Real.smoothTransition.zero_of_nonpos hw]
  · have hc : ContDiffAt ℝ ∞ (fun w : Phase => cutoff w.2) z :=
      (Real.smoothTransition.contDiffAt.comp _ (cut_ratio_smooth hz)).comp z contDiffAt_snd
    exact (contDiffAt_const.mul hc).smul ((normal_smooth hh).comp z contDiffAt_snd)

private theorem smooth_two (v : Point) (hv : v ≠ 0) : ContDiffAt ℝ 2 acceleration (0,v) :=
  (acceleration_smooth hv).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

theorem exists_short_chart : Nonempty (ShortExponential acceleration 0) :=
  SprayQuadraticLocalization.short_exponential acceleration_homogeneous smooth_two

/-- The parabolic path for endpoints p and q and constant acceleration -2K. -/
def parabolic (p q K : Point) (t : ℝ) : Phase :=
  (p+t • (q-p)+(t*(1-t)) • K,q-p+(1-2*t) • K)

private theorem parabolic_deriv (p q K : Point) (t : ℝ) :
    HasDerivAt (parabolic p q K) ((parabolic p q K t).2,(-2 : ℝ) • K) t := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have h := (((ht.smul_const (q-p)).const_add p).add
      ((ht.mul (ht.const_sub 1)).smul_const K)).prodMk
    ((((ht.const_mul 2).const_sub 1).smul_const K).const_add (q-p))
  convert h using 1
  simp only [parabolic,one_smul,one_mul,mul_neg,mul_one]
  congr 1
  ring_nf

private theorem parabolic_horizontal {p q K : Point} (h₀ : K 0 = 0) (h₁ : K 1 = 0) (t : ℝ) :
    normalProfile (parabolic p q K t).2 = normalProfile (q-p) := by
  simp [normalProfile,parabolic,h₀,h₁]

/-- The parabolic candidate satisfies the actual phase equation wherever its
cutoff remains at the chosen constant. This includes both plateau values. -/
theorem parabolic_solves (p q : Point) (c : ℝ)
    (h : ∀ t ∈ Time, cutoff (parabolic p q (c • normalProfile (q-p)) t).2 = c) :
    ∀ t ∈ Time,
      HasDerivWithinAt (parabolic p q (c • normalProfile (q-p)))
        (spray acceleration (parabolic p q (c • normalProfile (q-p)) t)) Time t := by
  intro t ht
  have hh := parabolic_horizontal (p := p) (q := q) (K := c • normalProfile (q-p))
    (by simp) (by simp) t
  simpa only [spray,acceleration,h t ht,hh,smul_smul] using
    (parabolic_deriv p q (c • normalProfile (q-p)) t).hasDerivWithinAt (s := Time)

/-- A small candidate held in either cutoff plateau is the selected short
chord, including when velocities are very close to the vertical plane. -/
theorem parabolic_selected (g : ShortExponential acceleration 0) :
    ∃ δ > (0 : ℝ), ∀ (p q : Point) (c : ℝ),
      (∀ t ∈ Time, ‖parabolic p q (c • normalProfile (q-p)) t‖ < δ) →
      (∀ t ∈ Time, cutoff (parabolic p q (c • normalProfile (q-p)) t).2 = c) →
      (p,q) ∈ g.segmentDomain ∧ ∀ t ∈ Time,
        g.segment (p,q) t = (parabolic p q (c • normalProfile (q-p)) t).1 := by
  obtain ⟨R,hR,_,hD,_,_,hDer,hLip⟩ := homogeneous_c11 acceleration_homogeneous smooth_two
  let S : Set Phase := ball 0 R
  have hS : S ∈ 𝓝 (0 : Phase) := ball_mem_nhds _ hR
  obtain ⟨_,hLS,_⟩ := phase_lipschitz_of_c11 hD hDer hLip
  have hstay := shortExponential_phase_stays_near g hS
  have hn : {z : Phase | z ∈ g.source ∧ z ∈ g.endpointChart.source ∧
        (∀ t ∈ Time, g.path z t ∈ S) ∧ z ∈ g.segmentDomain} ∈ 𝓝 (0 : Phase) := by
    exact inter_mem (g.source_open.mem_nhds g.rest_mem)
      (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (inter_mem hstay (g.segmentDomain_open.mem_nhds g.segmentDomain_base)))
  obtain ⟨ε,hε,hd⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε R,lt_min hε hR,?_⟩
  intro p q c hSmall hCut
  let Y := parabolic p q (c • normalProfile (q-p))
  let z := Y 0
  have hzero : (0 : ℝ) ∈ Time := by norm_num
  have hone : (1 : ℝ) ∈ Time := by norm_num
  have H := hd (mem_ball_zero_iff.mpr ((hSmall 0 hzero).trans_le (min_le_left _ _)))
  have H' : z ∈ g.source ∧ z ∈ g.endpointChart.source ∧
      (∀ t ∈ Time, g.path z t ∈ S) := ⟨H.1,H.2.1,H.2.2.1⟩
  have hi (t : ℝ) (ht : t ∈ Time) : HasDerivWithinAt Y (spray acceleration (Y t)) Time t :=
    parabolic_solves p q c hCut t ht
  have hg (t : ℝ) (ht : t ∈ Time) := g.follows z H'.1 t ht
  have he : EqOn (g.path z) Y Time :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => spray acceleration) (s := fun _ => S)
      (fun _ _ => hLS)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => H'.2.2 t (Ico_subset_Icc_self ht))
      (fun t ht => (hi t ht).continuousWithinAt)
      (fun t ht => (hi t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => mem_ball_zero_iff.mpr
        ((hSmall t (Ico_subset_Icc_self ht)).trans_le (min_le_right _ _)))
      (g.initial z H'.1)
  have hz₀ : z.1 = p := by simp [z,Y,parabolic]
  have hz₁ : (Y 1).1 = q := by simp [Y,parabolic]
  have hPair : g.endpointChart z = (p,q) := by
    rw [g.endpointChart_apply,hz₀]
    exact Prod.ext rfl ((congrArg Prod.fst (he hone)).trans hz₁)
  have hInv : g.endpointChart.symm (p,q) = z := by rw [← hPair,g.endpointChart.left_inv H'.2.1]
  have hp : ‖p‖ < ε := by
    rw [← hz₀]
    exact (norm_fst_le z).trans_lt ((hSmall 0 hzero).trans_le (min_le_left _ _))
  have hq : ‖q‖ < ε := by
    rw [← hz₁]
    exact (norm_fst_le (Y 1)).trans_lt ((hSmall 1 hone).trans_le (min_le_left _ _))
  have hab : (p,q) ∈ g.segmentDomain :=
    (hd (mem_ball_zero_iff.mpr (max_lt hp hq))).2.2.2
  exact ⟨hab,fun t ht => by
    change (g.path (g.endpointChart.symm (p,q)) t).1 = (Y t).1
    rw [hInv]
    exact congrArg Prod.fst (he ht)⟩

/-- The two normal profiles stay independent after adding quadratic forms. -/
theorem independent_modulo_quadratics (a b c d e : ℝ)
    (h : ∀ t : ℝ, a*(t^3/(1+t^2))+b*(t^2/(1+t^2)) = c+d*t+e*t^2) :
    a = 0 ∧ b = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have hm₁ := h (-1)
  have h₂ := h 2
  have hm₂ := h (-2)
  norm_num at h₀ h₁ hm₁ h₂ hm₂
  constructor <;> linarith

open private path_eq_of_const_deriv from FlatBundleTrivialization

private theorem horizontal_velocity (g : ShortExponential acceleration 0)
    {p q : Point} (hab : (p,q) ∈ g.segmentDomain) (j : Fin 4)
    (hj : j = 0 ∨ j = 1) {t : ℝ} (ht : t ∈ Time) :
    (g.path (g.endpointChart.symm (p,q)) t).2 j = (q-p) j := by
  let z := g.endpointChart.symm (p,q)
  let X (t : ℝ) := (g.path z t).1 j
  let V (t : ℝ) := (g.path z t).2 j
  have hv (s : ℝ) (hs : s ∈ Time) : HasDerivWithinAt V 0 Time s := by
    have H := (ev j).hasFDerivAt.comp_hasDerivWithinAt s (g.follows z hab.1.2 s hs).snd
    rcases hj with rfl|rfl <;> simpa [V,ev,acceleration,spray] using H
  have he (s : ℝ) (hs : s ∈ Time) : V s = V 0 := by
    simpa using path_eq_of_const_deriv hv hs
  have hx (s : ℝ) (hs : s ∈ Time) : HasDerivWithinAt X (V 0) Time s := by
    rw [← he s hs]
    exact (ev j).hasFDerivAt.comp_hasDerivWithinAt s (g.follows z hab.1.2 s hs).fst
  have h1 := path_eq_of_const_deriv hx (show (1 : ℝ) ∈ Time by norm_num)
  have h0X : X 0 = p j := congrFun (g.segment_zero hab) j
  have h1X : X 1 = q j := congrFun (g.segment_one hab) j
  rw [h0X,h1X,one_smul] at h1
  rw [show (g.path z t).2 j = V t from rfl,he t ht]
  change V 0 = q j-p j
  linarith

/-- The cutoff attenuates the nonnegative fourth-coordinate bend on every
actual chord. The comparison includes coincident horizontal endpoints. -/
theorem fourth_between (g : ShortExponential acceleration 0)
    {p q : Point} (hab : (p,q) ∈ g.segmentDomain) {t : ℝ} (ht : t ∈ Time) :
    (1-t)*p 3+t*q 3 ≤ g.segment (p,q) t 3 ∧
    g.segment (p,q) t 3 ≤ (1-t)*p 3+t*q 3+t*(1-t)*normalProfile (q-p) 3 := by
  let z := g.endpointChart.symm (p,q)
  let X (s : ℝ) := (g.path z s).1 3
  let V (s : ℝ) := (g.path z s).2 3
  let k := normalProfile (q-p) 3
  let C (s : ℝ) := cutoff (g.path z s).2
  have hk : 0 ≤ k := by
    change 0 ≤ quarticEven ((q-p) 0,(q-p) 1)
    unfold quarticEven
    positivity
  have hc₀ (s : ℝ) : 0 ≤ C s := Real.smoothTransition.nonneg _
  have hc₁ (s : ℝ) : C s ≤ 1 := Real.smoothTransition.le_one _
  have hx (s : ℝ) (hs : s ∈ Time) : HasDerivWithinAt X (V s) Time s :=
    (ev 3).hasFDerivAt.comp_hasDerivWithinAt s (g.follows z hab.1.2 s hs).fst
  have hv (s : ℝ) (hs : s ∈ Time) : HasDerivWithinAt V (-2*C s*k) Time s := by
    have H := (ev 3).hasFDerivAt.comp_hasDerivWithinAt s (g.follows z hab.1.2 s hs).snd
    have h₀ := horizontal_velocity g hab 0 (Or.inl rfl) hs
    have h₁ := horizontal_velocity g hab 1 (Or.inr rfl) hs
    change (g.path z s).2 0 = (q-p) 0 at h₀
    change (g.path z s).2 1 = (q-p) 1 at h₁
    simpa [V,ev,acceleration,spray,C,k,normalProfile,h₀,h₁] using H
  have h0 : X 0 = p 3 := congrFun (g.segment_zero hab) 3
  have h1 : X 1 = q 3 := congrFun (g.segment_one hab) 3
  have hLower := KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
    (fun s hs => (hx s hs).neg) (fun s hs => (hv s hs).neg)
    (fun s _ => by nlinarith [mul_nonneg (hc₀ s) hk])
  let P (s : ℝ) := s*(1-s)*k
  let P' (s : ℝ) := (1-2*s)*k
  have hP (s : ℝ) : HasDerivAt P (P' s) s := by
    have hi : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
    convert ((hi.mul (hi.const_sub 1)).mul_const k) using 1
    dsimp [P']
    ring
  have hP' (s : ℝ) : HasDerivAt P' (-2*k) s := by
    have hi : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
    simpa [P'] using ((hi.const_mul 2).const_sub 1).mul_const k
  have hUpper := KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
    (fun s hs => (hx s hs).sub (hP s).hasDerivWithinAt)
    (fun s hs => (hv s hs).sub (hP' s).hasDerivWithinAt)
    (fun s _ => by nlinarith [mul_nonneg (sub_nonneg.mpr (hc₁ s)) hk])
  have ht0 : (0 : ℝ) ∈ Time := by norm_num
  have ht1 : (1 : ℝ) ∈ Time := by norm_num
  have L := hLower.2 ht0 ht1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have U := hUpper.2 ht0 ht1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,h0,h1,P,sub_self,zero_mul,sub_zero] at L U
  change (1-t)*p 3+t*q 3 ≤ X t ∧ X t ≤ (1-t)*p 3+t*q 3+t*(1-t)*k
  exact ⟨by linarith,by linarith⟩

theorem cutoff_zero_of_small_horizontal (v : Point) (h : 4*horizontalSq v ≤ speedSq v) :
    cutoff v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  by_cases hv : v = 0
  · simp [hv,horizontalSq,speedSq]
  · have h' := (div_le_one (speedSq_pos hv)).mpr h
    rw [mul_div_assoc] at h'
    linarith

/-- The unit-scale fan calculations, in coordinates where the cutoff
is suppressed for the algebraic comparison. -/
theorem two_fan_values :
    let B : Point := ![1,0,0,0]
    let C : Point := ![0,1,0,0]
    let D := (parabolic B C (normalProfile (C-B)) (1/2)).1
    let P := (parabolic 0 D (normalProfile D) (2/3)).1
    let E : Point := ![0,1/2,0,0]
    let Q := (parabolic B E (normalProfile (E-B)) (2/3)).1
    P = ![1/3,1/3,-1/18,1/9] ∧ Q = ![1/3,1/3,-1/45,2/45] := by
  dsimp only
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [parabolic,normalProfile,normalLift,controlProfile,quarticEven,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply]

#print axioms exists_short_chart
#print axioms acceleration_smooth
#print axioms parabolic_selected
#print axioms independent_modulo_quadratics
#print axioms fourth_between
#print axioms cutoff_zero_of_small_horizontal
#print axioms two_fan_values

end

end KKM.SprayTwoComponentControl
