import FinslerEnergyComparison
import EinsteinRankOneDescent
import AffineHullTrapping

/-! Short Finsler geodesics and uniqueness of their minimizing images. -/

open Filter Set Metric ContinuousLinearMap MeasureTheory
open scoped Topology ContDiff NNReal

namespace KKM.FinslerShortMinimization

open KKM.FinslerEnergyComparison KKM.FinslerAction KKM.ShortGeodesicChart
open KKM.QuarticFinslerThickness (Time t₀ t₁ time time_eq)
open KKM.CoupledQuarticSpray KKM.AffineHullTrapping KKM.GaussLemma KKM.AffineSubchord
open intervalIntegral
open private HasAffine nonzero_velocity from EinsteinRankOneDescent

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev I := Icc (0 : ℝ) 1

/-- The coordinate acceleration of the Euler–Lagrange equation of the
half squared norm. The equation at nonzero velocity determines it uniquely. -/
structure EnergySpray (L : Energy E) (U : Set E) (A : E × E → E) : Prop where
  homogeneous : ∀ x v (s : ℝ), A (x,s • v) = s^2 • A (x,v)
  smooth : ∀ x ∈ U, ∀ v ≠ (0 : E), ContDiffAt ℝ ∞ A (x,v)
  equation : ∀ x ∈ U, ∀ v ≠ (0 : E), ∀ k, H L x v (v,A (x,v)) (0,k) = D L x v (k,0)

omit [CompleteSpace E] in
private theorem euler_energy {L : Energy E} {U : Set E} (F : FinslerEnergy L U)
    {x v : E} (hx : x ∈ U) (hv : v ≠ 0) : D L x v (0,v) = 2 * L x v := by
  have h₁ : HasDerivAt (fun s : ℝ => L x (s • v)) (D L x v (0,v)) 1 := by
    have h₂ : HasDerivAt (fun s : ℝ => (x,s • v)) (0,v) 1 :=
      by simpa only [one_smul] using (hasDerivAt_const (1 : ℝ) x).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const v)
    have h := ((F.smooth x hx v hv).differentiableAt (by simp)).hasFDerivAt
    have h₃ : HasFDerivAt (onPhase L) (D L x v) (x,(1 : ℝ) • v) := by simpa only [one_smul] using h
    exact h₃.comp_hasDerivAt 1 h₂
  have h₂ : HasDerivAt (fun s : ℝ => L x (s • v)) (2 * L x v) 1 := by
    simp_rw [F.homogeneous]
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (L x v)
  exact h₁.unique h₂

omit [CompleteSpace E] in
private theorem work_deriv {L : Energy E} {U : Set E} {A : E × E → E}
    (F : FinslerEnergy L U) (S : EnergySpray L U A)
    {X V W : ℝ → E} {t : ℝ} {j : E}
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (A (X t,V t)) t)
    (hW : HasDerivAt W j t) (hx : X t ∈ U) (hv : V t ≠ 0) :
    HasDerivAt (fun s => D L (X s) (V s) (0,W s)) (D L (X t) (V t) (W t,j)) t := by
  have hD := ((F.smooth _ hx _ hv).fderiv_right
    (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt le_rfl
  have hd := hD.hasFDerivAt.comp_hasDerivAt t (hX.prodMk hV)
  have hw := (hasDerivAt_const t (0 : E)).prodMk hW
  have result := hd.clm_apply hw
  change HasDerivAt (fun s => D L (X s) (V s) (0,W s))
    (H L (X t) (V t) (V t,A (X t,V t)) (0,W t) + D L (X t) (V t) (0,j)) t at result
  rw [S.equation _ hx _ hv, ← map_add] at result
  simpa using result

omit [CompleteSpace E] in
private theorem path_energy_cont {L : Energy E} {U : Set E} (F : FinslerEnergy L U)
    {u v : E} (c : Curve u v) :
    Continuous (fun t => L (c.position (time t)) (c.velocity (time t))) :=
  F.continuous.comp ((continuous_extend c.position).prodMk (continuous_extend c.velocity))

omit [CompleteSpace E] in
private theorem constant_energy {L : Energy E} {U : Set E} {A : E × E → E}
    (F : FinslerEnergy L U) (S : EnergySpray L U A) {u v : E} (c : Curve u v)
    (hc : range c.position ⊆ U) (hv : ∀ t, c.velocity t ≠ 0)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (c.velocity ∘ time) (A (c.position (time t),c.velocity (time t))) t) :
    ∀ t ∈ I, L (c.position (time t)) (c.velocity (time t)) = L u (c.velocity t₀) := by
  let X := c.position ∘ time
  let V := c.velocity ∘ time
  let f (t : ℝ) := L (X t) (V t)
  have hdf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hx := (c.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hSL : HasFDerivAt (onPhase L) (D L (X t) (V t)) (X t,V t) :=
      ((F.smooth _ (hc (mem_range_self (time t))) _ (hv (time t))).differentiableAt (by simp)).hasFDerivAt
    have h₁ : HasDerivAt f (D L (X t) (V t) (V t,A (X t,V t))) t :=
      show HasDerivAt (onPhase L ∘ fun s => (X s,V s)) _ t from
        hSL.comp_hasDerivAt t (hx.prodMk (hV t ht))
    have h₂ := work_deriv F S (X := X) (V := V) (W := V) hx (hV t ht) (hV t ht)
      (hc (mem_range_self (time t))) (hv (time t))
    have he : (fun s => 2 * f s) = fun s => D L (X s) (V s) (0,V s) :=
      funext fun s => (euler_energy F (hc (mem_range_self _)) (hv _)).symm
    rw [← he] at h₂
    have heq := (h₁.const_mul 2).unique h₂
    change 2 * D L (X t) (V t) (V t,A (X t,V t)) = D L (X t) (V t) (V t,A (X t,V t)) at heq
    have heq' : D L (X t) (V t) (V t,A (X t,V t)) = 0 := by linarith
    rwa [heq'] at h₁
  intro t ht
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := t)
    (path_energy_cont F c).continuousOn (f := f) (f' := fun _ => 0) (by
      intro s hs
      rw [min_eq_left ht.1,max_eq_right ht.1] at hs
      exact (hdf s ⟨hs.1,hs.2.trans_le ht.2⟩).hasDerivWithinAt)
    (continuous_const.intervalIntegrable (0 : ℝ) t)
  rw [intervalIntegral.integral_zero] at H
  change f t = L u (c.velocity t₀)
  rw [sub_eq_zero.mp H.symm]
  simp only [f,X,V,Function.comp_apply,show time 0 = t₀ from time_eq t₀.2,c.start]

omit [CompleteSpace E] in
private theorem work_integral_zero {L : Energy E} {U : Set E} {A : E × E → E}
    (F : FinslerEnergy L U) (S : EnergySpray L U A) {u v : E} (c d : Curve u v)
    (hc : range c.position ⊆ U) (hv : ∀ t, c.velocity t ≠ 0)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (c.velocity ∘ time) (A (c.position (time t),c.velocity (time t))) t) :
    let W t := D L (c.position (time t)) (c.velocity (time t))
      ((d.position-c.position) (time t),(d.velocity-c.velocity) (time t))
    Continuous W ∧ (∫ t in (0 : ℝ)..1, W t) = 0 := by
  dsimp only
  let X := c.position ∘ time
  let V := c.velocity ∘ time
  let P := (d.position-c.position) ∘ time
  let Q := (d.velocity-c.velocity) ∘ time
  let B (t : ℝ) := D L (X t) (V t) (0,P t)
  let W (t : ℝ) := D L (X t) (V t) (P t,Q t)
  have hD : Continuous fun t => D L (X t) (V t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((F.smooth _ (hc (mem_range_self _)) _ (hv _)).fderiv_right
      (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.comp (x := t)
        (((continuous_extend c.position).prodMk (continuous_extend c.velocity)).continuousAt)
  have hP := continuous_extend (d.position-c.position)
  have hQ := continuous_extend (d.velocity-c.velocity)
  have hB : Continuous B := hD.clm_apply (continuous_const.prodMk hP)
  have hW : Continuous W := hD.clm_apply (hP.prodMk hQ)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt B (W t) t := by
    have hc' := (c.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hd' := (d.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact work_deriv F S hc' (hV t ht) (hd'.sub hc') (hc (mem_range_self _)) (hv _)
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := 1)
    hB.continuousOn (fun t ht => (hd t (by simpa using ht)).hasDerivWithinAt)
    (hW.intervalIntegrable _ _)
  have h₀ : P 0 = 0 := by simp [P,show time 0 = t₀ from time_eq t₀.2,c.start,d.start]
  have h₁ : P 1 = 0 := by simp [P,show time 1 = t₁ from time_eq t₁.2,c.finish,d.finish]
  exact ⟨hW,by simpa [B,h₀,h₁] using H⟩

private def actionWork (L : Energy E) {u v : E} (c d : Curve u v) (t : ℝ) : ℝ :=
  D L (c.position (time t)) (c.velocity (time t))
    ((d.position-c.position) (time t),(d.velocity-c.velocity) (time t))

private theorem action_gap {L : Energy E} {U : Set E} 
    (F : FinslerEnergy L U) {p : E} {r m C η : ℝ}
    (hU : ball p r ⊆ U) (bounds : EnergyBounds L (ball p r) m C)
    (hm : 0 < m) (hC : 0 ≤ C) (hη₁ : C*η ≤ m/8) (hη₂ : C*η^2/2 ≤ m/8)
    {u v : E} (c d : Curve u v) (hc : range c.position ⊆ ball p r)
    (hd : range d.position ⊆ ball p r) (hs : ∀ t, ‖c.velocity t‖ ≤ η)
    (hW : Continuous (actionWork L c d) ∧ (∫ t in (0 : ℝ)..1, actionWork L c d t) = 0) :
    (m/4) * (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2) ≤ d.action L-c.action L := by
  let Δ := d.velocity-c.velocity
  let f (t : ℝ) := ‖Δ (time t)‖
  let M := ∫ t in (0 : ℝ)..1, f t
  let W (t : ℝ) := D L (c.position (time t)) (c.velocity (time t))
    ((d.position-c.position) (time t),(d.velocity-c.velocity) (time t))
  have hf : Continuous f := (continuous_extend Δ).norm
  have hM : 0 ≤ M := integral_nonneg_of_forall zero_le_one fun _ => norm_nonneg _
  have hpos (t : Time) : ‖(d.position-c.position) t‖ ≤ M := by
    have H := primitive_eq_sub (X := d.position-c.position) (V := Δ) (fun s hs =>
      (d.deriv s hs).sub (c.deriv s hs)) t
    simp only [ContinuousMap.sub_apply,c.start,d.start,sub_self,sub_zero] at H
    change ‖d.position t-c.position t‖ ≤ M
    rw [← H]
    exact (intervalIntegral.norm_integral_le_integral_norm (μ := volume) t.2.1).trans
      (integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun s => norm_nonneg (Δ (time s))) (hf.intervalIntegrable _ _))
  let δ := m/8
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hpoint (t : ℝ) : (m/2)*f t^2 - (δ*M)*f t - δ*M^2 ≤
      L (d.position (time t)) (d.velocity (time t))-
        L (c.position (time t)) (c.velocity (time t))-W t := by
    have H := phase_taylor F hU bounds (hc (mem_range_self (time t))) (hd (mem_range_self (time t))) hC
      (v := c.velocity (time t)) (w := d.velocity (time t))
    have hn := norm_nonneg (c.velocity (time t))
    have hp := hpos (time t)
    have hn' := norm_nonneg ((d.position-c.position) (time t))
    have h₁ : C * ‖c.velocity (time t)‖ * ‖(d.position-c.position) (time t)‖ * f t ≤ (δ*M)*f t :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        ((mul_le_mul_of_nonneg_left (hs _) hC).trans hη₁) hp hn' hδ) (norm_nonneg _)
    have h₂ : (C * ‖c.velocity (time t)‖^2/2) * ‖(d.position-c.position) (time t)‖^2 ≤ δ*M^2 :=
      mul_le_mul (((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hs _) 2) hC) (by norm_num))).trans hη₂)
        (pow_le_pow_left₀ hn' hp 2) (sq_nonneg _) hδ
    simp only [ContinuousMap.sub_apply, f,Δ,W] at h₁ h₂ ⊢
    linarith only [H,h₁,h₂]
  have hi := (hf.pow 2).intervalIntegrable (μ := volume) 0 1
  have hj := hf.intervalIntegrable (μ := volume) 0 1
  have hc' := (path_energy_cont F c).intervalIntegrable (μ := volume) 0 1
  have hd' := (path_energy_cont F d).intervalIntegrable (μ := volume) 0 1
  change Continuous W ∧ (∫ t in (0 : ℝ)..1, W t) = 0 at hW
  have hw := hW.1.intervalIntegrable (μ := volume) 0 1
  have H := intervalIntegral.integral_mono (μ := volume) zero_le_one
    (((hi.const_mul (m/2)).sub (hj.const_mul (δ*M))).sub (continuous_const.intervalIntegrable 0 1))
    ((hd'.sub hc').sub hw) hpoint
  rw [integral_sub ((hi.const_mul (m/2)).sub (hj.const_mul (δ*M))) (continuous_const.intervalIntegrable 0 1),
    integral_sub (hi.const_mul (m/2)) (hj.const_mul (δ*M)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul, integral_sub (hd'.sub hc') hw,
    integral_sub hd' hc',hW.2,sub_zero] at H
  change (m/2)*(∫ t in (0 : ℝ)..1, f t^2) - (δ*M)*M - δ*M^2 ≤ d.action L - c.action L at H
  have hmean : M^2 ≤ ∫ t in (0 : ℝ)..1, f t^2 := square_mean_le f hf
  have he := mul_le_mul_of_nonneg_left hmean (show 0 ≤ m/4 by positivity)
  change m/4*(∫ t in (0 : ℝ)..1, f t^2) ≤ _
  dsimp only [δ] at H
  nlinarith only [H,he]

omit [CompleteSpace E] in
private theorem AC_length_scale {L : Energy E} {u v : E} (c : ACCurve u v) {k : ℝ}
    (hk : 0 ≤ k) :
    c.length (fun x v => k * L x v) = Real.sqrt k * c.length L := by
  unfold ACCurve.length
  simp_rw [show ∀ a : ℝ, 2*(k*a) = k*(2*a) by intro; ring,Real.sqrt_mul hk]
  rw [intervalIntegral.integral_const_mul]

private theorem length_unique_of_gap [ProperSpace E] {L : Energy E} {U : Set E} {p : E}
    (F : FinslerEnergy L U) {r m : ℝ} (hm : 0 < m) {u v : E} (c : Curve u v)
    (hc : range c.position ⊆ ball p r)
    (hP : ∀ x ∈ ball p r, ∀ v, 0 ≤ L x v)
    (hK : ∀ t ∈ I, L (c.position (time t)) (c.velocity (time t)) = L u (c.velocity t₀))
    (hg : ∀ d : Curve u v, range d.position ⊆ ball p r →
      m/4 * (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2) ≤ d.action L-c.action L)
    (d : ACCurve u v) (hd : range d.position ⊆ ball p r) :
    c.toAC.length L ≤ d.length L ∧
      (c.toAC.length L = d.length L → range c.position = range d.position) := by
  let k := (2*m)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  let K : Energy E := fun x v => k * L x v
  have hC : Continuous (onPhase K) := continuous_const.mul F.continuous
  have hH (x v : E) (s : ℝ) : K x (s • v) = s^2 * K x v := by
    simp only [K,F.homogeneous]
    ring
  have hA (e : Curve u v) : e.action K = k * e.action L := intervalIntegral.integral_const_mul _ _
  have hGap (e : Curve u v) (he : range e.position ⊆ ball p r) :
      (∫ t in (0 : ℝ)..1, ‖(e.velocity-c.velocity) (time t)‖^2)/8 ≤ e.action K-c.action K := by
    rw [hA,hA,← mul_sub]
    have H := mul_le_mul_of_nonneg_left (hg e he) hk.le
    have hkm : k * (m/4) = 1/8 := by dsimp [k]; field_simp; ring
    rw [← mul_assoc,hkm] at H
    linarith
  have hSmooth (e : Curve u v) (he : range e.position ⊆ ball p r) :=
    length_minimizer_with_image_estimate c hC hH
      (fun x hx w => mul_nonneg hk.le (hP x hx w)) hc
      (fun t ht => congrArg (fun a => k*a) (hK t ht)) hGap e he
  have hh := length_minimizer_for_AC_of_image_estimate c hC hH
    (fun e he => ⟨(hSmooth e he).1,(hSmooth e he).2.2⟩) d hd
  have hcAC : c.toAC.length K = c.length K := rfl
  rw [← hcAC] at hh
  have hsc : c.toAC.length K = _ := AC_length_scale c.toAC hk.le
  have hsd : d.length K = _ := AC_length_scale d hk.le
  rw [hsc,hsd] at hh
  exact ⟨le_of_mul_le_mul_left hh.1 (Real.sqrt_pos.2 hk),
    fun he => hh.2 (congrArg (fun a => Real.sqrt k*a) he)⟩

/-- Comparison with all absolutely continuous curves in the coordinate domain. -/
def MinimizingIn (L : Energy E) (U : Set E) {x y : E} (c : ACCurve x y) : Prop :=
  range c.position ⊆ U ∧
    ∀ d : ACCurve x y, range d.position ⊆ U → c.length L ≤ d.length L

private def segmentCurve {A : E × E → E} {p : E} (g : ShortExponential A p)
    {ab : E × E} (h : ab ∈ g.segmentDomain) : Curve ab.1 ab.2 := by
  let z := g.endpointChart.symm ab
  have HP (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 I t :=
    (g.follows z h.1.2 t ht).fst
  have HV (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => (g.path z s).2) (A (g.path z t)) I t :=
    (g.follows z h.1.2 t ht).snd
  let P : C(Time,E) := ⟨fun t => (g.path z t).1,continuousOn_iff_continuous_restrict.mp
    (fun t ht => (HP t ht).continuousWithinAt)⟩
  let V : C(Time,E) := ⟨fun t => (g.path z t).2,continuousOn_iff_continuous_restrict.mp
    (fun t ht => (HV t ht).continuousWithinAt)⟩
  refine ⟨P,V,g.segment_zero h,g.segment_one h,fun t ht => ?_⟩
  have htime : (time t : ℝ) = t := congrArg Subtype.val (time_eq ht)
  change HasDerivWithinAt (fun s => (g.path z (time s)).1) (g.path z (time t)).2 I t
  rw [htime]
  apply (HP t ht).congr
  · intro s hs
    rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
  · rw [htime]

private theorem segment_velocity_deriv {A : E × E → E} {p : E} (g : ShortExponential A p)
    {ab : E × E} (hd : ab ∈ g.segmentDomain) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let c := segmentCurve g hd
    HasDerivAt (c.velocity ∘ time) (A (c.position (time t),c.velocity (time t))) t := by
  let c := segmentCurve g hd
  let z := g.endpointChart.symm ab
  have Hw : HasDerivWithinAt (fun s => (g.path z s).2) (A (g.path z t)) I t :=
    (g.follows z hd.1.2 t (Ioo_subset_Icc_self ht)).snd
  have H := Hw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have heq : (c.velocity ∘ time) =ᶠ[𝓝 t] fun s => (g.path z s).2 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    change (g.path z (time s)).2 = _
    rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
  have ht' : (time t : ℝ) = t := congrArg Subtype.val (time_eq (Ioo_subset_Icc_self ht))
  change HasDerivAt _ (A ((g.path z (time t)).1,(g.path z (time t)).2)) t
  rw [ht',Prod.eta]
  exact H.congr_of_eventuallyEq heq

private theorem segmentCurve_range {A : E × E → E} {p : E} (g : ShortExponential A p)
    {ab : E × E} (h : ab ∈ g.segmentDomain) :
    range (segmentCurve g h).position = g.segment ab '' I := by
  ext x
  exact ⟨fun ⟨t,ht⟩ => ⟨t,t.2,ht⟩,fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

section Short

variable [ProperSpace E] {L : Energy E} {U : Set E} {A : E × E → E}

/-- The slit smoothness and degree-two homogeneity give a short endpoint
chart and phase uniqueness at arbitrary rest states. -/
theorem EnergySpray.short_chart_and_lipschitz (S : EnergySpray L U A) {p : E} (hp : p ∈ U) :
    Nonempty (ShortExponential A p) ∧
    ∃ K : ℝ≥0, ∃ B ∈ 𝓝 (p,(0 : E)), LipschitzOnWith K (spray A) B := by
  let T (z : E × E) := (p+z.1,z.2)
  let T' (z : E × E) := (z.1-p,z.2)
  let B := A ∘ T
  have hquad (x v : E) (s : ℝ) : B (x,s • v) = s^2 • B (x,v) := S.homogeneous _ _ _
  have hs (v : E) (hv : v ≠ 0) : ContDiffAt ℝ 2 B (0,v) := by
    have h : ContDiffAt ℝ 2 A (T (0,v)) := by
      simpa [T] using (S.smooth p hp v hv).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hT : ContDiffAt ℝ 2 T (0,v) := (contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd
    exact h.comp (0,v) hT
  obtain ⟨r,hr,k,hdf,_,hrest,hLipD,hLip⟩ := homogeneous_c11 hquad hs
  let W := ball ((0 : E),(0 : E)) r
  have hW : W ∈ 𝓝 ((0 : E),(0 : E)) := ball_mem_nhds _ hr
  have hAt : HasStrictFDerivAt B (0 : (E × E) →L[ℝ] E) (0,0) := by
    rw [← (hrest 0 (mem_of_mem_nhds hW)).fderiv]
    apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((show ∀ᶠ z in 𝓝 ((0 : E),(0 : E)), z ∈ W from hW).mono
        (fun z hz => (hdf z hz).hasFDerivAt))
    exact (hLipD.continuousOn _ (mem_of_mem_nhds hW)).continuousAt hW
  have hT' : HasStrictFDerivAt T' (ContinuousLinearMap.id ℝ (E × E)) (p,0) := by
    have H := (ContinuousLinearMap.id ℝ (E × E)).hasStrictFDerivAt (x := (p,0))
    simpa [T',Prod.sub_def] using H.sub_const (p,(0 : E))
  have ht : T' (p,0) = (0,0) := by simp [T']
  have he : B ∘ T' = A := funext fun z => by change A (p+(z.1-p),z.2) = A z; simp [Prod.eta]
  have hA : HasStrictFDerivAt A (0 : (E × E) →L[ℝ] E) (p,0) := by
    have H : HasStrictFDerivAt B (0 : (E × E) →L[ℝ] E) (T' (p,0)) := ht ▸ hAt
    have HH : HasStrictFDerivAt (B ∘ T') _ (p,0) := H.comp (p,0) hT'
    simpa only [he,zero_comp] using HH
  have hsT : LipschitzWith 1 T' := by
    apply Isometry.lipschitz
    apply Isometry.of_dist_eq
    intro a b
    simp [T',Prod.dist_eq,dist_eq_norm,Prod.norm_def,sub_sub_sub_cancel_right]
  have hS' : T' ⁻¹' W ∈ 𝓝 (p,(0 : E)) := by
    apply hT'.continuousAt.tendsto
    rwa [ht]
  have hphase : spray B ∘ T' = spray A := funext fun z => by simp [spray,T',B,T,Prod.eta]
  let K := max ‖snd ℝ E E‖₊ k
  have hPB : LipschitzOnWith K (spray B) W :=
    (phase_lipschitz_of_c11 hdf hLipD hLip).2.1
  refine ⟨exists_shortExponential p hA S.homogeneous,K,T' ⁻¹' W,hS',?_⟩
  rw [← hphase]
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  exact (hPB.dist_le_mul (T' z) hz (T' w) hw).trans (mul_le_mul_of_nonneg_left
    (by simpa using hsT.dist_le_mul z w) K.coe_nonneg)

omit [ProperSpace E] in
private theorem diagonal_segment_phase {p : E} {x : E}
    (g : ShortExponential A p) (h : (x,x) ∈ g.segmentDomain)
    (hAff : HasAffine g (g.endpointChart.symm (x,x))) (t : Time) :
    (segmentCurve g h).velocity t = 0 := by
  by_contra hn
  let z := g.endpointChart.symm (x,x)
  have hpos : ∀ s ∈ I, (g.path z s).1 = x := fun s hs => g.segment_constant h hs
  have hz : z.2 = 0 := by
    have H : HasDerivWithinAt (fun s => (g.path z s).1) z.2 I 0 := by
      simpa only [g.initial z h.1.2] using (g.follows z h.1.2 0 (by norm_num)).fst
    have H' := (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) x).congr hpos (hpos 0 (by norm_num))
    exact (H.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (show (0 : ℝ) ∈ I by norm_num))).symm.trans
      (H'.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (show (0 : ℝ) ∈ I by norm_num)))
  have hz0 : z = (x,0) := Prod.ext (g.inverse_initial_position h.1.1) hz
  change (g.path z t).2 ≠ 0 at hn
  rw [hz0,g.stationary x (hz0 ▸ hAff.1) t t.property] at hn
  exact hn rfl

/-- On one comparison ball, every sufficiently short selected segment minimizes
length among all absolutely continuous competitors. Equality fixes its image. -/
theorem eventually_unique_minimizing_in_ball (hU : IsOpen U) (F : FinslerEnergy L U)
    (S : EnergySpray L U A) {p : E} (hp : p ∈ U) (g : ShortExponential A p) :
    ∃ r > 0, ball p r ⊆ U ∧ ∃ m > 0, (∀ x ∈ ball p r, ∀ v, m*‖v‖^2/2 ≤ L x v) ∧
      (∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
        ∃ c : ACCurve ab.1 ab.2, MinimizingIn L (ball p r) c ∧
          range c.position = g.segment ab '' I ∧
          (∀ d : ACCurve ab.1 ab.2, MinimizingIn L (ball p r) d →
            range d.position = range c.position)) ∧
      (∀ ε > 0, ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
        ∃ d : ACCurve ab.1 ab.2, MinimizingIn L (ball p r) d ∧
          range d.position = g.segment ab '' I ∧ d.length L < ε) := by
  obtain ⟨r,hr,m,hm,C,hC,hsub,B⟩ := exists_energyBounds hU F hp
  let η := min 1 (m/(8*(C+1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hm (by positivity))
  have hη₀ : η ≤ 1 := min_le_left _ _
  have hη₁ : C*η ≤ m/8 := by
    have h := (le_div_iff₀ (show 0 < 8*(C+1) by positivity)).mp (min_le_right 1 (m/(8*(C+1))))
    nlinarith only [h,hη.le]
  have hη₂ : C*η^2/2 ≤ m/8 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη₀ hη.le) hC.le
    nlinarith only [h,hη₁,hm.le]
  have hcoer (x : E) (hx : x ∈ ball p r) (v : E) := energy_coercive F hsub B hx hC.le v
  have hnon (x : E) (hx : x ∈ ball p r) (v : E) : 0 ≤ L x v :=
    (by positivity : 0 ≤ m*‖v‖^2/2).trans (hcoer x hx v)
  obtain ⟨_,hLip⟩ := S.short_chart_and_lipschitz hp
  have hAff := (inverse_tendsto_rest g).eventually (short_geodesic_affine_data g S.homogeneous hLip)
  have hnear (s : ℝ) (hs : 0 < s) :
      ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ HasAffine g (g.endpointChart.symm ab) ∧
        ∀ t ∈ I, (g.path (g.endpointChart.symm ab) t).1 ∈ ball p r ∧
          ‖(g.path (g.endpointChart.symm ab) t).2‖ < s := by
    have H := (inverse_tendsto_rest g).eventually (shortExponential_phase_stays_near g
      (prod_mem_nhds (ball_mem_nhds p hr) (ball_mem_nhds (0 : E) hs)))
    filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,hAff,H] with ab hd ha hb
    exact ⟨hd,ha,fun t ht => ⟨(hb t ht).1,mem_ball_zero_iff.mp (hb t ht).2⟩⟩
  have hmin : ∀ᶠ ab in 𝓝 (p,p), ∃ hd : ab ∈ g.segmentDomain,
      MinimizingIn L (ball p r) (segmentCurve g hd).toAC ∧
        ∀ d : ACCurve ab.1 ab.2, MinimizingIn L (ball p r) d →
          range d.position = range (segmentCurve g hd).position := by
    filter_upwards [hnear η hη] with ab hab
    obtain ⟨hd,hAff,hphase⟩ := hab
    let c := segmentCurve g hd
    have hc : range c.position ⊆ ball p r := by
      rintro _ ⟨t,rfl⟩
      exact (hphase t t.property).1
    have hs (t : Time) : ‖c.velocity t‖ ≤ η := (hphase t t.property).2.le
    have hCU := hc.trans hsub
    have hg : ∀ d : Curve ab.1 ab.2, range d.position ⊆ ball p r →
        m/4*(∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2) ≤ d.action L-c.action L := by
      intro d hdU
      apply action_gap F hsub B hm hC.le hη₁ hη₂ c d hc hdU hs
      by_cases he : ab.1 = ab.2
      · rcases ab with ⟨u,v⟩
        change u = v at he
        subst v
        have hv (t : Time) : c.velocity t = 0 := diagonal_segment_phase g hd hAff t
        have hW : actionWork L c d = fun _ => 0 := by
          funext t
          simp only [actionWork,hv,D,(rest_deriv F B (hc (mem_range_self (time t))) hC.le).fderiv,zero_apply]
        rw [hW]
        exact ⟨continuous_const,intervalIntegral.integral_zero⟩
      · have hv (t : Time) : c.velocity t ≠ 0 :=
          nonzero_velocity g hAff (by change g.segment ab 0 ≠ g.segment ab 1; rwa [g.segment_zero hd,g.segment_one hd]) t.property
        apply work_integral_zero F S c d hCU hv
        exact fun _ ht => segment_velocity_deriv g hd ht
    have hK : ∀ t ∈ I, L (c.position (time t)) (c.velocity (time t)) = L ab.1 (c.velocity t₀) := by
      by_cases he : ab.1 = ab.2
      · rcases ab with ⟨u,v⟩
        change u = v at he
        subst v
        simp only [show ∀ t : Time, c.velocity t = 0 from diagonal_segment_phase g hd hAff,F.at_rest,implies_true]
      · have hv (t : Time) : c.velocity t ≠ 0 :=
          nonzero_velocity g hAff (by change g.segment ab 0 ≠ g.segment ab 1; rwa [g.segment_zero hd,g.segment_one hd]) t.property
        apply constant_energy F S c hCU hv
        exact fun _ ht => segment_velocity_deriv g hd ht
    have H := length_unique_of_gap F hm c hc hnon hK hg
    exact ⟨hd,⟨hc,fun d hd => (H d hd).1⟩,fun d hd =>
      ((H d hd.1).2 (le_antisymm (H d hd.1).1 (hd.2 c.toAC hc))).symm⟩
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ ab' in 𝓝 (p,p), ab' ∈ g.segmentDomain ∧ ∃ d : ACCurve ab'.1 ab'.2,
        MinimizingIn L (ball p r) d ∧ range d.position = g.segment ab' '' I ∧ d.length L < ε := by
    let s := ε/(2*(Real.sqrt (2*C)+1))
    have hsp : 0 < s := div_pos hε (by positivity)
    filter_upwards [hmin,hnear s hsp] with ab hab hn
    obtain ⟨hd,hmn,_⟩ := hab
    let c := segmentCurve g hd
    refine ⟨hd,c.toAC,hmn,segmentCurve_range g hd,?_⟩
    have hlen (t : ℝ) : Real.sqrt (2*L (c.position (time t)) (c.velocity (time t))) ≤ Real.sqrt (2*C)*s := by
      have h := (le_abs_self _).trans (B.value _ (hn.2.2 _ (time t).property).1 (c.velocity (time t)))
      have H := h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hn.2.2 _ (time t).property).2.le 2) hC.le)
      have H' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H (by norm_num : 0 ≤ (2:ℝ)))
      have he : Real.sqrt (2*(C*s^2)) = Real.sqrt (2*C)*s := by
        rw [← mul_assoc, Real.sqrt_mul (show 0 ≤ 2*C by positivity), Real.sqrt_sq hsp.le]
      exact H'.trans_eq he
    have H := intervalIntegral.integral_mono (μ := volume) zero_le_one
      (((continuous_const.mul (path_energy_cont F c)).sqrt.intervalIntegrable 0 1))
      (continuous_const.intervalIntegrable 0 1) hlen
    have hh : Real.sqrt (2*C)*s < ε := by
      have he : 2*(Real.sqrt (2*C)+1)*s = ε := by dsimp [s]; field_simp
      nlinarith only [he,hsp,Real.sqrt_nonneg (2*C)]
    apply lt_of_le_of_lt _ hh
    simpa only [Curve.length,Curve.speed,intervalIntegral.integral_const,sub_zero,one_smul] using H
  refine ⟨r,hr,hsub,m,hm,hcoer,?_,hsmall⟩
  filter_upwards [hmin] with ab hab
  obtain ⟨hd,hmn,hu⟩ := hab
  exact ⟨hd,(segmentCurve g hd).toAC,hmn,segmentCurve_range g hd,hu⟩

end Short

omit [CompleteSpace E] in
/-- A path from the inner quarter of the comparison ball that leaves the
ball must already spend at least a quarter-radius of Euclidean travel in it. -/
private theorem length_of_exit [ProperSpace E] {L : Energy E} {U : Set E}
    (F : FinslerEnergy L U) {p x y : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hcoer : ∀ x ∈ ball p r, ∀ v, m*‖v‖^2/2 ≤ L x v) (hx : x ∈ ball p (r/4))
    (d : ACCurve x y) (hd : ¬ range d.position ⊆ ball p r) :
    Real.sqrt m*(r/4) ≤ d.length L := by
  let f (t : Time) := dist (d.position t) p
  have hf : Continuous f := d.position.continuous.dist continuous_const
  let K := f ⁻¹' Ici (r/2)
  have hK : IsCompact K := (isClosed_Ici.preimage hf).isCompact
  obtain ⟨t,hbad⟩ : ∃ t : Time, r ≤ f t := by
    contrapose! hd
    rintro _ ⟨t,rfl⟩
    exact hd t
  have ht : t ∈ K := le_trans (by linarith) hbad
  obtain ⟨s,hs,hmin⟩ := hK.exists_isMinOn ⟨t,ht⟩ (continuous_subtype_val.continuousOn)
  have hs₀ : (0 : ℝ) < s := by
    by_contra! h
    have hzero : s = t₀ := Subtype.ext (le_antisymm h s.property.1)
    have H : r/2 ≤ f s := hs
    rw [hzero] at H
    change r/2 ≤ dist (d.position t₀) p at H
    rw [d.start] at H
    exact not_lt_of_ge H ((mem_ball.mp hx).trans (by linarith))
  have hbefore (u : ℝ) (hu : u ∈ Icc (0 : ℝ) s) :
      d.position (time u) ∈ ball p r := by
    have hI : u ∈ I := ⟨hu.1,hu.2.trans s.property.2⟩
    by_cases hun : u < s
    · have hnot : time u ∉ K := fun huK => (not_le_of_gt hun)
        (by simpa only [time_eq hI] using hmin huK)
      change ¬ r/2 ≤ f (time u) at hnot
      exact (lt_of_not_ge hnot).trans (by linarith)
    · have huEq : u = s := le_antisymm hu.2 (le_of_not_gt hun)
      have heq : time u = s := Subtype.ext (by rw [show (time u : ℝ) = u from congrArg Subtype.val (time_eq hI),huEq])
      rw [heq]
      -- Continuity puts the first point of the closed set on its boundary.
      have hs_le : f (time (s : ℝ)) ≤ r/2 := by
        apply ContinuousWithinAt.closure_le (s := Ioo (0 : ℝ) (s : ℝ)) (f := fun t => f (time t)) (g := fun _ => r/2)
        · rw [closure_Ioo hs₀.ne]
          exact ⟨hs₀.le,le_rfl⟩
        · exact (hf.comp (continuous_projIcc)).continuousWithinAt
        · exact continuousWithinAt_const
        · intro z hz
          have hzI : z ∈ I := ⟨hz.1.le,hz.2.le.trans s.property.2⟩
          have hzt : (time z : ℝ) < s := by simpa only [time_eq hzI] using hz.2
          exact le_of_not_ge (fun hzK : time z ∈ K => (not_le_of_gt hzt) (hmin hzK))
      rw [time_eq s.property] at hs_le
      exact hs_le.trans_lt (by linarith)
  let g (t : ℝ) := Real.sqrt (2*L (d.position (time t)) (d.velocity t))
  have hgi : IntervalIntegrable g volume 0 1 := d.speed_integrable F.continuous F.homogeneous
  have hsu := s.property
  have hsub : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hsu.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hsu.2
  have hdn := (d.integrable.norm.mono_set hsub).const_mul (Real.sqrt m)
  have hmon := intervalIntegral.integral_mono_on (μ := volume) hsu.1 hdn (hgi.mono_set hsub)
    (fun t ht => by
      have h := hcoer _ (hbefore t ht) (d.velocity t)
      have he := Real.sqrt_le_sqrt (show m*‖d.velocity t‖^2 ≤ 2*L (d.position (time t)) (d.velocity t) by linarith)
      rw [Real.sqrt_mul hm.le,Real.sqrt_sq (norm_nonneg _)] at he
      exact he)
  have H := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hsu.1 (f := d.velocity)
  rw [← add_sub_cancel_left x (∫ t in (0 : ℝ)..(s : ℝ), d.velocity t),← d.primitive s] at H
  have hdist : r/4 ≤ ‖d.position s-x‖ := by
    have H' := dist_triangle (d.position s) x p
    have H₀ : r/2 ≤ dist (d.position s) p := hs
    have H₁ := mem_ball.mp hx
    rw [dist_eq_norm (d.position s) x] at H'
    linarith
  rw [intervalIntegral.integral_const_mul] at hmon
  exact (((mul_le_mul_of_nonneg_left (hdist.trans H) (Real.sqrt_nonneg m)).trans hmon).trans
    (integral_mono_interval le_rfl hsu.1 hsu.2
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hgi))

/-- The selected segment is also minimizing among competitors in the entire
chart. A length bound excludes every competitor that exits the comparison ball. -/
theorem eventually_unique_minimizing [ProperSpace E] {L : Energy E} {U : Set E} {A : E × E → E}
    (hU : IsOpen U) (F : FinslerEnergy L U) (S : EnergySpray L U A)
    {p : E} (hp : p ∈ U) (g : ShortExponential A p) :
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
      ∃ c : ACCurve ab.1 ab.2, MinimizingIn L U c ∧
        range c.position = g.segment ab '' I ∧
        ∀ d : ACCurve ab.1 ab.2, MinimizingIn L U d → range d.position = range c.position := by
  obtain ⟨r,hr,hsub,m,hm,hcoer,hmin,hsmall⟩ := eventually_unique_minimizing_in_ball hU F S hp g
  have hcost : 0 < Real.sqrt m*(r/4) := mul_pos (Real.sqrt_pos.2 hm) (by positivity)
  have he : ∀ᶠ ab : E × E in 𝓝 (p,p), ab.1 ∈ ball p (r/4) :=
    continuous_fst.continuousAt.tendsto (ball_mem_nhds p (by positivity))
  filter_upwards [hmin,hsmall _ hcost,he] with ab ha hs hx
  obtain ⟨hd,c,hc,hcim,hu⟩ := ha
  obtain ⟨_,d,hdmin,_,hdl⟩ := hs
  have hcl := (hc.2 d hdmin.1).trans_lt hdl
  have hcontain (e : ACCurve ab.1 ab.2) (he : e.length L ≤ c.length L) :
      range e.position ⊆ ball p r := by
    by_contra hn
    linarith only [length_of_exit F hr hm hcoer hx e hn,he,hcl]
  have hcmin : MinimizingIn L U c := by
    refine ⟨hc.1.trans hsub,fun e _ => ?_⟩
    by_cases he : e.length L ≤ c.length L
    · exact hc.2 e (hcontain e he)
    · exact le_of_lt (lt_of_not_ge he)
  exact ⟨hd,c,hcmin,hcim,fun e he =>
    hu e ⟨hcontain e (he.2 c hcmin.1),fun d hd => he.2 d (hd.trans hsub)⟩⟩

#print axioms eventually_unique_minimizing

end
end KKM.FinslerShortMinimization
