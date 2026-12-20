import QuarticFinslerChords
import QuarticFinslerEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Energy comparison and constant-speed length comparison in the quartic chart. -/

noncomputable section
set_option maxHeartbeats 1800000
open Filter Set Metric MeasureTheory
open scoped Topology Interval

open private velocity_energy_D affine_D D_apply_sum from QuarticFinslerSpray

namespace KKM.QuarticFinslerThickness

open CoordinateMetricJet intervalIntegral

structure FinslerCurve (u v : Point) where
  position : Curve
  velocity : Curve
  start : position t₀ = u
  finish : position t₁ = v
  deriv : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (position ∘ time) (velocity (time t)) (Icc 0 1) t

def FinslerCurve.speed {u v : Point} (c : FinslerCurve u v) (a t : ℝ) : ℝ :=
  Real.sqrt (2*energy a (c.position (time t)) (c.velocity (time t)))

def FinslerCurve.length {u v : Point} (c : FinslerCurve u v) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, c.speed a t

def FinslerCurve.action {u v : Point} (c : FinslerCurve u v) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, energy a (c.position (time t)) (c.velocity (time t))

theorem quarticRatio_continuous : Continuous quarticRatio := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    have H : quarticRatio (0 : Point) = 0 := by simp [quarticRatio,sqSpeed]
    change Tendsto quarticRatio (𝓝 0) (𝓝 (quarticRatio 0))
    rw [H]
    apply squeeze_zero_norm (fun v => abs_quarticRatio_le v)
    have h : Continuous sqSpeed := by unfold sqSpeed; fun_prop
    have H₀ : sqSpeed (0 : Point) = 0 := by simp [sqSpeed]
    rw [← H₀]
    exact h.continuousAt
  · exact (quarticRatio_smooth (n := 0) hv).continuousAt

private theorem energy_continuous (a : ℝ) : Continuous (fun p : Point × Point => energy a p.1 p.2) := by
  have H : Continuous sqSpeed := by unfold sqSpeed; fun_prop
  unfold energy
  exact ((H.comp continuous_snd).div_const 2).sub
    ((continuous_const.mul (continuous_apply 2 |>.comp continuous_fst)).mul
      (quarticRatio_continuous.comp continuous_snd))

set_option maxHeartbeats 600000 in
private theorem path_energy_continuous {u v : Point} (c : FinslerCurve u v) (a : ℝ) :
    Continuous (fun t => energy a (c.position (time t)) (c.velocity (time t))) :=
  (energy_continuous a).comp ((continuous_extend c.position).prodMk (continuous_extend c.velocity))

private theorem continuous_momentum {u v : Point} (c : FinslerCurve u v) (a : ℝ)
    (hv : ∀ t, c.velocity t ≠ 0) (i : Fin 3) :
    Continuous (fun t => D i (energy a (c.position (time t))) (c.velocity (time t))) := by
  simp_rw [velocity_energy_D a _ _ (hv _) i]
  have hD : Continuous (fun t : ℝ => D i quarticRatio (c.velocity (time t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have H : ContinuousAt (D i quarticRatio) ((c.velocity ∘ time) t) :=
      (D_smooth (n := 0) i (quarticRatio_smooth (hv (time t)))).continuousAt
    exact H.comp ((continuous_extend c.velocity).continuousAt)
  exact ((continuous_apply i).comp (continuous_extend c.velocity)).sub
    ((continuous_const.mul ((continuous_apply 2).comp (continuous_extend c.position))).mul hD)

private theorem energy_spatial_partial (a : ℝ) (x v : Point) (i : Fin 3) :
    D i (fun y => energy a y v) x = -(2*a*quarticRatio v*(if i = 2 then 1 else 0)) := by
  rw [show (fun y => energy a y v) = fun y : Point => sqSpeed v/2 - (2*a*quarticRatio v)*y 2 by
    funext y; unfold energy; ring,affine_D]

/-- Endpoints fixed in the variation cancel the integrated work of a
nonzero-speed solution of the Euler--Lagrange equation. -/
theorem quartic_work_integral_zero {u v : Point} (a : ℝ) (c c' : FinslerCurve u v)
    (hv : ∀ t, c.velocity t ≠ 0)
    (hEL : ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s => D i (energy a (c.position (time s))) (c.velocity (time s)))
        (D i (fun x => energy a x (c.velocity (time t))) (c.position (time t))) t) :
    let E := fun t => energyWork a (c.position (time t)) (c.velocity (time t))
      ((c'.position-c.position) (time t)) ((c'.velocity-c.velocity) (time t))
    Continuous E ∧ (∫ t in (0 : ℝ)..1, E t) = (0 : ℝ) := by
  let x := c.position ∘ time
  let w := c.velocity ∘ time
  let d := (c'.position-c.position) ∘ time
  let d' := (c'.velocity-c.velocity) ∘ time
  let m (i : Fin 3) (t : ℝ) := D i (energy a (x t)) (w t)
  let b (t : ℝ) := ∑ i, m i t*d t i
  let E (t : ℝ) := energyWork a (x t) (w t) (d t) (d' t)
  change Continuous E ∧ (∫ t in (0 : ℝ)..1, E t) = (0 : ℝ)
  have hm (i : Fin 3) : Continuous (m i) := continuous_momentum c a hv i
  have hE : Continuous E := by
    unfold E energyWork
    exact (continuous_finset_sum _ (fun i _ =>
      (hm i).mul ((continuous_apply i).comp (continuous_extend _)))).sub
      ((continuous_const.mul (quarticRatio_continuous.comp (continuous_extend c.velocity))).mul
        ((continuous_apply 2).comp (continuous_extend _)))
  have hb : Continuous b := continuous_finset_sum _ fun i _ =>
    (hm i).mul ((continuous_apply i).comp (continuous_extend _))
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt d (d' t) t :=
    ((c'.deriv t (Ioo_subset_Icc_self ht)).sub (c.deriv t (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hb' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt b (E t) t := by
    have hdi (i : Fin 3) : HasDerivAt (fun s => d s i) (d' t i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have H := HasDerivAt.sum (u := Finset.univ) (fun i _ => (hEL i t ht).mul (hdi i))
    convert H using 1
    simp only [E,energyWork,energy_spatial_partial,Finset.sum_add_distrib,Fin.sum_univ_three,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false, if_true,
      mul_zero,mul_one,zero_mul,neg_zero,zero_add,x,w,d,d',m,Function.comp_apply]
    ring
  have h0 : d 0 = 0 := by
    change c'.position (time 0)-c.position (time 0) = _
    rw [show time 0 = t₀ from time_eq t₀.2,c'.start,c.start,sub_self]
  have h1 : d 1 = 0 := by
    change c'.position (time 1)-c.position (time 1) = _
    rw [show time 1 = t₁ from time_eq t₁.2,c'.finish,c.finish,sub_self]
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := 1)
    hb.continuousOn (fun t ht => hb' t (by simpa using ht) |>.hasDerivWithinAt)
    (hE.intervalIntegrable _ _)
  exact ⟨hE,by simpa [b,h0,h1] using H⟩

private theorem quarticRatio_euler {v : Point} (hv : v ≠ 0) :
    fderiv ℝ quarticRatio v v = 2*quarticRatio v := by
  let L : ℝ →L[ℝ] Point := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have H := ((quarticRatio_smooth (n := 1) hv).differentiableAt (by norm_num)).hasFDerivAt
  have HL : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa [L] using (L.hasDerivAt (x := 1))
  have H' : HasFDerivAt quarticRatio (fderiv ℝ quarticRatio v) ((1 : ℝ) • v) := by
    simpa using H
  have HH := H'.comp_hasDerivAt (1 : ℝ) HL
  have he : HasDerivAt (fun s : ℝ => quarticRatio (s • v)) (2*quarticRatio v) 1 := by
    simp_rw [quarticRatio_smul]
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (quarticRatio v)
  exact (by simpa [Function.comp_def] using HH :
    HasDerivAt (fun s : ℝ => quarticRatio (s • v)) (fderiv ℝ quarticRatio v v) 1).unique he

private theorem energy_double (a : ℝ) (x v : Point) (hv : v ≠ 0) :
    ∑ i, D i (energy a x) v * v i = 2*energy a x v := by
  simp only [velocity_energy_D a x v hv,sub_mul,Finset.sum_sub_distrib]
  have hs : ∑ i, v i*v i = sqSpeed v := by simp [sqSpeed,pow_two]
  have hp : (∑ i, 2*a*x 2*D i quarticRatio v*v i) = 2*a*x 2*(fderiv ℝ quarticRatio v v) := by
    rw [D_apply_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,hp,quarticRatio_euler hv,energy]
  ring

private theorem derivative_energy (a : ℝ) {X V : ℝ → Point} {t : ℝ} {w : Point}
    (hv : V t ≠ 0) (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V w t) :
    HasDerivAt (fun s => energy a (X s) (V s)) (energyWork a (X t) (V t) (V t) w) t := by
  let P (i : Fin 3) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hXi := (P 2).hasFDerivAt.comp_hasDerivAt t hX
  have hVi (i : Fin 3) : HasDerivAt (fun s => V s i) (w i) t :=
    (P i).hasFDerivAt.comp_hasDerivAt t hV
  have hqF := ((quarticRatio_smooth (n := 1) hv).differentiableAt (by norm_num)).hasFDerivAt
  have hq := hqF.comp_hasDerivAt t hV
  have hsum : HasDerivAt (fun s => sqSpeed (V s)/2) ((∑ i, (2:ℝ)* V t i*w i)/2) t := by
    simpa [sqSpeed] using (HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      (hVi i).pow 2)).div_const 2
  have HH := hsum.sub ((hXi.const_mul (2*a)).mul hq)
  convert HH using 1
  simp only [energyWork,velocity_energy_D a _ _ hv,sub_mul,Finset.sum_sub_distrib]
  rw [D_apply_sum]
  simp only [Fin.sum_univ_three,Function.comp_apply,P,ContinuousLinearMap.proj_apply]
  ring

/-- Energy is constant for a nonzero-speed solution of Euler--Lagrange.
The endpoint values follow by continuity. -/
theorem quartic_energy_constant (a : ℝ) {u v : Point} (c : FinslerCurve u v)
    (hv : ∀ t, c.velocity t ≠ 0)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (c.velocity ∘ time) t)
    (hEL : ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s => D i (energy a (c.position (time s))) (c.velocity (time s)))
        (D i (fun x => energy a x (c.velocity (time t))) (c.position (time t))) t) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      energy a (c.position (time t)) (c.velocity (time t)) = energy a u (c.velocity t₀) := by
  let e (t : ℝ) := energy a (c.position (time t)) (c.velocity (time t))
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt e 0 t := by
    let x := c.position ∘ time
    let v := c.velocity ∘ time
    let w := deriv v t
    have Hx := (c.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have Hv := (hV t ht).hasDerivAt
    have H := derivative_energy a (hv (time t)) Hx Hv
    have Hm (i : Fin 3) := (hEL i t ht).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t Hv)
    have HH : HasDerivAt (fun s => 2*e s) (energyWork a (x t) (v t) (v t) w) t := by
      have hh := HasDerivAt.sum (u := Finset.univ) (fun i _ => Hm i)
      convert hh using 1
      · funext s
        exact (energy_double a _ _ (hv (time s))).symm
      · simp only [energyWork,energy_spatial_partial,Fin.sum_univ_three,w]
        simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          if_false, if_true, mul_zero,zero_mul,neg_zero,zero_add,mul_one,x,v,Function.comp_apply,
          ContinuousLinearMap.proj_apply]
        ring
    have heq := (H.const_mul 2).unique HH
    have hzero : energyWork a (x t) (v t) (v t) w = 0 := by
      change 2*energyWork a (x t) (v t) (v t) w = _ at heq
      linarith
    rwa [hzero] at H
  intro t ht
  have Hc : Continuous e := path_energy_continuous c a
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := t)
    Hc.continuousOn (fun s hs => by
      rw [min_eq_left ht.1,max_eq_right ht.1] at hs
      exact (he s ⟨hs.1,hs.2.trans_le ht.2⟩).hasDerivWithinAt)
    (continuous_const.intervalIntegrable (0 : ℝ) t)
  simp only [intervalIntegral.integral_zero] at H
  have H' := sub_eq_zero.mp H.symm
  change e t = _
  rw [H']
  simp only [e]
  rw [show time 0 = t₀ from time_eq t₀.2,c.start]

private theorem square_mean_le (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t)^2 ≤ ∫ t in (0 : ℝ)..1, (f t)^2 := by
  let M := ∫ t in (0 : ℝ)..1, f t
  have h := integral_nonneg_of_forall (μ := volume) (a := (0 : ℝ)) (b := 1)
    zero_le_one (fun t => sq_nonneg (f t-M))
  rw [show (fun t => (f t-M)^2) = fun t => f t^2-2*M*f t+M^2 by ext t; ring,
    integral_add ((hf.pow 2 |>.sub (continuous_const.mul hf)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    integral_sub ((hf.pow 2).intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at h
  change _ ≤ _
  simp only [sub_zero,one_smul] at h
  nlinarith only [h,show (∫ t in (0 : ℝ)..1, f t) = M from rfl]

/-- The gap in action controls the integrated squared difference between
the two velocities. The competing velocities may vanish. -/
theorem quartic_action_gap :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (a : ℝ) {u v : Point} (c c' : FinslerCurve u v),
      (∀ t, c.velocity t ≠ 0) →
      (∀ t, |2*a*c'.position t 2| * C ≤ 1/4) →
      (∀ t, |2*a| * B*‖c.velocity t‖ ≤ 1/8) →
      (∀ i t, t ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt (fun s => D i (energy a (c.position (time s))) (c.velocity (time s)))
          (D i (fun x => energy a x (c.velocity (time t))) (c.position (time t))) t) →
      (∫ t in (0 : ℝ)..1, ‖(c'.velocity-c.velocity) (time t)‖^2)/8 ≤
        c'.action a-c.action a := by
  obtain ⟨B,hB,C,hC,h⟩ := quartic_energy_support
  refine ⟨B,hB,C,hC,fun a u v c c' hv hY hV hEL => ?_⟩
  let Δ := c'.velocity-c.velocity
  let f (t : ℝ) := ‖Δ (time t)‖
  let M := ∫ t in (0 : ℝ)..1, f t
  let E (t : ℝ) := energyWork a (c.position (time t)) (c.velocity (time t))
    ((c'.position-c.position) (time t)) (Δ (time t))
  have hf : Continuous f := (continuous_extend Δ).norm
  have hd (t : Time) : ‖(c'.position-c.position) t‖ ≤ M := by
    have H := primitive_eq_sub (X := c'.position-c.position) (V := Δ) (fun s hs =>
      (c'.deriv s hs).sub (c.deriv s hs)) t
    simp only [ContinuousMap.sub_apply,c'.start,c.start,sub_self,sub_zero] at H
    change (primitive Δ) t = (c'.position-c.position) t at H
    rw [← H]
    change ‖∫ s in (0 : ℝ)..(t : ℝ), Δ (time s)‖ ≤ _
    exact (intervalIntegral.norm_integral_le_integral_norm (μ := volume) t.2.1).trans
      (integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun s => norm_nonneg (Δ (time s))) (hf.intervalIntegrable _ _))
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, (f t)^2/4 - M*f t/8 ≤
      energy a (c'.position (time t)) (c'.velocity (time t))-
        energy a (c.position (time t)) (c.velocity (time t))-E t := by
    intro t _
    have H := h a (c.position (time t)) (c.velocity (time t)) (c'.position (time t))
      (c'.velocity (time t)) (hv (time t)) (hY (time t)) (hV (time t))
    have HH := mul_le_mul_of_nonneg_right (hd (time t)) (norm_nonneg (Δ (time t)))
    change _ ≤ _
    apply le_trans _ H
    simp only [f,Δ,ContinuousMap.sub_apply] at HH ⊢
    linarith only [HH]
  obtain ⟨hE,hE₀⟩ := quartic_work_integral_zero a c c' hv hEL
  change Continuous E at hE
  change (∫ t in (0 : ℝ)..1, E t) = (0 : ℝ) at hE₀
  have H := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (((hf.pow 2).div_const 4).sub ((continuous_const.mul hf).div_const 8) |>.intervalIntegrable _ _)
    (((path_energy_continuous c' a).sub (path_energy_continuous c a)).sub hE |>.intervalIntegrable _ _)
    hL
  rw [integral_sub ((hf.pow 2).div_const 4 |>.intervalIntegrable _ _)
      ((continuous_const.mul hf).div_const 8 |>.intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    integral_sub (((path_energy_continuous c' a).sub (path_energy_continuous c a)).intervalIntegrable _ _)
      (hE.intervalIntegrable _ _),
    integral_sub ((path_energy_continuous c' a).intervalIntegrable _ _)
      ((path_energy_continuous c a).intervalIntegrable _ _),hE₀,sub_zero] at H
  have hM := square_mean_le f hf
  change (∫ t in (0 : ℝ)..1, (f t)^2)/8 ≤ c'.action a-c.action a
  change (∫ t in (0 : ℝ)..1, (f t)^2)/4 - M*M/8 ≤ c'.action a-c.action a at H
  linarith only [H,hM]

private theorem continuous_speed {u v : Point} (c : FinslerCurve u v) (a : ℝ) :
    Continuous (c.speed a) := (continuous_const.mul (path_energy_continuous c a)).sqrt

/-- Adding a positive constant to the speed gives a differentiable change
of time, even at a stationary point of the competing path. -/
theorem quartic_regularize_speed {u v : Point} (a : ℝ) (c : FinslerCurve u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : FinslerCurve u v, range c'.position = range c.position ∧
      ∀ t, c'.speed a t ≤ c.length a+ε := by
  let f (s : ℝ) := c.speed a s+ε
  have hf : Continuous f := (continuous_speed c a).add continuous_const
  have hf₀ (s : ℝ) : ε ≤ f s := by unfold f FinslerCurve.speed; linarith [Real.sqrt_nonneg (2*energy a (c.position (time s)) (c.velocity (time s)))]
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  have hA (t : ℝ) : HasDerivAt A (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hStrict : StrictMono A := strictMono_of_deriv_pos fun t => by
    rw [(hA t).deriv]; exact hε.trans_le (hf₀ t)
  have hcA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hSurj : Function.Surjective A := by
    intro y
    let T := (|y|+1)/ε
    have hT : 0 < T := by positivity
    have hright : ε*T ≤ A T := by
      have H := intervalIntegral.integral_mono (μ := volume) hT.le ((continuous_const : Continuous fun _ : ℝ => ε).intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) hf₀
      simpa [A,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using H
    have hleft : A (-T) ≤ -(ε*T) := by
      have H := intervalIntegral.integral_mono (μ := volume) (neg_nonpos.mpr hT.le) ((continuous_const : Continuous fun _ : ℝ => ε).intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) hf₀
      have HH : A (-T) = -(∫ s in -T..(0 : ℝ), f s) := intervalIntegral.integral_symm _ _
      rw [HH]
      simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using neg_le_neg H
    have hTeq : ε*T = |y|+1 := by dsimp [T]; field_simp
    have hy : y ∈ Icc (A (-T)) (A T) :=
      ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -T ≤ T by linarith) hcA.continuousOn hy
    exact ⟨s,hs⟩
  let e := hStrict.orderIsoOfSurjective A hSurj
  let L := A 1
  have hL : L = c.length a+ε := by
    unfold L A f FinslerCurve.length
    rw [intervalIntegral.integral_add ((continuous_speed c a).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp
  have ha₀ : A 0 = 0 := by simp [A]
  have hLpos : 0 < L := by
    rw [← ha₀]
    exact hStrict zero_lt_one
  let g (t : ℝ) := e.symm (L*t)
  have hg (t : ℝ) : HasDerivAt g (L/f (g t)) t := by
    have hi : HasDerivAt e.symm (f (g t))⁻¹ (L*t) := by
      apply HasDerivAt.of_local_left_inverse (f := A) e.symm.continuous.continuousAt (hA _)
        (hε.trans_le (hf₀ _)).ne'
      exact Eventually.of_forall e.apply_symm_apply
    simpa [g,div_eq_mul_inv,mul_comm,Function.comp_def] using hi.comp t ((hasDerivAt_id t).const_mul L)
  have hg0 : g 0 = 0 := by
    change e.symm (L*0) = 0
    rw [mul_zero,← ha₀]
    exact (e.symm_apply_apply 0).trans ha₀.symm
  have hg1 : g 1 = 1 := by
    change e.symm (L*1) = 1
    rw [mul_one]
    exact e.symm_apply_apply 1
  have hgmono : StrictMono g := e.symm.strictMono.comp (fun x y h => mul_lt_mul_of_pos_left h hLpos)
  have hmaps : MapsTo g (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro t ht
    exact ⟨hg0 ▸ hgmono.monotone ht.1,hg1 ▸ hgmono.monotone ht.2⟩
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let X : Curve := ⟨fun t : Time => c.position (time (g t)), (continuous_extend c.position).comp
    (hcg.comp continuous_subtype_val)⟩
  let V : Curve := ⟨fun t : Time => (L/f (g t)) • c.velocity (time (g t)),
    (continuous_const.div (hf.comp (hcg.comp continuous_subtype_val))
      (fun t => (hε.trans_le (hf₀ _)).ne')).smul
      ((continuous_extend c.velocity).comp (hcg.comp continuous_subtype_val))⟩
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (X ∘ time) (V (time t)) (Icc 0 1) t := by
    have H := ((c.deriv (g t) (hmaps ht)).hasFDerivWithinAt).comp t
      (hg t).hasDerivWithinAt.hasFDerivWithinAt hmaps
    have H' := H.hasDerivWithinAt
    have H'' : HasDerivWithinAt ((c.position ∘ time) ∘ g)
        ((L/f (g t)) • c.velocity (time (g t))) (Icc 0 1) t := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using H'
    have Hvel : V (time t) = (L/f (g t)) • c.velocity (time (g t)) := by
      change (L/f (g (time t))) • c.velocity (time (g (time t))) = _
      rw [show (time t : ℝ) = t from congrArg Subtype.val (time_eq ht)]
    rw [Hvel]
    refine H''.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    change c.position (time (g (time s))) = c.position (time (g s))
    rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
  have hstart : X t₀ = u := by
    change c.position (time (g 0)) = _
    rw [hg0,show time 0 = t₀ from time_eq t₀.2,c.start]
  have hfinish : X t₁ = v := by
    change c.position (time (g 1)) = _
    rw [hg1,show time 1 = t₁ from time_eq t₁.2,c.finish]
  let c' : FinslerCurve u v := ⟨X,V,hstart,hfinish,hX⟩
  refine ⟨c',?_ ,?_⟩
  · apply Subset.antisymm
    · rintro p ⟨t,rfl⟩
      exact ⟨time (g t),rfl⟩
    · rintro p ⟨t,rfl⟩
      have H := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcg.continuousOn
      rw [hg0,hg1] at H
      obtain ⟨s,hs,hsg⟩ := H t.2
      refine ⟨⟨s,hs⟩,?_⟩
      change c.position (time (g s)) = c.position t
      rw [hsg,show time (t : ℝ) = t from time_eq t.2]
  · intro t
    let s := g (time t)
    have hfs := hε.trans_le (hf₀ s)
    have hpos : 0 ≤ L/f s := (div_pos hLpos hfs).le
    change Real.sqrt (2*energy a (c.position (time s)) ((L/f s) • c.velocity (time s))) ≤ _
    rw [energy_smul,show ∀ x y : ℝ, 2*(x*y) = x*(2*y) by intros; ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hpos,← hL]
    change L/f s * c.speed a s ≤ L
    rw [div_mul_eq_mul_div,div_le_iff₀ hfs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hLpos.le

/-- A constant-speed solution of Euler--Lagrange minimizes length among
continuously differentiable competitors in the fixed comparison region.
Every competitor of equal length has the same image. -/
theorem quartic_length_minimizer :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (a : ℝ) {u v : Point} (c : FinslerCurve u v),
      (∀ t, c.velocity t ≠ 0) →
      (∀ t, |2*a| * B*‖c.velocity t‖ ≤ 1/8) →
      (∀ t, |2*a*c.position t 2| ≤ 1/4) →
      (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (c.velocity ∘ time) t) →
      (∀ i t, t ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt (fun s => D i (energy a (c.position (time s))) (c.velocity (time s)))
          (D i (fun x => energy a x (c.velocity (time t))) (c.position (time t))) t) →
      ∀ c' : FinslerCurve u v, (∀ t, |2*a*c'.position t 2| * C ≤ 1/4) →
        (∀ t, |2*a*c'.position t 2| ≤ 1/4) →
        c.length a ≤ c'.length a ∧
        (c.length a = c'.length a → range c.position = range c'.position) := by
  classical
  obtain ⟨B,hB,C,hC,hgap⟩ := quartic_action_gap
  refine ⟨B,hB,C,hC,fun a u v c hv hV hpos hvd hEL c' hY hY' => ?_⟩
  have hc := quartic_energy_constant a c hv hvd hEL
  let k := energy a u (c.velocity t₀)
  have hk : 0 ≤ k := by
    have H := (quartic_energy_coercive a (hpos t₀) (c.velocity t₀)).1
    rw [c.start] at H
    exact (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num) : 0 ≤ sqSpeed (c.velocity t₀)/4).trans H
  have hL : c.length a = Real.sqrt (2*k) := by
    unfold FinslerCurve.length
    have H : Set.EqOn (c.speed a) (fun _ => Real.sqrt (2*k)) (uIcc (0 : ℝ) 1) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [FinslerCurve.speed,hc t ht,k]
    rw [integral_congr H,intervalIntegral.integral_const,sub_zero,one_smul]
  have hA : c.action a = k := by
    unfold FinslerCurve.action
    have H : Set.EqOn (fun t => energy a (c.position (time t)) (c.velocity (time t)))
      (fun _ => k) (uIcc (0 : ℝ) 1) := fun t ht => hc t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [integral_congr H,intervalIntegral.integral_const,sub_zero,one_smul]
  have hA' : c.action a = (c.length a)^2/2 := by rw [hA,hL,Real.sq_sqrt (by positivity)]; ring
  have hnon (d : FinslerCurve u v) : 0 ≤ d.length a := integral_nonneg_of_forall zero_le_one
    fun t => Real.sqrt_nonneg _
  have hreg (ε : ℝ) (hε : 0 < ε) : ∃ d : FinslerCurve u v, range d.position = range c'.position ∧
      (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2)/8 ≤
        (c'.length a+ε)^2/2 - (c.length a)^2/2 := by
    obtain ⟨d,hdr,hds⟩ := quartic_regularize_speed a c' hε
    have hdpos (t : Time) : ∃ s : Time, c'.position s = d.position t := by
      rw [← Set.mem_range,hdr.symm]; exact mem_range_self t
    have hy (t : Time) : |2*a*d.position t 2| * C ≤ 1/4 := by
      obtain ⟨s,hs⟩ := hdpos t
      rw [← hs]; exact hY s
    have hy' (t : Time) : |2*a*d.position t 2| ≤ 1/4 := by
      obtain ⟨s,hs⟩ := hdpos t
      rw [← hs]; exact hY' s
    have ha : d.action a ≤ (c'.length a+ε)^2/2 := by
      unfold FinslerCurve.action
      refine (intervalIntegral.integral_mono zero_le_one ((path_energy_continuous d a).intervalIntegrable _ _)
        ((continuous_const : Continuous fun _ : ℝ => (c'.length a+ε)^2/2).intervalIntegrable _ _) ?_).trans_eq ?_
      · intro t
        have hnn := (quartic_energy_coercive a (hy' (time t)) (d.velocity (time t))).1
        have hnn' : 0 ≤ 2*energy a (d.position (time t)) (d.velocity (time t)) :=
          mul_nonneg (by norm_num) ((div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num) : 0 ≤ sqSpeed (d.velocity (time t))/4).trans hnn)
        have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hds t) 2
        unfold FinslerCurve.speed at H
        rw [Real.sq_sqrt hnn'] at H
        linarith
      · simp
    exact ⟨d,hdr,(hgap a c d hv hy hV hEL).trans (sub_le_sub ha hA'.ge)⟩
  have hmin : c.length a ≤ c'.length a := by
    by_contra! hlt
    let ε := (c.length a-c'.length a)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨d,_,hd⟩ := hreg ε hε
    have hd₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
      (a := (0 : ℝ)) (b := 1) zero_le_one (fun t => sq_nonneg (‖(d.velocity-c.velocity) (time t)‖))
    have HH : (c'.length a+ε)^2 < (c.length a)^2 :=
      pow_lt_pow_left₀ (by dsimp [ε]; linarith only [hlt]) (add_nonneg (hnon c') hε.le) (by decide : 2 ≠ 0)
    linarith
  refine ⟨hmin,fun he => ?_⟩
  have hClose (η : ℝ) (hη : 0 < η) : ∃ d : FinslerCurve u v, range d.position = range c'.position ∧
      ∀ t : Time, dist (c.position t) (d.position t) < η := by
    let ε := min 1 (η^2/(8*(c.length a+1)))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos (sq_pos_of_pos hη) (by linarith [hnon c]))
    have hε₁ : ε ≤ 1 := min_le_left _ _
    have hε₂ : ε ≤ η^2/(8*(c.length a+1)) := min_le_right _ _
    have hbound := (le_div_iff₀ (show 0 < 8*(c.length a+1) by linarith [hnon c])).1 hε₂
    obtain ⟨d,hr,hd⟩ := hreg ε hε
    rw [← he] at hd
    let f (t : ℝ) := ‖(d.velocity-c.velocity) (time t)‖
    have hf : Continuous f := (continuous_extend _).norm
    have hmean := square_mean_le f hf
    let M := ∫ t in (0 : ℝ)..1, f t
    have hM : 0 ≤ M := intervalIntegral.integral_nonneg_of_forall zero_le_one fun t => norm_nonneg _
    have hMsq : M^2 < η^2 := by
      change M^2 ≤ _ at hmean
      change (∫ t in (0 : ℝ)..1, f t^2)/8 ≤ _ at hd
      nlinarith only [hmean,hd,hbound,mul_le_mul_of_nonneg_left hε₁ hε.le,sq_pos_of_pos hη]
    refine ⟨d,hr,fun t => ?_⟩
    have H := primitive_eq_sub (X := d.position-c.position) (V := d.velocity-c.velocity)
      (fun t ht => (d.deriv t ht).sub (c.deriv t ht)) t
    simp only [ContinuousMap.sub_apply,d.start,c.start,sub_self,sub_zero] at H
    change (primitive (d.velocity-c.velocity)) t = (d.position-c.position) t at H
    rw [dist_comm,dist_eq_norm,← ContinuousMap.sub_apply,← H]
    change ‖∫ s in (0 : ℝ)..(t : ℝ), (d.velocity-c.velocity) (time s)‖ < _
    have H' := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) t.2.1).trans
      (integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun s => norm_nonneg ((d.velocity-c.velocity) (time s)))
        (hf.intervalIntegrable _ _))
    exact H'.trans_lt (by
      change M < η
      exact lt_of_not_ge (fun hle => (not_le_of_gt hMsq) (pow_le_pow_left₀ hη.le hle 2)))
  have hleft : IsClosed (range c.position) := (isCompact_range c.position.continuous).isClosed
  have hright : IsClosed (range c'.position) := (isCompact_range c'.position.continuous).isClosed
  apply Subset.antisymm
  · rintro p ⟨t,rfl⟩
    rw [← hright.closure_eq,Metric.mem_closure_iff]
    intro η hη
    obtain ⟨d,hr,hclose⟩ := hClose η hη
    exact ⟨d.position t,by rw [← hr]; exact mem_range_self t,hclose t⟩
  · intro p hp
    rw [← hleft.closure_eq,Metric.mem_closure_iff]
    intro η hη
    obtain ⟨d,hr,hclose⟩ := hClose η hη
    rw [← hr] at hp
    obtain ⟨t,rfl⟩ := hp
    exact ⟨c.position t,mem_range_self t,by rw [dist_comm]; exact hclose t⟩

end KKM.QuarticFinslerThickness
