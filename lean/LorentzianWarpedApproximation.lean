import LorentzianWarpedConnection
import AffineHullTrapping

open Filter Set Metric
open scoped Topology

namespace KKM.LorentzianWarpedRegression

open ShortGeodesicChart AffineHullTrapping GaussLemma

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private abbrev Phase := Point × Point

/-- The coefficients of the quadratic and cubic terms in the scaled
warped acceleration. -/
def force₂ (x v : Point) : Point := ![0,0,2*x 2*(v 3)^2,-4*x 2*(v 2)*(v 3)]
def force₃ (x v : Point) : Point := ![0,0,3*(x 2)^2*(v 3)^2,-6*(x 2)^2*(v 2)*(v 3)]

private def delta₃ (h a b c da db dc : ℝ) : ℝ :=
  da*(b+h*db)*(c+h*dc) + a*db*(c+h*dc) + a*b*dc

private def delta₄ (h a b c d da db dc dd : ℝ) : ℝ :=
  delta₃ h a b c da db dc*(d+h*dd) + a*b*c*dd

private theorem delta₃_eq (h a b c da db dc : ℝ) :
    (a+h*da)*(b+h*db)*(c+h*dc) = a*b*c+h*delta₃ h a b c da db dc := by
  unfold delta₃
  ring

private theorem delta₄_eq (h a b c d da db dc dd : ℝ) :
    (a+h*da)*(b+h*db)*(c+h*dc)*(d+h*dd) = a*b*c*d+h*delta₄ h a b c d da db dc dd := by
  rw [delta₃_eq]
  unfold delta₄
  ring

private def tail₂ (r : ℝ) (x v a b : Point) : ℝ :=
  2*delta₃ (r^2) (x 2) (v 3) (v 3) (a 2) (b 3) (b 3) +
  3*r*delta₄ (r^2) (x 2) (x 2) (v 3) (v 3) (a 2) (a 2) (b 3) (b 3)

private def tail₃ (r : ℝ) (x v a b : Point) : ℝ :=
  let y := x 2+r^2*a 2
  let z := v 2+r^2*b 2
  let w := v 3+r^2*b 3
  let d := 2*y^2+2*r*y^3
  (-4)*delta₃ (r^2) (x 2) (v 2) (v 3) (a 2) (b 2) (b 3) -
  6*r*delta₄ (r^2) (x 2) (x 2) (v 2) (v 3) (a 2) (a 2) (b 2) (b 3) +
  (4*y+6*r*y^2)*z*w*d/(1+r^2*d)

private def tail (r : ℝ) (x v a b : Point) : Point := ![0,0,tail₂ r x v a b,tail₃ r x v a b]

set_option maxHeartbeats 1500000 in
private theorem acceleration_polynomial (r : ℝ) (x v a b : Point)
    (h : r • (x+r^2 • a) ∈ connection.domain) :
    christoffelAcceleration connection.Γ (r • (x+r^2 • a),r • (v+r^2 • b)) =
      r^3 • force₂ x v+r^4 • force₃ x v+r^5 • tail r x v a b := by
  ext j
  rw [coordinate_acceleration _ _ h]
  have hden : 1+r^2*(2*(x 2+r^2*a 2)^2+2*r*(x 2+r^2*a 2)^3) ≠ 0 := by
    have h' : weight (r • (x+r^2 • a)) ≠ 0 := h
    convert h' using 1
    simp only [weight,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  fin_cases j <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,force₂,force₃,tail,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Fin.reduceEq,
    if_true,if_false, mul_zero,zero_add]
  · simp
  · simp
  · dsimp [slope,tail₂]
    have h₁ := delta₃_eq (r^2) (x 2) (v 3) (v 3) (a 2) (b 3) (b 3)
    have h₂ := delta₄_eq (r^2) (x 2) (x 2) (v 3) (v 3) (a 2) (a 2) (b 3) (b 3)
    linear_combination 2*r^3*h₁+3*r^4*h₂
  · dsimp [slope,weight,tail₃]
    have hden' : 1 + 2 * (r * (x 2+r^2*a 2))^2 + 2 * (r * (x 2+r^2*a 2))^3 =
        1+r^2*(2*(x 2+r^2*a 2)^2+2*r*(x 2+r^2*a 2)^3) := by ring
    rw [hden']
    have h₁ := delta₃_eq (r^2) (x 2) (v 2) (v 3) (a 2) (b 2) (b 3)
    have h₂ := delta₄_eq (r^2) (x 2) (x 2) (v 2) (v 3) (a 2) (a 2) (b 2) (b 3)
    let y := x 2+r^2*a 2
    let z := v 2+r^2*b 2
    let w := v 3+r^2*b 3
    let d := 2*y^2+2*r*y^3
    change -(2*(2*(r*y)+3*(r*y)^2)/(1+r^2*d))*(r*z)*(r*w) = _
    have hsplit :
        -(2*(2*(r*y)+3*(r*y)^2)/(1+r^2*d))*(r*z)*(r*w) =
          (-4*r^3*y*z*w-6*r^4*y^2*z*w)+r^5*((4*y+6*r*y^2)*z*w*d/(1+r^2*d)) := by
      have hn : 1+r^2*d ≠ 0 := hden
      field_simp [hn]
      ring
    rw [hsplit]
    dsimp only [y,z,w]
    linear_combination (-4*r^3*h₁-6*r^4*h₂)


/-- Polynomial position and velocity coefficients for a scaled
geodesic, to first order in the quadratic and cubic metric terms. -/
structure PolynomialPath where
  x₀ : ℝ → Point
  v₀ : ℝ → Point
  x₂ : ℝ → Point
  v₂ : ℝ → Point
  x₃ : ℝ → Point
  v₃ : ℝ → Point
  dx₀ : ∀ t, HasDerivAt x₀ (v₀ t) t
  dx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t
  dx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t
  dv₀ : ∀ t, HasDerivAt v₀ 0 t
  dv₂ : ∀ t, HasDerivAt v₂ (force₂ (x₀ t) (v₀ t)) t
  dv₃ : ∀ t, HasDerivAt v₃ (force₃ (x₀ t) (v₀ t)) t

def PolynomialPath.phase (P : PolynomialPath) (r t : ℝ) : Phase :=
  (r • (P.x₀ t+r^2 • (P.x₂ t+r • P.x₃ t)),r • (P.v₀ t+r^2 • (P.v₂ t+r • P.v₃ t)))

private theorem PolynomialPath.phase_deriv (P : PolynomialPath) (r t : ℝ) :
    HasDerivAt (P.phase r)
      ((P.phase r t).2,r^3 • force₂ (P.x₀ t) (P.v₀ t)+
        r^4 • force₃ (P.x₀ t) (P.v₀ t)) t := by
  have hp := (P.dx₀ t).add (((P.dx₂ t).add ((P.dx₃ t).const_smul r)).const_smul (r^2))
  have hv := (P.dv₀ t).add (((P.dv₂ t).add ((P.dv₃ t).const_smul r)).const_smul (r^2))
  convert ((hp.const_smul r).prodMk (hv.const_smul r)) using 1
  simp only [PolynomialPath.phase,zero_add,smul_add,smul_smul,pow_succ,mul_comm]

private theorem PolynomialPath.phase_joint_continuous (P : PolynomialPath) :
    Continuous (fun a : ℝ × ℝ => P.phase a.1 a.2) := by
  unfold PolynomialPath.phase
  have hx₀ := continuous_iff_continuousAt.mpr fun t => (P.dx₀ t).continuousAt
  have hx₂ := continuous_iff_continuousAt.mpr fun t => (P.dx₂ t).continuousAt
  have hx₃ := continuous_iff_continuousAt.mpr fun t => (P.dx₃ t).continuousAt
  have hv₀ := continuous_iff_continuousAt.mpr fun t => (P.dv₀ t).continuousAt
  have hv₂ := continuous_iff_continuousAt.mpr fun t => (P.dv₂ t).continuousAt
  have hv₃ := continuous_iff_continuousAt.mpr fun t => (P.dv₃ t).continuousAt
  fun_prop

private theorem PolynomialPath.eventually_stays_near (P : PolynomialPath)
    {S : Set Phase} (hS : S ∈ 𝓝 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ I, P.phase r t ∈ S := by
  apply (isCompact_Icc : IsCompact I).eventually_forall_of_forall_eventually
  intro t _
  have h := P.phase_joint_continuous.continuousAt (x := (0,t))
  have hh : P.phase 0 t = 0 := by simp [PolynomialPath.phase]
  change Tendsto (fun a : ℝ × ℝ => P.phase a.1 a.2) (𝓝 (0,t)) (𝓝 (P.phase 0 t)) at h
  rw [hh] at h
  exact h.eventually hS

private theorem PolynomialPath.eventually_residual (P : PolynomialPath) :
    ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I,
      ∃ d, HasDerivAt (P.phase r) d t ∧
        dist d (spray (christoffelAcceleration connection.Γ) (P.phase r t)) ≤ C*r^5 := by
  let R (a : ℝ × ℝ) := tail a.1 (P.x₀ a.2) (P.v₀ a.2)
    (P.x₂ a.2+a.1 • P.x₃ a.2) (P.v₂ a.2+a.1 • P.v₃ a.2)
  have hR (t : ℝ) : ContinuousAt R (0,t) := by
    have c₁ : ContinuousAt (fun a : ℝ × ℝ => P.x₀ a.2) (0,t) :=
      (P.dx₀ t).continuousAt.comp continuous_snd.continuousAt
    have c₂ : ContinuousAt (fun a : ℝ × ℝ => P.x₂ a.2) (0,t) :=
      (P.dx₂ t).continuousAt.comp continuous_snd.continuousAt
    have c₃ : ContinuousAt (fun a : ℝ × ℝ => P.x₃ a.2) (0,t) :=
      (P.dx₃ t).continuousAt.comp continuous_snd.continuousAt
    have c₄ : ContinuousAt (fun a : ℝ × ℝ => P.v₀ a.2) (0,t) :=
      (P.dv₀ t).continuousAt.comp continuous_snd.continuousAt
    have c₅ : ContinuousAt (fun a : ℝ × ℝ => P.v₂ a.2) (0,t) :=
      (P.dv₂ t).continuousAt.comp continuous_snd.continuousAt
    have c₆ : ContinuousAt (fun a : ℝ × ℝ => P.v₃ a.2) (0,t) :=
      (P.dv₃ t).continuousAt.comp continuous_snd.continuousAt
    have entry (f : ℝ × ℝ → Point) (h : ContinuousAt f (0,t)) (i : Fin 4) :
        ContinuousAt (fun q => f q i) (0,t) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).continuous.continuousAt.comp h
    have c₁_2 := entry (fun q => P.x₀ q.2) c₁ 2
    have c₂_2 := entry (fun q => P.x₂ q.2) c₂ 2
    have c₃_2 := entry (fun q => P.x₃ q.2) c₃ 2
    have c₄_2 := entry (fun q => P.v₀ q.2) c₄ 2
    have c₄_3 := entry (fun q => P.v₀ q.2) c₄ 3
    have c₅_2 := entry (fun q => P.v₂ q.2) c₅ 2
    have c₅_3 := entry (fun q => P.v₂ q.2) c₅ 3
    have c₆_2 := entry (fun q => P.v₃ q.2) c₆ 2
    have c₆_3 := entry (fun q => P.v₃ q.2) c₆ 3
    apply continuousAt_pi.mpr
    intro j
    fin_cases j <;> simp [R,tail]
    all_goals try simp only [tail₂,tail₃,delta₄,delta₃]
    all_goals try simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    all_goals fun_prop (disch := simp)
  have hBase : ContinuousOn (fun t => ‖R (0,t)‖) I :=
    fun t _ => ((hR t).comp ((continuous_const.prodMk continuous_id).continuousAt (x := t))).norm.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact I).image_of_continuousOn hBase).bddAbove
  let D := max C 0+1
  have hh : ∀ t ∈ I, ‖R (0,t)‖ < D := fun t ht =>
    lt_of_le_of_lt ((hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)) (lt_add_one _)
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ I, ‖R (r,t)‖ < D :=
    (isCompact_Icc : IsCompact I).eventually_forall_of_forall_eventually
      fun t ht => (hR t).norm.eventually (Iio_mem_nhds (hh t ht))
  have hdom : connection.domain ∈ 𝓝 (0 : Point) :=
    (isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun x =>
      (show ContinuousAt weight x from (by unfold weight; fun_prop)))).mem_nhds connection_origin
  have hnear := P.eventually_stays_near
    (show Prod.fst ⁻¹' connection.domain ∈ 𝓝 (0 : Phase) from continuous_fst.continuousAt.eventually hdom)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [nhdsWithin_le_nhds hsmall,nhdsWithin_le_nhds hnear,self_mem_nhdsWithin]
    with r hr hdom' hpos t ht
  refine ⟨_,P.phase_deriv r t,?_⟩
  change 0 < r at hpos
  have he := acceleration_polynomial r (P.x₀ t) (P.v₀ t)
    (P.x₂ t+r • P.x₃ t) (P.v₂ t+r • P.v₃ t) (hdom' t ht)
  rw [dist_eq_norm]
  change ‖((P.phase r t).2, _) - ((P.phase r t).2,
    christoffelAcceleration connection.Γ (P.phase r t))‖ ≤ _
  change christoffelAcceleration connection.Γ (P.phase r t) = _ at he
  rw [he]
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,zero_le,
    max_eq_right,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hpos 5)]
  rw [max_eq_right (mul_nonneg (pow_nonneg hpos.le _) (norm_nonneg _)),mul_comm D]
  exact mul_le_mul_of_nonneg_left (hr t ht).le (pow_nonneg hpos.le 5)

/-- The actual short exponential stays within a uniform fifth-order
error of the polynomial phase when both start at the same phase. -/
theorem PolynomialPath.eventually_approximates_flow (P : PolynomialPath)
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) :
    ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, P.phase r 0 ∈ g.source ∧
      ∀ t ∈ I, dist (g.path (P.phase r 0) t) (P.phase r t) ≤ C*r^5 := by
  obtain ⟨C,hC,hres⟩ := P.eventually_residual
  obtain ⟨K,S,hS,hLip⟩ := christoffel_locallyLipschitz
    ((connection_smooth connection_origin).of_le (by decide))
  have h0 : Tendsto (fun r => P.phase r 0) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hpair : ContinuousAt (fun r : ℝ => (r,(0 : ℝ))) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h := P.phase_joint_continuous.continuousAt.comp hpair
    simpa [PolynomialPath.phase] using h.tendsto
  have hnear := h0.eventually (shortExponential_phase_stays_near g hS)
  have hsource := h0.eventually (g.source_open.mem_nhds g.rest_mem)
  let D := C*Real.exp K
  refine ⟨D,mul_pos hC (Real.exp_pos _),?_⟩
  filter_upwards [hres,nhdsWithin_le_nhds hnear,nhdsWithin_le_nhds hsource,
    nhdsWithin_le_nhds (P.eventually_stays_near hS),self_mem_nhdsWithin] with r hr hf hsrc hP hpos
  refine ⟨hsrc,?_⟩
  intro t ht
  have hder := g.follows (P.phase r 0) hsrc
  let W := spray (christoffelAcceleration connection.Γ)
  have hPder (s : ℝ) : HasDerivAt (P.phase r)
      ((P.phase r s).2,r^3 • force₂ (P.x₀ s) (P.v₀ s)+r^4 • force₃ (P.x₀ s) (P.v₀ s)) s :=
    P.phase_deriv r s
  have hbound (s : ℝ) (hs : s ∈ I) :
      dist ((P.phase r s).2,r^3 • force₂ (P.x₀ s) (P.v₀ s)+r^4 • force₃ (P.x₀ s) (P.v₀ s))
        (W (P.phase r s)) ≤ C*r^5 := by
    obtain ⟨d,hd,he⟩ := hr s hs
    rwa [hd.unique (hPder s)] at he
  have hh := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => W) (s := fun _ => S) (K := K) (δ := 0) (εf := 0) (εg := C*r^5)
    (fun _ _ => hLip)
    (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (fun _ _ => by simp [W])
    (fun s hs => hf s (Ico_subset_Icc_self hs))
    (fun s _ => (hPder s).continuousAt.continuousWithinAt)
    (fun s _ => (hPder s).hasDerivWithinAt)
    (fun s hs => hbound s (Ico_subset_Icc_self hs))
    (fun s hs => hP s (Ico_subset_Icc_self hs))
    (show dist (g.path (P.phase r 0) 0) (P.phase r 0) ≤ 0 by rw [g.initial _ hsrc,dist_self])
    t ht
  change 0 < r at hpos
  rw [zero_add,sub_zero] at hh
  apply hh.trans
  have hε : 0 ≤ C*r^5 := by positivity
  by_cases hk : (K : ℝ) = 0
  · rw [hk,gronwallBound_K0]
    simp only [zero_add]
    have hE : 1 ≤ Real.exp (K : ℝ) := by rw [hk,Real.exp_zero]
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_left ht.2 hε,
      mul_le_mul_of_nonneg_left hE hε]
  · rw [gronwallBound_of_K_ne_0 hk]
    simp only [zero_mul,zero_add]
    have hhK : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hk)
    have hExp : Real.exp ((K : ℝ)*t)-1 ≤ K*Real.exp K := by
      have H := Real.add_one_le_exp (-(K : ℝ))
      have H' := mul_le_mul_of_nonneg_right H (Real.exp_pos (K : ℝ)).le
      rw [← Real.exp_add] at H'
      simp only [neg_add_cancel,Real.exp_zero] at H'
      have H'' := Real.exp_le_exp.mpr (mul_le_of_le_one_right K.coe_nonneg ht.2)
      nlinarith only [H',H'']
    calc
      _ ≤ (C*r^5)/(K : ℝ)*(K*Real.exp K) := by gcongr
      _ = _ := by dsimp [D]; field_simp [hk]; ring

/-- The scaled radial endpoint has these second- and third-order
corrections, in the original coordinates of the warped metric. -/
def radial₂ (u : Point) : Point := (1/6 : ℝ) • force₂ u u
def radial₃ (u : Point) : Point := (1/12 : ℝ) • force₃ u u

private theorem force₂_line (u v : Point) (t : ℝ) : force₂ (t • u) v = t • force₂ u v := by
  ext j
  fin_cases j <;> simp [force₂,smul_eq_mul] <;> ring

private theorem force₃_line (u v : Point) (t : ℝ) : force₃ (t • u) v = t^2 • force₃ u v := by
  ext j
  fin_cases j <;> simp [force₃,smul_eq_mul] <;> ring

private def radialPath (u : Point) : PolynomialPath where
  x₀ t := t • u
  v₀ _ := u
  x₂ t := (t^3/6) • force₂ u u
  v₂ t := (t^2/2) • force₂ u u
  x₃ t := (t^4/12) • force₃ u u
  v₃ t := (t^3/3) • force₃ u u
  dx₀ t := by simpa using (hasDerivAt_id t).smul_const u
  dx₂ t := by
    have h := ((((hasDerivAt_id t).pow 3).div_const 6).smul_const (force₂ u u))
    convert h using 2
    norm_num
    ring
  dx₃ t := by
    have h := ((((hasDerivAt_id t).pow 4).div_const 12).smul_const (force₃ u u))
    convert h using 2
    norm_num
    ring
  dv₀ t := hasDerivAt_const t u
  dv₂ t := by
    rw [force₂_line]
    simpa using ((((hasDerivAt_id t).pow 2).div_const 2).smul_const (force₂ u u))
  dv₃ t := by
    rw [force₃_line]
    simpa using ((((hasDerivAt_id t).pow 3).div_const 3).smul_const (force₃ u u))

theorem eventually_radial_endpoint_expansion
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) (u : Point) :
    ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖g.endpoint (0,r • u) - (r • u+r^3 • radial₂ u+r^4 • radial₃ u)‖ ≤ C*r^5 := by
  obtain ⟨C,hC,h⟩ := (radialPath u).eventually_approximates_flow g
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with r hr
  have h₀ : (radialPath u).phase r 0 = (0,r • u) := by
    simp [PolynomialPath.phase,radialPath]
  have h₁ : ((radialPath u).phase r 1).1 = r • u+r^3 • radial₂ u+r^4 • radial₃ u := by
    simp [PolynomialPath.phase,radialPath,radial₂,radial₃,smul_add,smul_smul,pow_succ,mul_assoc,add_assoc]
  have H := hr.2 1 (by simp)
  rw [h₀,dist_eq_norm] at H
  have hfst := (norm_fst_le (g.path (0,r • u) 1-(radialPath u).phase r 1)).trans H
  simpa only [Prod.fst_sub,h₁,ShortExponential.endpoint] using hfst

end
end KKM.LorentzianWarpedRegression

#print axioms KKM.LorentzianWarpedRegression.PolynomialPath.eventually_approximates_flow

#print axioms KKM.LorentzianWarpedRegression.eventually_radial_endpoint_expansion
