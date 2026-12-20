import SprayAffineReduction
import ProjectiveStraightChart
import AffineHullTrapping

/-! Short-segment images and finite hull stages under a projective change of spray. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff Interval NNReal

namespace KKM.SprayProjectiveReparametrization

open ShortGeodesicChart GaussLemma AffineHullTrapping HullInterpolation CovariantJacobi
open ShortHullTrapping

noncomputable section

private abbrev Time := Icc (0 : ℝ) 1

open private primitive primitive_zero primitive_deriv from ProjectiveStraightChart

private def speedBound : ℝ := Real.exp 1 / Real.exp (-1)

private theorem speedBound_pos : 0 < speedBound := div_pos (Real.exp_pos _) (Real.exp_pos _)

private structure TimeChange (q : ℝ → ℝ) where
  clock : ℝ → ℝ
  speed : ℝ → ℝ
  clock_zero : clock 0 = 0
  clock_one : clock 1 = 1
  onto : clock '' Time = Time
  speed_pos : ∀ t ∈ Time, 0 < speed t
  speed_le : ∀ t ∈ Time, speed t ≤ speedBound
  inv_speed_le : ∀ t ∈ Time, (speed t)⁻¹ ≤ speedBound
  clock_deriv : ∀ t ∈ Time, HasDerivAt clock (speed t)⁻¹ t
  speed_deriv : ∀ t ∈ Time, HasDerivAt speed (-q t * speed t) t

/-- An integrating factor normalizes the new time on the entire closed
interval. The reciprocal speed is bounded even for the stationary path. -/
private def timeChange {q : ℝ → ℝ} (hC : ContinuousOn q Time)
    (hq : ∀ t ∈ Time, |q t| ≤ 1) : TimeChange q := by
  let w (t : ℝ) := Real.exp (primitive q t)
  have hw : ContinuousOn w Time := fun t ht =>
    (primitive_deriv hC ht).exp.continuousAt.continuousWithinAt
  have hwpos (t : ℝ) : 0 < w t := Real.exp_pos _
  have hwb (t : ℝ) (ht : t ∈ Time) : Real.exp (-1) ≤ w t ∧ w t ≤ Real.exp 1 := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := (1 : ℝ))
      (f := fun s => q (projIcc 0 1 zero_le_one s))
      (fun s _ => by simpa only [Real.norm_eq_abs] using hq _ (Subtype.property _))
    have hP : |primitive q t| ≤ 1 := by
      exact (by simpa only [primitive,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1,one_mul]
        using H : |primitive q t| ≤ t).trans ht.2
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hP).1,Real.exp_le_exp.mpr (abs_le.mp hP).2⟩
  let c := primitive w 1
  have hc : Real.exp (-1) ≤ c ∧ c ≤ Real.exp 1 := by
    have hW : Continuous (fun s : ℝ => w (projIcc 0 1 zero_le_one s : ℝ)) :=
      hw.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun _ => Subtype.property _)
    have h₁ := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show (0 : ℝ) ≤ 1 by norm_num)
      ((continuous_const : Continuous (fun _ : ℝ => Real.exp (-1))).intervalIntegrable 0 1)
      (hW.intervalIntegrable 0 1) (fun s _ => (hwb _ (Subtype.property _)).1)
    have h₂ := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show (0 : ℝ) ≤ 1 by norm_num)
      (hW.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      (fun s _ => (hwb _ (Subtype.property _)).2)
    exact ⟨by simpa [c,primitive,intervalIntegral.integral_const] using h₁,
      by simpa [c,primitive,intervalIntegral.integral_const] using h₂⟩
  have hcp : 0 < c := (Real.exp_pos _).trans_le hc.1
  let clock (t : ℝ) := primitive w t / c
  let speed (t : ℝ) := c / w t
  have h0 : clock 0 = 0 := by simp [clock,primitive_zero]
  have h1 : clock 1 = 1 := div_self hcp.ne'
  have hclock (t : ℝ) (ht : t ∈ Time) : HasDerivAt clock (speed t)⁻¹ t := by
    simpa only [clock, speed, inv_div] using (primitive_deriv hw ht).div_const c
  have hspeed (t : ℝ) (ht : t ∈ Time) : HasDerivAt speed (-q t * speed t) t := by
    have H := (hasDerivAt_const t c).div ((primitive_deriv hC ht).exp) (hwpos t).ne'
    convert H using 1
    · dsimp [speed,w]
      field_simp
      ring
  have hPos (t : ℝ) : 0 < speed t := div_pos hcp (hwpos t)
  have hCont : ContinuousOn clock Time := fun t ht => (hclock t ht).continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1) hCont
    (fun t ht => (hclock t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ => inv_pos.mpr (hPos t))
  refine ⟨clock,speed,h0,h1,?_,fun t _ => hPos t,?_,?_,hclock,hspeed⟩
  · have H : clock '' Time = Icc (clock 0) (clock 1) := by
      apply Subset.antisymm
      · rintro _ ⟨t,ht,rfl⟩
        exact ⟨mono.monotoneOn (by norm_num) ht ht.1,mono.monotoneOn ht (by norm_num) ht.2⟩
      · exact intermediate_value_Icc zero_le_one hCont
    simpa only [h0,h1] using H
  · intro t ht
    calc
      speed t ≤ Real.exp 1 / w t := div_le_div_of_nonneg_right hc.2 (hwpos t).le
      _ ≤ speedBound := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (hwb t ht).1
  · intro t ht
    rw [show (speed t)⁻¹ = w t / c from inv_div _ _]
    calc
      w t / c ≤ Real.exp 1 / c := div_le_div_of_nonneg_right (hwb t ht).2 hcp.le
      _ ≤ speedBound := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hc.1

section Reparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def rescale (k : ℝ) (z : E × E) : E × E := (z.1,k • z.2)

private theorem rescale_near (p : E) {U : Set (E × E)} (hU : U ∈ 𝓝 (p,0)) :
    ∀ᶠ z in 𝓝 (p,(0 : E)), ∀ k ∈ Icc 0 speedBound, rescale k z ∈ U := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  let R := min r (r/speedBound)
  have hR : 0 < R := lt_min hr (div_pos hr speedBound_pos)
  filter_upwards [ball_mem_nhds (p,(0 : E)) hR] with z hz k hk
  apply hrU
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at hz ⊢
  refine ⟨hz.1.trans_le (min_le_left _ _),?_⟩
  have H : ‖z.2‖ < r/speedBound := hz.2.trans_le (min_le_right _ _)
  rw [rescale,norm_smul,Real.norm_of_nonneg hk.1]
  calc
    k*‖z.2‖ ≤ speedBound*‖z.2‖ := mul_le_mul_of_nonneg_right hk.2 (norm_nonneg _)
    _ < r := by linarith only [(lt_div_iff₀ speedBound_pos).mp H]

private theorem rescale_phase_deriv {A : E × E → E} {Γ : Symbols E} {γ : ℝ → E × E}
    {q : ℝ → ℝ} (s : TimeChange q)
    (hγ : ∀ t ∈ Time, HasDerivWithinAt γ (spray A (γ t)) Time t)
    (hA : ∀ t ∈ Time, A (γ t) = christoffelAcceleration Γ (γ t) + q t • (γ t).2)
    (t : ℝ) (ht : t ∈ Time) :
    HasDerivWithinAt (fun t => rescale (s.speed t) (γ t))
      ((s.speed t)⁻¹ • spray (christoffelAcceleration Γ) (rescale (s.speed t) (γ t))) Time t := by
  let k := s.speed t
  have hk : k ≠ 0 := (s.speed_pos t ht).ne'
  have hx := (fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  have hv := (snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  have h := hx.prodMk (((s.speed_deriv t ht).hasDerivWithinAt (s := Time)).smul hv)
  convert h using 1
  change (k⁻¹ • (k • (γ t).2), k⁻¹ • -(Γ (γ t).1 (k • (γ t).2) (k • (γ t).2))) =
    ((γ t).2,k • A (γ t)+(-q t*k) • (γ t).2)
  rw [hA t ht]
  simp only [map_smul,smul_apply,christoffelAcceleration,smul_add,smul_neg,smul_smul]
  rw [inv_mul_cancel₀ hk,one_smul,← mul_assoc k⁻¹ k k,inv_mul_cancel₀ hk,one_mul]
  congr 1
  module


variable [CompleteSpace E]

/-- With pointwise radial difference, the selected short endpoint solutions
have the same entire segment image. -/
theorem eventually_segment_image_eq {A : E × E → E} {Γ : Symbols E} {p : E}
    (g : ShortExponential A p) (g' : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 1 Γ p) {q : E × E → ℝ} {U : Set (E × E)}
    (hU : U ∈ 𝓝 (p,(0 : E))) (hCont : ContinuousOn q U)
    (hq : ∀ z ∈ U, |q z| ≤ 1)
    (hEq : ∀ z ∈ U, A z = christoffelAcceleration Γ z + q z • z.2) :
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
      g.segment ab '' Time = g'.segment ab '' Time := by
  obtain ⟨K,S,hS,hL⟩ := christoffel_locallyLipschitz hΓ
  let O := {z ∈ g'.endpointChart.source ∩ g'.source | ∀ t ∈ Time, g'.path z t ∈ S}
  have hO : O ∈ 𝓝 (p,(0 : E)) :=
    inter_mem (inter_mem (g'.endpointChart.open_source.mem_nhds g'.endpointChart_rest_mem)
      (g'.source_open.mem_nhds g'.rest_mem)) (shortExponential_phase_stays_near g' hS)
  have hp : ∀ᶠ z in 𝓝 (p,(0 : E)), ∃ z' ∈ g'.endpointChart.source,
      z'.1 = z.1 ∧ g'.endpoint z' = g.endpoint z ∧
        (fun t => (g.path z t).1) '' Time = (fun t => (g'.path z' t).1) '' Time := by
    filter_upwards [g.source_open.mem_nhds g.rest_mem,rescale_near p hO,
      shortExponential_phase_stays_near g hU,
      shortExponential_phase_stays_near g (rescale_near p hS)] with z hz hInit hStay hStayScaled
    let γ := g.path z
    let f (t : ℝ) := q (γ t)
    have hγ (t : ℝ) (ht : t ∈ Time) := g.follows z hz t ht
    have hf : ContinuousOn f Time :=
      hCont.comp (fun t ht => (hγ t ht).continuousWithinAt) hStay
    let s := timeChange hf (fun t ht => hq _ (hStay t ht))
    let z' := rescale (s.speed 0) z
    have hs₀ : (0 : ℝ) ∈ Time := by norm_num
    have hs₁ : (1 : ℝ) ∈ Time := by norm_num
    have hz' : z' ∈ O := hInit _ ⟨(s.speed_pos 0 hs₀).le,s.speed_le 0 hs₀⟩
    have hm : MapsTo s.clock Time Time := fun t ht =>
      s.onto ▸ mem_image_of_mem s.clock ht
    let γ₁ (t : ℝ) := rescale (s.speed t) (γ t)
    let γ₂ (t : ℝ) := g'.path z' (s.clock t)
    let W (t : ℝ) (w : E × E) := (s.speed t)⁻¹ • spray (christoffelAcceleration Γ) w
    have hγ₁ (t : ℝ) (ht : t ∈ Time) : HasDerivWithinAt γ₁ (W t (γ₁ t)) Time t :=
      rescale_phase_deriv s hγ (fun t ht => hEq (γ t) (hStay t ht)) t ht
    have hγ₂ (t : ℝ) (ht : t ∈ Time) : HasDerivWithinAt γ₂ (W t (γ₂ t)) Time t := by
      exact (g'.follows z' hz'.1.2 (s.clock t) (hm ht)).scomp t
        (s.clock_deriv t ht).hasDerivWithinAt hm
    have hL' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        LipschitzOnWith (⟨speedBound,speedBound_pos.le⟩*K) (W t) S := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have hs : t ∈ Time := Ico_subset_Icc_self ht
      simp only [W,dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr (s.speed_pos t hs).le),NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hL.dist_le_mul u hu v hv)
        (inv_nonneg.mpr (s.speed_pos t hs).le)).trans (by
          rw [← mul_assoc]
          gcongr
          exact s.inv_speed_le t hs)
    have hstart : γ₁ 0 = γ₂ 0 := by
      simp only [γ₁,γ₂,γ,g.initial z hz,s.clock_zero,g'.initial z' hz'.1.2,z']
    have H : EqOn γ₁ γ₂ Time :=
      ODE_solution_unique_of_mem_Icc_right (v := W) (s := fun _ => S) hL'
        (fun t ht => (hγ₁ t ht).continuousWithinAt)
        (fun t ht => (hγ₁ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => hStayScaled t (Ico_subset_Icc_self ht) _
          ⟨(s.speed_pos t (Ico_subset_Icc_self ht)).le,s.speed_le t (Ico_subset_Icc_self ht)⟩)
        (fun t ht => (hγ₂ t ht).continuousWithinAt)
        (fun t ht => (hγ₂ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => hz'.2 _ (hm (Ico_subset_Icc_self ht)))
        hstart
    have Hpos (t : ℝ) (ht : t ∈ Time) : (g.path z t).1 = (g'.path z' (s.clock t)).1 := by
      have h := congrArg (fun b : E × E => b.1) (H ht)
      exact h
    refine ⟨z',hz'.1.1,rfl,?_,?_⟩
    · simpa only [ShortExponential.endpoint,s.clock_one] using (Hpos 1 hs₁).symm
    · rw [image_congr Hpos,← image_image (fun t => (g'.path z' t).1) s.clock,s.onto]
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    g'.segmentDomain_open.mem_nhds g'.segmentDomain_base,
    (inverse_tendsto_rest g).eventually hp] with ab hab hab' h
  let z := g.endpointChart.symm ab
  obtain ⟨z',hd',hx,hy,htrace⟩ := h
  have hEnd : g'.endpointChart z' = ab := by
    rw [g'.endpointChart_apply]
    rw [hx,hy]
    exact (g.endpointChart_apply _).symm.trans (g.endpointChart.right_inv hab.1.1)
  have hInv := g'.endpointChart.left_inv hd'
  rw [hEnd] at hInv
  refine ⟨hab,hab',?_⟩
  change (fun t => (g.path z t).1) '' Time =
    (fun t => (g'.path (g'.endpointChart.symm ab) t).1) '' Time
  rwa [hInv]

end Reparametrization


section RadialContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {U : Set E} {q : E × E → ℝ}

/-- Degree-one homogeneity and smoothness in the nonzero directions give
continuity at rest, locally uniformly in position. -/
theorem continuousAt_radial (hU : IsOpen U)
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContinuousAt q (x,v))
    (hh : ∀ x ∈ U, ∀ r v, q (x,r • v) = r * q (x,v))
    {p : E} (hp : p ∈ U) (v : E) : ContinuousAt q (p,v) := by
  by_cases hv : v = 0
  · subst v
    have qzero (x : E) (hx : x ∈ U) : q (x,0) = 0 := by simpa using hh x hx 0 0
    let S := sphere (0 : E) 1
    have hn (w : E) (hw : w ∈ S) : w ≠ 0 := by
      have h : ‖w‖ = 1 := by simpa [S,mem_sphere,dist_zero_right] using hw
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    obtain ⟨C,hC⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
      (f := fun v => |q (p,v)|)
      (fun w hw => ((hs p hp w (hn w hw)).comp (continuous_const.prodMk continuous_id).continuousAt).abs.continuousWithinAt)
    let M := max (C+1) 1
    have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
    have hUniform : ∀ᶠ x in 𝓝 p, ∀ w ∈ S, |q (x,w)| < M := by
      apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
      intro w hw
      apply ((hs p hp w (hn w hw)).abs.tendsto.eventually_lt_const _)
      exact (hC (mem_image_of_mem _ hw)).trans_lt ((lt_add_one C).trans_le (le_max_left _ _))
    rw [ContinuousAt,qzero p hp]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hVel : ∀ᶠ z : E × E in 𝓝 (p,0), ‖z.2‖ < ε/M := by
      have H := (continuous_snd.continuousAt (x := (p,(0 : E)))).tendsto.eventually
        (show ∀ᶠ v in 𝓝 (0 : E), v ∈ ball (0 : E) (ε/M) from ball_mem_nhds _ (div_pos hε hM))
      simpa only [mem_ball,dist_zero_right] using H
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hU.mem_nhds hp),
      continuous_fst.continuousAt.tendsto.eventually hUniform,hVel] with z hz hu hsmall
    rw [Real.dist_eq,sub_zero]
    by_cases hzv : z.2 = 0
    · rw [show z = (z.1,0) from Prod.ext rfl hzv,qzero _ hz,abs_zero]
      exact hε
    · let w := ‖z.2‖⁻¹ • z.2
      have hP := norm_pos_iff.mpr hzv
      have hw : w ∈ S := by
        simp [S,w,mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hP.le),hP.ne']
      have he : ‖z.2‖ • w = z.2 := by simp [w,smul_smul,hP.ne']
      have hval : q z = ‖z.2‖ * q (z.1,w) := by
        simpa only [he,Prod.eta] using hh z.1 hz ‖z.2‖ w
      rw [hval,abs_mul,abs_of_nonneg hP.le]
      exact (mul_lt_mul_of_pos_left (hu w hw) hP).trans ((lt_div_iff₀ hM).mp hsmall)
  · exact hs p hp v hv

end RadialContinuity

section HullStages

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

/-- A common trap for two projectively related endpoint charts. -/
structure ImageTrap {A B : E × E → E} {p : E}
    (g : ShortExponential A p) (g' : ShortExponential B p) (N : Set E) : Prop where
  domains : ∀ x ∈ N, ∀ y ∈ N, (x,y) ∈ g.segmentDomain ∧ (x,y) ∈ g'.segmentDomain
  images : ∀ x ∈ N, ∀ y ∈ N, g.segment (x,y) '' Time = g'.segment (x,y) '' Time
  stays : ∀ x ∈ N, ∀ y ∈ N, g'.segment (x,y) '' Time ⊆ N

/-- Use an affine trapping ball small enough that all endpoint pairs are in
the region of agreement of segment images. -/
theorem exists_imageTrap {A : E × E → E} {Γ : Symbols E} {p : E}
    (e : E ≃L[ℝ] F) (g : ShortExponential A p) (g' : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 1 Γ p)
    (h : ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
      g.segment ab '' Time = g'.segment ab '' Time) :
    ∃ N ∈ 𝓝 p, IsCompact N ∧ ImageTrap g g' N := by
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨R,hR,hTrap⟩ := exists_common_trapping_balls e g' g' hΓ (inter_mem hV hW)
  obtain ⟨hN,hsub,hK,hstay,_⟩ := hTrap R hR le_rfl
  refine ⟨_,hN,hK,⟨?_,?_,?_⟩⟩
  · intro x hx y hy
    have H := hVW (show (x,y) ∈ V ×ˢ W from ⟨(hsub hx).1,(hsub hy).2⟩)
    exact ⟨H.1,H.2.1⟩
  · intro x hx y hy
    exact (hVW (show (x,y) ∈ V ×ˢ W from ⟨(hsub hx).1,(hsub hy).2⟩)).2.2
  · rintro x hx y hy _ ⟨t,ht,rfl⟩
    exact (hstay (x,y) hx hy).2.2 t ht |>.1

open scoped unitInterval in
/-- A finite stage of the ordinary short-segment hull. -/
noncomputable def shortStage {A : E × E → E} {p : E} (g : ShortExponential A p)
    (G : Set E) (n : ℕ) : Set E := by
  classical
  exact HullStageDescent.stage
    (fun x y t => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x) G n

/-- Stage agreement follows from equality of the segment images inside the trap. -/
theorem shortStage_eq_of_imageTrap {A B : E × E → E} {p : E}
    {g : ShortExponential A p} {g' : ShortExponential B p} {N G : Set E}
    (hN : ImageTrap g g' N) (hG : G ⊆ N) (n : ℕ) :
    shortStage g G n = shortStage g' G n ∧ shortStage g G n ⊆ N := by
  classical
  induction n with
  | zero => exact ⟨rfl,hG⟩
  | succ n ih =>
    obtain ⟨he,hsub⟩ := ih
    have hJoin (x y : E) (hx : x ∈ shortStage g G n) (hy : y ∈ shortStage g G n) :
        (x,y) ∈ g.segmentDomain ∧ (x,y) ∈ g'.segmentDomain ∧
          g.segment (x,y) '' Time = g'.segment (x,y) '' Time :=
      ⟨(hN.domains x (hsub hx) y (hsub hy)).1,(hN.domains x (hsub hx) y (hsub hy)).2,
        hN.images x (hsub hx) y (hsub hy)⟩
    have fwd {w : E} : w ∈ shortStage g G n → w ∈ shortStage g' G n := by rw [he]; exact id
    have bwd {w : E} : w ∈ shortStage g' G n → w ∈ shortStage g G n := by rw [he]; exact id
    refine ⟨?_,?_⟩
    · apply Subset.antisymm
      · rintro _ (hx | ⟨x,hx,y,hy,t,rfl⟩)
        · exact Or.inl (fwd hx)
        · obtain ⟨hd,hd',hi⟩ := hJoin x y hx hy
          have H := mem_image_of_mem (g.segment (x,y)) t.property
          rw [hi] at H
          obtain ⟨s,hs,hs'⟩ := H
          exact Or.inr ⟨x,fwd hx,y,fwd hy,⟨s,hs⟩,by simp only [hd,hd',if_pos,Subtype.coe_mk,hs']⟩
      · rintro _ (hx | ⟨x,hx,y,hy,t,rfl⟩)
        · exact Or.inl (bwd hx)
        · obtain ⟨hd,hd',hi⟩ := hJoin x y (bwd hx) (bwd hy)
          have H := mem_image_of_mem (g'.segment (x,y)) t.property
          rw [← hi] at H
          obtain ⟨s,hs,hs'⟩ := H
          exact Or.inr ⟨x,bwd hx,y,bwd hy,⟨s,hs⟩,
            by simp only [hd,hd',if_pos,Subtype.coe_mk,hs']⟩
    · rintro _ (hx | ⟨x,hx,y,hy,t,rfl⟩)
      · exact hsub hx
      · obtain ⟨hd,_,hi⟩ := hJoin x y hx hy
        have H := mem_image_of_mem (g.segment (x,y)) t.property
        rw [hi] at H
        simpa only [hd,if_pos] using hN.stays x (hsub hx) y (hsub hy) H

theorem shortHull_eq_of_imageTrap {A B : E × E → E} {p : E}
    {g : ShortExponential A p} {g' : ShortExponential B p} {N G : Set E}
    (hN : ImageTrap g g' N) (hG : G ⊆ N) :
    shortHull g G = shortHull g' G :=
  iUnion_congr (fun n => (shortStage_eq_of_imageTrap hN hG n).1)

end HullStages


section Representative

open SprayAffineReduction SprayScaledEndpoints

private abbrev Aux := EuclideanSpace ℝ (Fin 3)

abbrev euclideanCoordinates : Coord3 ≃L[ℝ] Aux :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- The smooth representative gives an image agreement neighborhood at
every point in the chart, including the zero-velocity part of each path. -/
theorem representative_eventually_segment_image_eq {A : Coord3 × Coord3 → Coord3}
    {U : Set Coord3} (hU : IsOpen U) (R : AffineRepresentative A U)
    {p : Coord3} (hp : p ∈ U) (g : ShortExponential A p)
    (g' : ShortExponential (christoffelAcceleration R.symbols) p) :
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
      g.segment ab '' Time = g'.segment ab '' Time := by
  have hr (x : Coord3) (hx : x ∈ U) (v : Coord3) : ContinuousAt R.radial (x,v) :=
    continuousAt_radial hU (fun x hx v hv => (R.smooth_radial x hx v hv).continuousAt)
      R.radial_homogeneous hx v
  have hQ0 : R.radial (p,0) = 0 := by simpa using R.radial_homogeneous p hp 0 0
  let N := {z : Coord3 × Coord3 | z.1 ∈ U ∧ |R.radial z| ≤ 1}
  have hAbs : ∀ᶠ z in 𝓝 (p,(0 : Coord3)), |R.radial z| < 1 :=
    (hr p hp 0).abs.tendsto.eventually_lt_const (by rw [hQ0,abs_zero]; norm_num)
  have hN : N ∈ 𝓝 (p,0) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hU.mem_nhds hp),hAbs] with z hz hq
    exact ⟨hz,hq.le⟩
  exact eventually_segment_image_eq g g' ((R.smooth_symbols p hp).of_le (by simp)) hN
    (fun z hz => (hr z.1 hz.1 z.2).continuousWithinAt) (fun z hz => hz.2)
    (fun z hz => R.acceleration z.1 hz.1 z.2)

/-- On a single compact neighborhood both selected interpolators generate
the same finite stages and the same ordinary hull. -/
theorem representative_common_trap {A : Coord3 × Coord3 → Coord3}
    {U : Set Coord3} (hU : IsOpen U) (R : AffineRepresentative A U)
    {p : Coord3} (hp : p ∈ U) (g : ShortExponential A p)
    (g' : ShortExponential (christoffelAcceleration R.symbols) p) :
    ∃ N ∈ 𝓝 p, IsCompact N ∧ ImageTrap g g' N :=
  exists_imageTrap euclideanCoordinates g g' ((R.smooth_symbols p hp).of_le (by simp))
    (representative_eventually_segment_image_eq hU R hp g g')

theorem representative_compact_hulls {A : Coord3 × Coord3 → Coord3}
    {U : Set Coord3} (hU : IsOpen U) (R : AffineRepresentative A U)
    {p : Coord3} (hp : p ∈ U) (g : ShortExponential A p)
    (g' : ShortExponential (christoffelAcceleration R.symbols) p)
    (hc : ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (p,p),
      IsCompact (shortHull g ({p,ab.1,ab.2} : Set Coord3))) :
    ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (p,p),
      IsCompact (shortHull g' ({p,ab.1,ab.2} : Set Coord3)) := by
  obtain ⟨N,hN,_,hTrap⟩ := representative_common_trap hU R hp g g'
  have hpN := mem_of_mem_nhds hN
  filter_upwards [hc,show N ×ˢ N ∈ 𝓝 (p,p) from prod_mem_nhds hN hN] with ab hC hEnds
  have hG : ({p,ab.1,ab.2} : Set Coord3) ⊆ N := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact hpN
    · exact hEnds.1
    · exact hEnds.2
  rwa [← shortHull_eq_of_imageTrap hTrap hG]

end Representative

#print axioms eventually_segment_image_eq
#print axioms shortStage_eq_of_imageTrap
#print axioms representative_compact_hulls

end
end KKM.SprayProjectiveReparametrization

