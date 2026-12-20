import PlanarContactSelection
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Quadratic correction with two prescribed slopes and a third contact. -/

open Set Filter MeasureTheory
open scoped Topology

namespace KKM.QuadraticContactCorrection

noncomputable section

/-- The first divided difference, also defined at coincident nodes. -/
def averagedSlope (p : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, deriv p (a+u*(b-a))

/-- The second divided difference with the nodes `-s`, `s`, and `t`.
The integral applies at coincident nodes as well. -/
def dividedDifference (p : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    u * iteratedDeriv 2 p (-s+u*(s+v*(t-s)+s))

private theorem continuous_deriv₁ {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) : Continuous (deriv p) := by
  simpa only [iteratedDeriv_one] using hp.continuous_iteratedDeriv 1 (by norm_num : (1 : WithTop ℕ∞) ≤ 3)

private theorem continuous_deriv₂ {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) :
    Continuous (iteratedDeriv 2 p) :=
  hp.continuous_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))

private theorem hasDerivAt_deriv {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (t : ℝ) :
    HasDerivAt (deriv p) (iteratedDeriv 2 p t) t := by
  rw [show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have H := hp.differentiable_iteratedDeriv 1 (by norm_num : (1 : WithTop ℕ∞) < 3)
  rw [iteratedDeriv_one] at H
  exact (H t).hasDerivAt

private theorem mul_avg_eq_sub {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (a b : ℝ) :
    (b-a) * (∫ u in (0 : ℝ)..1, g (a+u*(b-a))) = f b - f a := by
  rw [← intervalIntegral.integral_const_mul]
  have H (u : ℝ) : HasDerivAt (fun u => f (a+u*(b-a)))
      ((b-a)*g (a+u*(b-a))) u := by
    have hl := ((hasDerivAt_id u).mul_const (b-a)).const_add a
    simpa only [id_eq,mul_one,Function.comp_def,mul_comm] using (h (a+u*(b-a))).comp u hl
  have hcont : Continuous (fun u : ℝ => (b-a)*g (a+u*(b-a))) := by fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => H u)
    (hcont.intervalIntegrable 0 1)
  simpa using hf

theorem averagedSlope_spec {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (a b : ℝ) :
    (b-a)*averagedSlope p a b = p b-p a :=
  mul_avg_eq_sub (fun x => ((hp.differentiable (by norm_num)) x).hasDerivAt)
    (continuous_deriv₁ hp) a b

private theorem averagedSlope_continuous {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) :
    Continuous (fun z : ℝ × ℝ => averagedSlope p z.1 z.2) := by
  unfold averagedSlope
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 1
  have h := continuous_deriv₁ hp
  unfold Function.uncurry
  fun_prop

private theorem inner_continuous {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => ∫ v in (0 : ℝ)..1,
      z.2 * iteratedDeriv 2 p (-z.1.1+z.2*(z.1.1+v*(z.1.2-z.1.1)+z.1.1))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 1
  have h := continuous_deriv₂ hp
  unfold Function.uncurry
  fun_prop

theorem dividedDifference_continuous {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) :
    Continuous (fun z : ℝ × ℝ => dividedDifference p z.1 z.2) := by
  unfold dividedDifference
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (inner_continuous hp) 0 1

private theorem dividedDifference_step {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (s t : ℝ) :
    (t-s)*dividedDifference p s t = averagedSlope p (-s) t-averagedSlope p (-s) s := by
  unfold dividedDifference averagedSlope
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
  · apply intervalIntegral.integral_congr
    intro u _
    have hd (b : ℝ) : HasDerivAt (fun b => deriv p (-s+u*(b+s)))
        (u*iteratedDeriv 2 p (-s+u*(b+s))) b := by
      have hl := (((hasDerivAt_id b).add_const s).const_mul u).const_add (-s)
      simpa only [id_eq,mul_one,mul_comm] using (hasDerivAt_deriv hp (-s+u*(b+s))).comp b hl
    have h := continuous_deriv₂ hp
    have hc : Continuous (fun b => u*iteratedDeriv 2 p (-s+u*(b+s))) := by fun_prop
    simpa only [sub_neg_eq_add] using mul_avg_eq_sub hd hc s t
  · have h := continuous_deriv₁ hp
    exact (show Continuous (fun u => deriv p (-s+u*(t- -s))) by fun_prop).intervalIntegrable _ _
  · have h := continuous_deriv₁ hp
    exact (show Continuous (fun u => deriv p (-s+u*(s- -s))) by fun_prop).intervalIntegrable _ _

/-- The second divided difference factors the interpolation residual at
all slopes, including both zeros of the quadratic factor. -/
theorem dividedDifference_spec {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (s t : ℝ) :
    p t-p (-s)-averagedSlope p (-s) s*(t+s) = (t^2-s^2)*dividedDifference p s t := by
  have h₁ := averagedSlope_spec hp (-s) t
  have h₂ := dividedDifference_step hp s t
  linear_combination -h₁ - (t+s)*h₂

/-- At either node the extended value is determined by the derivative of
the interpolation residual. -/
theorem dividedDifference_at_node {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    {s a : ℝ} (ha : a^2 = s^2) :
    deriv p a-averagedSlope p (-s) s = 2*a*dividedDifference p s a := by
  let g (t : ℝ) := p t-p (-s)-averagedSlope p (-s) s*(t+s)
  have hg : g a = 0 := by
    dsimp only [g]
    rw [dividedDifference_spec hp,ha,sub_self,zero_mul]
  have hd : HasDerivAt g (deriv p a-averagedSlope p (-s) s) a := by
    have hd₀ := ((hp.differentiable (by norm_num)) a).hasDerivAt
    have hd₁ := (((hasDerivAt_id a).add_const s).const_mul (averagedSlope p (-s) s))
    simpa only [g,mul_one,id_eq] using (hd₀.sub_const (p (-s))).sub hd₁
  have hc : Continuous (fun t => (t+a)*dividedDifference p s t) := by
    have h := (dividedDifference_continuous hp).comp ((show Continuous (fun _ : ℝ => s) from continuous_const).prodMk continuous_id)
    exact (continuous_id.add continuous_const).mul h
  have he : slope g a =ᶠ[𝓝[≠] a] (fun t => (t+a)*dividedDifference p s t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : t ≠ a := ht
    rw [slope_def_field,hg,sub_zero]
    dsimp only [g]
    rw [dividedDifference_spec hp,← ha,show t^2-a^2 = (t-a)*(t+a) by ring]
    field_simp [sub_ne_zero.mpr h]
    ring
  have hl := (hasDerivAt_iff_tendsto_slope.mp hd).congr' he
  have hl' : Tendsto (fun t => (t+a)*dividedDifference p s t) (𝓝[≠] a)
      (𝓝 ((a+a)*dividedDifference p s a)) := (hc.tendsto a).mono_left nhdsWithin_le_nhds
  have H := tendsto_nhds_unique hl hl'
  simpa only [← two_mul] using H

private theorem avg_at_zero (p : ℝ → ℝ) : averagedSlope p 0 0 = deriv p 0 := by
  simp [averagedSlope]

theorem dividedDifference_at_origin (p : ℝ → ℝ) :
    dividedDifference p 0 0 = iteratedDeriv 2 p 0/2 := by
  simp only [dividedDifference,sub_self,mul_zero,zero_add,add_zero,neg_zero]
  simp [intervalIntegral.integral_mul_const,integral_id,div_eq_mul_inv,mul_comm]

private theorem dividedDifference_collapsed {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    (t : ℝ) : dividedDifference p 0 t = KKM.PlanarContactSelection.extendedSlopeKernel p 0 t := by
  rcases eq_or_ne t 0 with rfl|ht
  · rw [dividedDifference_at_origin]
    simp [KKM.PlanarContactSelection.extendedSlopeKernel]
  · have h := dividedDifference_spec hp 0 t
    simp only [neg_zero,avg_at_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
    rw [KKM.PlanarContactSelection.extendedSlopeKernel,if_neg ht,KKM.PlanarContactSelection.slopeKernel,
      sub_zero,eq_div_iff (pow_ne_zero _ ht)]
    linear_combination -h

/-- The derivative with respect to the free node at the collapsed axis. -/
theorem dividedDifference_axis_deriv {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) :
    HasDerivAt (dividedDifference p 0) (iteratedDeriv 3 p 0/6) 0 := by
  rw [funext (dividedDifference_collapsed hp)]
  exact KKM.PlanarContactSelection.extendedSlopeKernel_deriv_diagonal hp 0

/-- A single comparison slope beats the whole shrinking band by a fixed
positive amount. -/
theorem strict_gap_on_band {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (h₃ : iteratedDeriv 3 p 0 ≠ 0) :
    ∃ t₀ : ℝ, ∃ γ > 0, ∃ ρ > 0, ∀ s t : ℝ, 0 < s → s < ρ → |t| ≤ s →
      dividedDifference p s t + γ < dividedDifference p s t₀ := by
  obtain ⟨⟨t₀,_,hgap⟩,_⟩ := KKM.PlanarContactSelection.diagonal_has_both_signs
    (dividedDifference_axis_deriv hp) (div_ne_zero h₃ (by norm_num)) (univ_mem : univ ∈ 𝓝 (0 : ℝ))
  let γ := (dividedDifference p 0 t₀-dividedDifference p 0 0)/3
  have hγ : 0 < γ := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hhi : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ),0),
      dividedDifference p z.1 z.2 < dividedDifference p 0 0 + γ :=
    (dividedDifference_continuous hp).continuousAt.eventually_lt
      continuousAt_const (lt_add_of_pos_right _ hγ)
  have hlower : ∀ᶠ s : ℝ in 𝓝 0, dividedDifference p 0 0 + 2*γ < dividedDifference p s t₀ := by
    have hh := (dividedDifference_continuous hp).comp
      (continuous_id.prodMk (show Continuous (fun _ : ℝ => t₀) from continuous_const))
    exact continuousAt_const.eventually_lt (hh.continuousAt (x := 0))
      (by change _ < dividedDifference p 0 t₀; dsimp [γ]; linarith)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hhi
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hlower
  refine ⟨t₀,γ,hγ,min δ ε,lt_min hδ hε,fun s t hs hρ ht => ?_⟩
  have H := hδ' (show (s,t) ∈ Metric.ball (0,0) δ by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hs]
    exact ⟨hρ.trans_le (min_le_left _ _),ht.trans_lt (hρ.trans_le (min_le_left _ _))⟩)
  have H' := hε' (show s ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
    exact hρ.trans_le (min_le_right _ _))
  change dividedDifference p s t < dividedDifference p 0 0 + γ at H
  change dividedDifference p 0 0 + 2*γ < dividedDifference p s t₀ at H'
  linarith only [H,H']

/-- The homogeneous quadratic that interpolates the two prescribed rays
and has no (y^2) term. -/
def interpolant (F : ℝ × ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  F (1,-s)*z.1^2 + averagedSlope (fun t => F (1,t)) (-s) s * z.1*(z.2+s*z.1)

def bandFactor (s : ℝ) (z : ℝ × ℝ) : ℝ := z.2^2-s^2*z.1^2

/-- The continuous divided difference on the space of nonzero directions.
The formula at the vertical direction uses the other slope chart. -/
def directionDifference (F : ℝ × ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 = 0 then F z/z.2^2 else dividedDifference (fun t => F (1,t)) s (z.2/z.1)

/-- The one free coefficient of the correction is the coefficient of the
quadratic vanishing on the two prescribed directions. -/
def correction (F : ℝ × ℝ → ℝ) (s c : ℝ) (z : ℝ × ℝ) : ℝ :=
  interpolant F s z+c*bandFactor s z

private theorem interpolant_continuous {F : ℝ × ℝ → ℝ} (hp : ContDiff ℝ 3 (fun t => F (1,t))) :
    Continuous (fun w : ℝ × (ℝ × ℝ) => interpolant F w.1 w.2) := by
  have hA : Continuous (fun w : ℝ × (ℝ × ℝ) => F (1,-w.1)) := hp.continuous.comp (by fun_prop)
  have hB : Continuous (fun w : ℝ × (ℝ × ℝ) => averagedSlope (fun t => F (1,t)) (-w.1) w.1) :=
    (averagedSlope_continuous hp).comp
      (show Continuous (fun w : ℝ × (ℝ × ℝ) => (-w.1,w.1)) by fun_prop)
  have hx : Continuous (fun w : ℝ × (ℝ × ℝ) => w.2.1) := by fun_prop
  have hy : Continuous (fun w : ℝ × (ℝ × ℝ) => w.2.2) := by fun_prop
  exact (hA.mul (hx.pow 2)).add ((hB.mul hx).mul (hy.add (continuous_fst.mul hx)))

theorem directionDifference_spec {F : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun t => F (1,t)))
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y)) (s : ℝ) (z : ℝ × ℝ) :
    F z-interpolant F s z = bandFactor s z*directionDifference F s z := by
  obtain ⟨x,y⟩ := z
  by_cases hx : x = 0
  · subst x
    simp only [interpolant,bandFactor,directionDifference,if_pos rfl,Prod.fst,Prod.snd,
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero]
    by_cases hy : y = 0
    · subst y
      have H := hhom 0 1 1
      simpa using H
    · field_simp [hy]
  · let p (t : ℝ) := F (1,t)
    let t := y/x
    let b := averagedSlope p (-s) s
    have hxy : x*t = y := by dsimp [t]; field_simp
    have hf : F (x,y) = x^2*p t := by
      simpa only [mul_one,hxy] using hhom x 1 t
    have h := dividedDifference_spec hp s t
    change p t-p (-s)-b*(t+s) = (t^2-s^2)*dividedDifference p s t at h
    simp only [interpolant,bandFactor,directionDifference,Prod.fst,Prod.snd,if_neg hx]
    change F (x,y)-(p (-s)*x^2+b*x*(y+s*x)) =
      (y^2-s^2*x^2)*dividedDifference p s t
    rw [hf,← hxy]
    linear_combination x^2*h

/-- The formula in the chart away from the two prescribed slopes,
including the vertical direction. -/
theorem directionDifference_eq_div {F : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun t => F (1,t)))
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y))
    {s : ℝ} {z : ℝ × ℝ} (h : bandFactor s z ≠ 0) :
    directionDifference F s z = (F z-interpolant F s z)/bandFactor s z :=
  (eq_div_iff h).mpr (by rw [mul_comm,← directionDifference_spec hp hhom])

theorem directionDifference_continuousAt {F : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun t => F (1,t)))
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y))
    {s : ℝ} {z : ℝ × ℝ} (hz : z ≠ 0) (hF : ContinuousAt F z) :
    ContinuousAt (fun w : ℝ × (ℝ × ℝ) => directionDifference F w.1 w.2) (s,z) := by
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun he => hz (Prod.ext hx he)
    have hd : bandFactor s z ≠ 0 := by simp [bandFactor,hx,hy]
    have H : Continuous (fun w : ℝ × (ℝ × ℝ) => bandFactor w.1 w.2) := by
      unfold bandFactor
      fun_prop
    have hclose : ∀ᶠ w : ℝ × (ℝ × ℝ) in 𝓝 (s,z), bandFactor w.1 w.2 ≠ 0 :=
      H.continuousAt.tendsto
        (isOpen_compl_singleton.mem_nhds (show bandFactor s z ∈ ({0} : Set ℝ)ᶜ from hd))
    have hc : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => (F w.2-interpolant F w.1 w.2)/bandFactor w.1 w.2)
        (s,z) :=
      ((hF.comp continuous_snd.continuousAt).sub (interpolant_continuous hp).continuousAt).div H.continuousAt hd
    exact hc.congr (hclose.mono fun w hw => (directionDifference_eq_div hp hhom hw).symm)
  · have hcont : Continuous (fun w : ℝ × (ℝ × ℝ) => w.2.1) := by fun_prop
    have hnear : ∀ᶠ w : ℝ × (ℝ × ℝ) in 𝓝 (s,z), w.2.1 ≠ 0 :=
      hcont.continuousAt.tendsto
        (isOpen_compl_singleton.mem_nhds (show z.1 ∈ ({0} : Set ℝ)ᶜ from hx))
    have H : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2/w.2.1)) (s,z) :=
      continuous_fst.continuousAt.prodMk
        ((continuous_snd.comp continuous_snd).continuousAt.div hcont.continuousAt hx)
    exact ((dividedDifference_continuous hp).continuousAt.comp (x := (s,z)) H).congr
      (hnear.mono fun w hw => (if_neg hw).symm)

private theorem directionDifference_scale {F : ℝ × ℝ → ℝ}
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y)) (s x y : ℝ)
    {a : ℝ} (ha : a ≠ 0) : directionDifference F s (a*x,a*y) = directionDifference F s (x,y) := by
  by_cases hx : x = 0
  · simp only [directionDifference,Prod.fst,Prod.snd,hx,mul_zero,if_pos rfl,if_true,hhom,mul_pow]
    rw [show F (0,a*y) = a^2*F (0,y) by simpa only [mul_zero] using hhom a 0 y]
    exact mul_div_mul_left _ _ (pow_ne_zero _ ha)
  · simp only [directionDifference,Prod.fst,Prod.snd,if_neg hx,if_neg (mul_ne_zero ha hx),
      mul_div_mul_left _ _ ha]

private def unitCircle : Set (ℝ × ℝ) := {z | z.1^2+z.2^2 = 1}

private theorem unitCircle_compact : IsCompact unitCircle := by
  have hclosed : IsClosed unitCircle := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed
  intro z hz
  have h : z.1^2+z.2^2 = 1 := hz
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  simp only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero]
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith only [h,sq_nonneg z.1,sq_nonneg z.2]

private theorem exists_max_direction {F : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun t => F (1,t)))
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y))
    (hF : ∀ z ≠ 0, ContinuousAt F z) (s : ℝ) :
    ∃ z ∈ unitCircle, ∀ w ≠ 0, directionDifference F s w ≤ directionDifference F s z := by
  have hcont : ContinuousOn (directionDifference F s) unitCircle := by
    intro z hz
    have hne : z ≠ 0 := by intro he; subst z; norm_num [unitCircle] at hz
    exact ((directionDifference_continuousAt hp hhom hne (hF z hne)).comp (x := z)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨z,hz,hmax⟩ := unitCircle_compact.exists_isMaxOn
    ⟨(1,0),by norm_num [unitCircle]⟩ hcont
  refine ⟨z,hz,?_⟩
  rintro ⟨x,y⟩ hn
  have hpos : 0 < x^2+y^2 := by
    by_contra! hh
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact hn (Prod.ext hx hy)
  let a := (Real.sqrt (x^2+y^2))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hw : (a*x,a*y) ∈ unitCircle := by
    change (a*x)^2+(a*y)^2=1
    rw [show (a*x)^2+(a*y)^2 = a^2*(x^2+y^2) by ring]
    dsimp [a]
    rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  exact (directionDifference_scale hhom s x y ha.ne').symm.trans_le (hmax hw)

private theorem correction_gap {F : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun t => F (1,t)))
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y))
    (s c : ℝ) (z : ℝ × ℝ) :
    correction F s c z-F z = bandFactor s z*(c-directionDifference F s z) := by
  unfold correction
  linear_combination -directionDifference_spec hp hhom s z

/-- A nonzero third slope derivative yields, for all sufficiently small
positive bands, a correction with two prescribed contacts and a third
contact strictly outside the band. Its strict negative set is exactly the
open band. The axis gap has a uniform quadratic lower bound. -/
theorem quadratic_correction {F : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun t => F (1,t)))
    (h₃ : iteratedDeriv 3 (fun t => F (1,t)) 0 ≠ 0)
    (hhom : ∀ a x y : ℝ, F (a*x,a*y) = a^2*F (x,y))
    (hF : ∀ z ≠ 0, ContinuousAt F z) :
    ∃ γ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ s : ℝ, 0 < s → s < ρ →
      ∃ (c : ℝ) (z : ℝ × ℝ), z.1^2+z.2^2 = 1 ∧ s*|z.1| < |z.2| ∧
        correction F s c (1,s) = F (1,s) ∧
        correction F s c (1,-s) = F (1,-s) ∧
        correction F s c z = F z ∧
        correction F s c (1,0)+γ*s^2 < F (1,0) ∧
        ∀ w : ℝ × ℝ, correction F s c w < F w ↔ |w.2| < s*|w.1| := by
  obtain ⟨t₀,γ,hγ,ρ,hρ,hcompare⟩ := strict_gap_on_band hp h₃
  refine ⟨γ,hγ,ρ,hρ,fun s hs hsρ => ?_⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_direction hp hhom hF s
  let c := directionDifference F s z
  have ht₀ : (1,t₀) ≠ (0 : ℝ × ℝ) := by
    intro he
    have H := congrArg Prod.fst he
    norm_num at H
  have hcompare' (t : ℝ) (ht : |t| ≤ s) :
      dividedDifference (fun x => F (1,x)) s t+γ < c := by
    have H := hmax (1,t₀) ht₀
    have HH := hcompare s t hs hsρ ht
    simp only [directionDifference,Prod.fst,Prod.snd,if_neg one_ne_zero,div_one] at H
    exact HH.trans_le H
  have hbetter (w : ℝ × ℝ) (hw : w ≠ 0) (hb : |w.2| ≤ s*|w.1|) :
      directionDifference F s w+γ < c := by
    have hx : w.1 ≠ 0 := by
      intro hx
      have hy : w.2 = 0 := by simpa only [hx,abs_zero,mul_zero,abs_nonpos_iff] using hb
      exact hw (Prod.ext hx hy)
    have ht : |w.2/w.1| ≤ s := by
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hx)]
      exact hb
    simpa only [directionDifference,if_neg hx] using hcompare' (w.2/w.1) ht
  have hz' : z ≠ 0 := by intro he; subst z; norm_num [unitCircle] at hz
  have hfar : s*|z.1| < |z.2| := by
    by_contra! hb
    have H := hbetter z hz' hb
    change c+γ < c at H
    linarith
  have htouch {w : ℝ × ℝ} (hw : bandFactor s w = 0) : correction F s c w = F w := by
    apply sub_eq_zero.mp
    rw [correction_gap hp hhom,hw,zero_mul]
  refine ⟨c,z,hz,hfar,htouch ?_,htouch ?_,?_,?_,?_⟩
  · simp [bandFactor]
  · simp [bandFactor]
  · apply sub_eq_zero.mp
    rw [correction_gap hp hhom]
    change bandFactor s z*(c-c) = 0
    rw [sub_self,mul_zero]
  · have H := hcompare' 0 (by simpa using hs.le)
    have hg := correction_gap hp hhom s c (1,0)
    simp only [bandFactor,Prod.fst,Prod.snd,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),
      zero_sub,directionDifference,if_neg one_ne_zero,zero_div] at hg
    have hh := mul_lt_mul_of_pos_right H (sq_pos_of_pos hs)
    linarith only [hg,hh]
  · intro w
    by_cases hw : w = 0
    · subst w
      have h := htouch (w := (0 : ℝ × ℝ)) (by simp [bandFactor])
      simp [h]
    have hNonNeg : 0 ≤ c-directionDifference F s w := sub_nonneg.mpr (hmax w hw)
    have hgap := correction_gap hp hhom s c w
    constructor
    · intro H
      have hneg : bandFactor s w < 0 := by
        by_contra! hn
        linarith only [H,hgap,mul_nonneg hn hNonNeg]
      have hsq : |w.2|^2 < (s*|w.1|)^2 := by
        rw [sq_abs,mul_pow,sq_abs]
        exact sub_neg.mp hneg
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    · intro H
      have hb := hbetter w hw H.le
      have hpos : 0 < c-directionDifference F s w := by linarith only [hb,hγ]
      have hsq := (sq_lt_sq₀ (abs_nonneg w.2) (show 0 ≤ s*|w.1| by positivity)).mpr H
      rw [sq_abs,mul_pow,sq_abs] at hsq
      have hneg : bandFactor s w < 0 := sub_neg.mpr hsq
      exact sub_neg.mp (hgap.trans_lt (mul_neg_of_neg_of_pos hneg hpos))

#print axioms dividedDifference_spec
#print axioms dividedDifference_at_node
#print axioms dividedDifference_axis_deriv
#print axioms directionDifference_continuousAt
#print axioms quadratic_correction

end

end KKM.QuadraticContactCorrection
