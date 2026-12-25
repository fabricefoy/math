import CoupledQuarticNonclosed

/-! The midpoint sign and the three edge barriers for the coupled quartic. -/

open Set Filter ContinuousLinearMap
open scoped Topology unitInterval

namespace KKM.CoupledQuarticSpray

open KKM.ShortGeodesicChart KKM.HullInterpolation KKM.AffineMidpointExpansion KKM.GaussLemma
open private homogeneous_bounds from CoupledQuarticRegularity
open private ev horizontal_speed acceleration_at_zero force_at_horizontal from CoupledQuarticCurvature
open private objectiveCovector_apply from CoupledQuarticNonclosed

noncomputable section

private def planarSine (x y : ℝ) : ℝ := 2*x*y/(x^2+y^2)

private def planarGap (a x y : ℝ) : ℝ :=
  horizontalQuadratic a (horizontal x y) - a * reProfile (horizontal x y)

private theorem planarGap_eq (a x y : ℝ) :
    planarGap a x y = 2*a*(x^2+y^2)*(planarSine x y - 1/8)*(planarSine x y - 1/4) := by
  by_cases hs : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    subst x; subst y
    norm_num [planarGap,horizontalQuadratic,reProfile,horizontal_speed,horizontal,planarSine]
  · unfold planarGap horizontalQuadratic reProfile planarSine
    rw [horizontal_speed]
    simp only [
      horizontal,Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

theorem coupled_midpoint_gap (a x y : ℝ) (hs : 2*x*y = (3/16)*(x^2+y^2)) :
    planarGap a x y = -a*(x^2+y^2)/128 := by
  rw [planarGap_eq]
  by_cases h : x^2+y^2 = 0
  · rw [h]; ring
  rw [planarSine, (div_eq_iff h).mpr hs]
  ring

private theorem abs_planarSine_le (x y : ℝ) : |planarSine x y| ≤ 1 := by
  by_cases h : x^2+y^2 = 0
  · simp [planarSine,h]
  have hp : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [planarSine,abs_div,abs_of_pos hp,div_le_one hp,abs_le]
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]

/-- The gap vanishes on a generator direction and has a bound linear in the
derivative of the corresponding affine slack. The two possible roots cover
all three edges of the chosen triangle. -/
theorem coupled_edge_gap_bound {a m k : ℝ} (ha : 0 ≤ a)
    (hk : k = 1/8 ∨ k = 1/4) (hm : 2*m = k*(1+m^2)) (x y : ℝ) :
    |planarGap a x y| ≤
      2*a*(1+ (1/4 : ℝ))*(|2-k*m| +|k|)*|y-m*x| *(|x| +|y|) := by
  let j : ℝ := 3/8-k
  have hj : |j| ≤ (1/4 : ℝ) := by
    rcases hk with h|h <;> norm_num [j,h, abs_of_nonneg]
  have hg : planarGap a x y =
      2*a*((y-m*x)*((2-k*m)*x-k*y))*(planarSine x y-j) := by
    rw [planarGap_eq]
    by_cases hs : x^2+y^2 = 0
    · have hx : x = 0 := by nlinarith [sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x]
      simp [hx,hy]
    have hf : (x^2+y^2) * (planarSine x y-k) = (y-m*x)*((2-k*m)*x-k*y) := by
      rw [mul_sub, planarSine, mul_div_cancel₀ _ hs]
      linear_combination x^2*hm
    rw [← hf]
    rcases hk with h|h <;> simp only [j,h] <;> ring
  have hj' : |planarSine x y-j| ≤ 1+(1/4 : ℝ) :=
    (abs_sub _ _).trans (add_le_add (abs_planarSine_le x y) hj)
  have hb : |(2-k*m)*x-k*y| ≤ (|2-k*m| +|k|)*(|x| +|y|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    nlinarith only [mul_nonneg (abs_nonneg (2-k*m)) (abs_nonneg y),
      mul_nonneg (abs_nonneg k) (abs_nonneg x)]
  simp only [hg,abs_mul,abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),abs_of_nonneg ha]
  calc
    2*a * (|y-m*x| * |(2-k*m)*x-k*y|) * |planarSine x y-j| ≤
        2*a * (|y-m*x| * ((|2-k*m| +|k|)*(|x| +|y|))) * (1+(1/4 : ℝ)) := by gcongr
    _ = _ := by ring

private abbrev interval := Icc (0 : ℝ) 1

/-- Uniform velocity and acceleration estimates through the coincident-endpoint
case. The left endpoint of the velocity estimate is the endpoint difference
of the actual chord. -/
theorem short_chord_uniform_velocity_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} (g : ShortExponential F 0) {ρ K : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K)
    (hacc : ∀ z ∈ Metric.ball ((0 : E), (0 : E)) ρ, ‖F z‖ ≤ K*‖z.2‖^2) :
    ∃ C > (0 : ℝ), ∀ᶠ ab : E × E in 𝓝 (0,0),
      ab ∈ g.segmentDomain ∧ ∀ t ∈ interval,
        let z := g.path (g.endpointChart.symm ab) t
        ‖z.2‖ ≤ 2*‖ab.2-ab.1‖ ∧
        ‖z.2-(ab.2-ab.1)‖ ≤ C*‖ab.2-ab.1‖^2 ∧
        ‖z.1‖ ≤ ‖ab.1‖+2*‖ab.2-ab.1‖ := by
  have hKp : 0 < K := by linarith
  let d := min ρ (1/(4*K))
  have hd : 0 < d := lt_min hρ (by positivity)
  have hchart := (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hinv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hinv₀
  have hinv : Tendsto g.endpointChart.symm (𝓝 ((0 : E),(0 : E)))
      (𝓝 ((0 : E),(0 : E))) := by
    have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    have HH := H.tendsto
    rw [show g.endpointChart.symm ((0 : E),(0 : E)) = (0,0) from hinv₀] at HH
    exact HH
  refine ⟨8*K,by positivity,?_⟩
  filter_upwards [hchart,hinv.eventually
    (shortExponential_phase_stays_near g (Metric.ball_mem_nhds _ hd))] with ab hab hstay
  let z := g.endpointChart.symm ab
  let X := fun t => (g.path z t).1
  let V := fun t => (g.path z t).2
  have hX t (ht : t ∈ interval) : HasDerivWithinAt X (V t) interval t :=
    (g.follows z hab.1.2 t ht).fst
  have hV t (ht : t ∈ interval) :
      HasDerivWithinAt V (F (g.path z t)) interval t :=
    (g.follows z hab.1.2 t ht).snd
  have h₀ : 0 ∈ interval := by norm_num [interval]
  have h₁ : 1 ∈ interval := by norm_num [interval]
  have hcont : ContinuousOn (fun t => ‖V t‖) interval :=
    ContinuousOn.norm (fun t ht => (hV t ht).continuousWithinAt)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hcont
  let B := ‖V s‖
  have hB : 0 ≤ B := norm_nonneg _
  have hVB t (ht : t ∈ interval) : ‖V t‖ ≤ B := hmax ht
  have hBd : B ≤ 1/(4*K) := by
    have H := hstay s hs
    have H' : ‖g.path z s‖ < d := by simpa [Metric.mem_ball,dist_eq_norm] using H
    change max ‖(g.path z s).1‖ ‖(g.path z s).2‖ < d at H'
    exact ((le_max_right _ _).trans H'.le).trans (min_le_right _ _)
  have hb t (ht : t ∈ interval) : ‖F (g.path z t)‖ ≤ K*B^2 :=
    (hacc _ (Metric.ball_subset_ball (min_le_left _ _) (hstay t ht))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hVB t ht) 2) hKp.le)
  have hvel t (ht : t ∈ interval) : ‖V t-V 0‖ ≤ K*B^2 := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hV
      (fun t ht => hb t (Ico_subset_Icc_self ht)) t ht
    exact H.trans (mul_le_of_le_one_right (by positivity) (by simpa using ht.2))
  have herr : ‖ab.2-ab.1-V 0‖ ≤ K*B^2 := by
    let F := fun t : ℝ => X t-X 0-t • V 0
    have hf t (ht : t ∈ interval) : HasDerivWithinAt F (V t-V 0) interval t := by
      simpa [F] using ((hX t ht).sub_const (X 0)).sub
        (((hasDerivAt_id t).smul_const (V 0)).hasDerivWithinAt (s := interval))
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hf
      (fun t ht => hvel t (Ico_subset_Icc_self ht)) 1 h₁
    change ‖g.segment ab 1-g.segment ab 0-(1 : ℝ) • V 0-
      (g.segment ab 0-g.segment ab 0-(0 : ℝ) • V 0)‖ ≤ _ at H
    simpa [g.segment_zero hab,g.segment_one hab] using H
  have hErr t (ht : t ∈ interval) : ‖V t-(ab.2-ab.1)‖ ≤ 2*K*B^2 := by
    have H := norm_sub_le_norm_sub_add_norm_sub (V t) (V 0) (ab.2-ab.1)
    rw [norm_sub_rev (V 0)] at H
    linarith only [H,hvel t ht,herr]
  have hB' : B ≤ 2*‖ab.2-ab.1‖ := by
    have H := norm_add_le (V s-(ab.2-ab.1)) (ab.2-ab.1)
    rw [sub_add_cancel] at H
    have hD := hErr s hs
    have hmul := mul_nonneg
      (sub_nonneg.mpr ((le_div_iff₀ (show 0 < 4*K by positivity)).mp hBd)) hB
    change ‖V s‖ ≤ _ at H
    change B ≤ _ at H
    nlinarith only [H,hD,hmul]
  refine ⟨hab, fun t ht => ⟨(hVB t ht).trans hB',?_,?_⟩⟩
  · calc
      ‖V t-(ab.2-ab.1)‖ ≤ 2*K*B^2 := hErr t ht
      _ ≤ 2*K*(2*‖ab.2-ab.1‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hB' 2) (by positivity)
      _ = _ := by ring
  · have H := norm_image_sub_le_of_norm_deriv_le_segment' hX
      (fun s hs => hVB s (Ico_subset_Icc_self hs)) t ht
    have hpos := H.trans (mul_le_of_le_one_right hB (by simpa using ht.2))
    have hX₀ : X 0 = ab.1 := g.segment_zero hab
    have hh := norm_add_le (X t-X 0) (X 0)
    rw [sub_add_cancel] at hh
    rw [hX₀] at hh hpos
    linarith only [hh,hpos,hB']

theorem quartic_chord_uniform_velocity (a : ℝ) (g : ShortExponential (acceleration a) 0) :
    ∃ C > (0 : ℝ), ∀ᶠ ab : Point × Point in 𝓝 (0,0),
      ab ∈ g.segmentDomain ∧ ∀ t ∈ interval,
        let z := g.path (g.endpointChart.symm ab) t
        ‖z.2‖ ≤ 2*‖ab.2-ab.1‖ ∧
        ‖z.2-(ab.2-ab.1)‖ ≤ C*‖ab.2-ab.1‖^2 ∧
        ‖z.1‖ ≤ ‖ab.1‖+2*‖ab.2-ab.1‖ := by
  obtain ⟨ρ,hρ,K,hK,hacc⟩ := homogeneous_bounds (acceleration_velocity_smul a)
    (fun _ hv => acceleration_smooth_origin a hv)
  exact short_chord_uniform_velocity_of_bound g hρ hK (fun z hz => (hacc z hz).1)

private def smallSlope (k : ℝ) : ℝ := k/(1+Real.sqrt (1-k^2))

private theorem smallSlope_pos {k : ℝ} (hk : 0 < k) : 0 < smallSlope k :=
  div_pos hk (by positivity)

private theorem smallSlope_eq {k : ℝ} (hk : 0 < k) (hk₁ : k < 1) :
    2*smallSlope k = k*(1+smallSlope k^2) := by
  unfold smallSlope
  have hR := Real.sq_sqrt (show 0 ≤ 1-k^2 by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hk₁.le)])
  have hn : 1+Real.sqrt (1-k^2) ≠ 0 := by positivity
  field_simp
  linear_combination -(k*(1+Real.sqrt (1-k^2)))*hR

private theorem smallSlope_lt_one {k : ℝ} (hk : k < 1) : smallSlope k < 1 := by
  rw [smallSlope,div_lt_one (by positivity)]
  linarith [Real.sqrt_nonneg (1-k^2)]

private theorem smallSlope_mono {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l) :
    smallSlope k < smallSlope l := by
  have hs := Real.sqrt_le_sqrt (show 1-l^2 ≤ 1-k^2 by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkl.le) (show 0 ≤ l+k by linarith)])
  unfold smallSlope
  exact (div_le_div_of_nonneg_left hk (by positivity) (by linarith)).trans_lt
    (div_lt_div_of_pos_right hkl (by positivity))

/-- A single fixed generator triangle and two interior edge feet. The three
side slopes satisfy the zero-gap equations and the difference of the feet
satisfies the strict midpoint equation. -/
theorem coupled_triangle_and_feet :
    ∃ m₁ m₂ m₃ b t : ℝ,
      0 < m₁ ∧ m₁ < m₂ ∧ m₂ < m₃ ∧ 1 < b ∧ t ∈ Ioo 0 1 ∧
      2*m₁ = (1/8)*(1+m₁^2) ∧ 2*m₂ = (1/4)*(1+m₂^2) ∧
      2*m₃ = (1/8)*(1+m₃^2) ∧ b*m₂-m₁ = m₃*(b-1) ∧
      let x := (1-t)+t*b-1/2
      let y := (1-t)*m₁+t*b*m₂-m₁/2
      0 < x ∧ 2*x*y = (3/16)*(x^2+y^2) := by
  let m₁ := smallSlope (1/8)
  let m₂ := smallSlope (1/4)
  let m := smallSlope (3/16)
  let m₃ := 1/m₁
  have h₁ : 0 < m₁ := smallSlope_pos (by norm_num)
  have h₁m : m₁ < m := smallSlope_mono (by norm_num) (by norm_num)
  have hm₂ : m < m₂ := smallSlope_mono (by norm_num) (by norm_num)
  have h₂₃ : m₂ < m₃ := by
    have h₁' : m₁ < 1 := smallSlope_lt_one (by norm_num)
    have h₂' : m₂ < 1 := smallSlope_lt_one (by norm_num)
    exact h₂'.trans ((lt_div_iff₀ h₁).mpr (by linarith))
  have h₁e : 2*m₁ = (1/8)*(1+m₁^2) := smallSlope_eq (by norm_num) (by norm_num)
  have h₂e : 2*m₂ = (1/4)*(1+m₂^2) := smallSlope_eq (by norm_num) (by norm_num)
  have h₃e : 2*m₃ = (1/8)*(1+m₃^2) := by
    dsimp [m₃]
    field_simp [h₁.ne']
    linear_combination 8*m₁*h₁e
  let b := (m₃-m₁)/(m₃-m₂)
  have hb : 1 < b := by
    dsimp [b]
    apply (lt_div_iff₀ (sub_pos.mpr h₂₃)).mpr
    linarith only [h₁m,hm₂]
  have hbe : b*m₂-m₁ = m₃*(b-1) := by
    dsimp [b]
    field_simp [(sub_ne_zero.mpr h₂₃.ne')]
    ring
  let H₀ := m₁-m
  let H₁ := b*(m₂-m)
  have hH₀ : H₀ < 0 := sub_neg.mpr h₁m
  have hH₁ : 0 < H₁ := mul_pos (by linarith) (sub_pos.mpr hm₂)
  let t := (-H₀/2)/(H₁-H₀)
  have hden : 0 < H₁-H₀ := by linarith
  have ht₀ : 0 < t := div_pos (by linarith) hden
  have ht₁ : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hte : t*(H₁-H₀) = -H₀/2 := div_mul_cancel₀ _ hden.ne'
  refine ⟨m₁,m₂,m₃,b,t,h₁,h₁m.trans hm₂,h₂₃,hb,⟨ht₀,ht₁⟩,h₁e,h₂e,h₃e,hbe,?_⟩
  dsimp only
  let x := (1-t)+t*b-1/2
  let y := (1-t)*m₁+t*b*m₂-m₁/2
  change 0 < x ∧ 2*x*y = (3/16)*(x^2+y^2)
  have hx : 0 < x := by
    have hp := mul_pos ht₀ (sub_pos.mpr hb)
    dsimp [x]
    nlinarith only [hp]
  have hy : y = m*x := by
    dsimp [x,y]
    dsimp only [H₀,H₁] at hte
    linear_combination hte
  refine ⟨hx,?_⟩
  rw [hy]
  have he : 2*m = (3/16)*(1+m^2) := smallSlope_eq (by norm_num) (by norm_num)
  linear_combination x^2*he


/-- Physical slack is r times the barycentric coordinate on the scaled triangle. -/
def physicalSlack (L : Point →L[ℝ] ℝ) (r c : ℝ) (p : Point) : ℝ := L p+r*c

def quarticEdgeBarrier (a r ℓ₀ ℓ₁ δ M : ℝ) (L : Point →L[ℝ] ℝ) (c : ℝ)
    (p : Point) : ℝ :=
  quarticObjective a r ℓ₀ ℓ₁ p + δ*speedSq p +
    M*(physicalSlack L r c p ^ 2-r*physicalSlack L r c p)

private theorem speedSq_hasDerivWithinAt {X : ℝ → Point} {t : ℝ} {V : Point}
    (hX : HasDerivWithinAt X V interval t) :
    HasDerivWithinAt (fun s => speedSq (X s)) (∑ i, 2*X t i*V i) interval t := by
  unfold speedSq
  apply HasDerivWithinAt.sum
  intro i _
  have H := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hX
  simpa [ev,mul_assoc,mul_comm,mul_left_comm] using H.pow 2

/-- The edge barrier Hessian along a curve with its given position and
velocity derivatives. -/
theorem quartic_edge_barrier_convex {a r ℓ₀ ℓ₁ δ M c : ℝ} (L : Point →L[ℝ] ℝ)
    {X V B : ℝ → Point}
    (hX : ∀ t ∈ interval, HasDerivWithinAt X (V t) interval t)
    (hV : ∀ t ∈ interval, HasDerivWithinAt V (B t) interval t)
    (hb : ∀ t ∈ interval, 0 ≤
      quarticObjectiveCovector a r ℓ₀ ℓ₁ (X t) (B t) + 2*horizontalQuadratic a (V t) +
        2*((V t 2)^2+(V t 3)^2)/r +
        δ*(∑ i, (2 * V t i ^ 2 + 2 * X t i * B t i)) +
        M*(2*(L (V t))^2+(2*physicalSlack L r c (X t)-r)*L (B t))) :
    ConvexOn ℝ interval (fun t => quarticEdgeBarrier a r ℓ₀ ℓ₁ δ M L c (X t)) := by
  let D₀ := fun t => quarticObjectiveCovector a r ℓ₀ ℓ₁ (X t) (V t)
  let D₁ := fun t => ∑ i : Fin 4, 2 * X t i * V t i
  let D₂ := fun t => (2*physicalSlack L r c (X t)-r)*L (V t)
  have hL t (ht : t ∈ interval) :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)).add_const (r*c)
  apply KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
    (f₁ := fun t => D₀ t+δ*D₁ t+M*D₂ t)
  · intro t ht
    have hsl := ((hL t ht).pow 2).sub ((hL t ht).const_mul r)
    convert (((quarticObjective_hasFDerivAt a r ℓ₀ ℓ₁ (X t)).comp_hasDerivWithinAt t
      (hX t ht)).add ((speedSq_hasDerivWithinAt (hX t ht)).const_mul δ)).add
      (hsl.const_mul M) using 1
    simp [D₂,physicalSlack,pow_one]
    ring
  · intro t ht
    have hxx (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)
    have hvv (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t (hV t ht)
    have H₀ := ((((hxx 0).const_mul (17/8)).sub ((hxx 1).const_mul (3/2))).const_mul a)
      |>.sub_const (r*ℓ₀)
    have H₁ := ((((hxx 1).const_mul (17/8)).sub ((hxx 0).const_mul (3/2))).const_mul a)
      |>.sub_const (r*ℓ₁)
    have H₂ := (((hxx 2).div_const r).const_mul 2).const_add 1
    have H₃ := ((hxx 3).div_const r).const_mul 2
    have HH := (((H₀.mul (hvv 0)).add (H₁.mul (hvv 1))).add
      (H₂.mul (hvv 2))).add (H₃.mul (hvv 3))
    have hD₀ : HasDerivWithinAt D₀
        (quarticObjectiveCovector a r ℓ₀ ℓ₁ (X t) (B t)+2*horizontalQuadratic a (V t)+
          2*((V t 2)^2+(V t 3)^2)/r) interval t := by
      unfold D₀
      simp only [objectiveCovector_apply]
      convert HH using 1
      simp only [ev,Function.comp_apply,ContinuousLinearMap.proj_apply,horizontalQuadratic,div_eq_mul_inv]
      ring
    have hD₁ : HasDerivWithinAt D₁
        (∑ i, (2 * V t i ^ 2 + 2 * X t i * B t i)) interval t := by
      unfold D₁
      apply HasDerivWithinAt.sum
      intro i _
      convert (((hxx i).const_mul 2).mul (hvv i)) using 1
      simp only [ev,Function.comp_apply,ContinuousLinearMap.proj_apply]
      ring
    have hD₂ : HasDerivWithinAt D₂
        (2*(L (V t))^2+(2*physicalSlack L r c (X t)-r)*L (B t)) interval t := by
      unfold D₂ physicalSlack
      convert (((hL t ht).const_mul 2).sub_const r).mul
        (L.hasFDerivAt.comp_hasDerivWithinAt t (hV t ht)) using 1
      simp only [Function.comp_apply]
      ring
    have HH' := (hD₀.add (hD₁.const_mul δ)).add (hD₂.const_mul M)
    convert HH' using 1
  · exact hb

/-- Propagate the bound for one edge from the three vertices to the closed
short hull. The same lemma applies to each of the indexed slacks. -/
theorem quartic_edge_barrier_on_hull (g : ShortExponential (acceleration a) 0)
    {r ℓ₀ ℓ₁ δ M c R : ℝ} (L : Point →L[ℝ] ℝ)
    {G : Set Point} (hδ : 0 ≤ δ)
    (hG : ∀ p ∈ G, quarticObjective a r ℓ₀ ℓ₁ p = 0 ∧ speedSq p ≤ R*r^2 ∧
      (physicalSlack L r c p = 0 ∨ physicalSlack L r c p = r))
    (hQ : ∀ ab : Point × Point, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ab ∈ g.segmentDomain ∧
      ∀ t ∈ interval, g.segment ab t ∈ closure (shortHull g G))
    (hconv : ∀ ab : Point × Point, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ab ∈ g.segmentDomain →
      ConvexOn ℝ interval (fun t => quarticEdgeBarrier a r ℓ₀ ℓ₁ δ M L c (g.segment ab t))) :
    ∀ p ∈ closure (shortHull g G),
      quarticEdgeBarrier a r ℓ₀ ℓ₁ δ M L c p ≤ δ*R*r^2 := by
  classical
  let f := quarticEdgeBarrier a r ℓ₀ ℓ₁ δ M L c
  have hfc : Continuous f := by
    unfold f quarticEdgeBarrier physicalSlack quarticObjective horizontalQuadratic speedSq
    fun_prop
  let S := closure (shortHull g G) ∩ {p | f p ≤ δ*R*r^2}
  have hS : IsClosed S := isClosed_closure.inter (isClosed_le hfc continuous_const)
  have hsub : shortHull g G ⊆ S := by
    apply KKM.HullStageDescent.hull_minimal
    · intro p hp
      obtain ⟨h₀,h₁,h₂⟩ := hG p hp
      refine ⟨subset_closure (subset_shortHull g G hp),?_⟩
      change quarticEdgeBarrier a r ℓ₀ ℓ₁ δ M L c p ≤ _
      rw [quarticEdgeBarrier,h₀]
      have h := mul_le_mul_of_nonneg_left h₁ hδ
      rcases h₂ with he | he <;> rw [he] <;> nlinarith only [h]
    · intro p hp q hq t
      obtain ⟨hab,hstay⟩ := hQ (p,q) hp.1 hq.1
      change (if (p,q) ∈ g.segmentDomain then g.segment (p,q) ↑t else p) ∈ S
      rw [if_pos hab]
      refine ⟨hstay t t.property,?_⟩
      have ht := t.property
      have H := (hconv (p,q) hp.1 hq.1 hab).2
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr (by simpa using ht.2)) ht.1 (sub_add_cancel 1 (t : ℝ))
      simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g.segment_zero hab,g.segment_one hab] at H
      exact H.trans (by
        have h := add_le_add (mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr (by simpa using ht.2)))
          (mul_le_mul_of_nonneg_left hq.2 ht.1)
        linarith only [h])
  exact fun p hp => (closure_minimal hsub hS hp).2

/-- An explicit interior margin once the three barriers and a positive
second-stage witness are available. -/
theorem coupled_maximizer_slack_margin {F n r δ R ω : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hn : 0 ≤ n)
    (hsize : δ*R ≤ ω/2) (hwitness : ω*r^2 ≤ F)
    (M l : Fin 3 → ℝ) (hM : ∀ i, 0 < M i)
    (hbar : ∀ i, F+δ*n+M i*((l i)^2-r*l i) ≤ δ*R*r^2) :
    ∀ i, ω/(2*M i) ≤ l i/r := by
  intro i
  apply (le_div_iff₀ hr).mpr
  have H := hbar i
  have hs := mul_le_mul_of_nonneg_right hsize (sq_nonneg r)
  have hb₁ := mul_nonneg hδ hn
  have hb₂ := mul_nonneg (hM i).le (sq_nonneg (l i))
  have h := mul_pos (hM i) hr
  apply le_of_mul_le_mul_left _ h
  have he : (M i*r)*(ω/(2*M i)*r) = ω*r^2/2 := by
    field_simp [(hM i).ne']
    ring
  rw [he]
  nlinarith only [H,hs,hb₁,hb₂,hwitness]

/-- The second derivative before the squared-normal penalty. -/
def quarticUnpenalizedSecond (a r ℓ₀ ℓ₁ : ℝ) (p v : Point) : ℝ :=
  let B := acceleration a (p,v)
  (a*(17/8*p 0-3/2*p 1)-r*ℓ₀)*B 0 +
    (a*(17/8*p 1-3/2*p 0)-r*ℓ₁)*B 1 + B 2 + 2*horizontalQuadratic a v

private theorem quarticUnpenalizedSecond_zero (a ℓ₀ ℓ₁ x y : ℝ) :
    quarticUnpenalizedSecond a 0 ℓ₀ ℓ₁ 0 (horizontal x y) = 2*planarGap a x y := by
  simp [quarticUnpenalizedSecond,acceleration_at_zero,force_at_horizontal,normal,planarGap,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem quarticUnpenalizedSecond_continuousAt {a r ℓ₀ ℓ₁ : ℝ} {p v : Point}
    (h : ContinuousAt (acceleration a) (p,v)) :
    ContinuousAt (fun z : ℝ × Point × Point => quarticUnpenalizedSecond a z.1 ℓ₀ ℓ₁
      z.2.1 z.2.2) (r,p,v) := by
  unfold quarticUnpenalizedSecond horizontalQuadratic
  have hB (i : Fin 4) : ContinuousAt
      (fun z : ℝ × Point × Point => acceleration a z.2 i) (r,p,v) := by
    have H : ContinuousAt (fun w : Phase => acceleration a w i) (p,v) :=
      (continuous_apply i).continuousAt.comp h
    change ContinuousAt ((fun w : Phase => acceleration a w i) ∘
      (Prod.snd : ℝ × Phase → Phase)) (r,p,v)
    have Hs : ContinuousAt (Prod.snd : ℝ × Phase → Phase) (r,(p,v)) := continuous_snd.continuousAt
    exact H.tendsto.comp Hs.tendsto
  simp only [Prod.mk.eta]
  fun_prop

/-- Continuous part of the barrier Hessian, after extraction of the positive
singular term in the normal velocity. The normal position enters as p/r
in two scalar coefficients. -/
def quarticBarrierRegularSecond (a r ℓ₀ ℓ₁ δ M : ℝ) (L : Point →L[ℝ] ℝ) (c : ℝ)
    (p v : Point) (z₂ z₃ : ℝ) : ℝ :=
  let B := acceleration a (p,v)
  quarticUnpenalizedSecond a r ℓ₀ ℓ₁ p v +
    2*z₂*B 2 + 2*z₃*B 3 + δ*(∑ i, (2*v i^2+2*p i*B i)) +
      M*(2*(L v)^2+(2*physicalSlack L r c p-r)*L B)

theorem quartic_barrier_regular_limit {a ℓ₀ ℓ₁ δ M c : ℝ} (L : Point →L[ℝ] ℝ)
    {ι : Type*} {l : Filter ι} {r z₂ z₃ : ι → ℝ} {p v : ι → Point} {U : Point}
    (hr : Tendsto r l (𝓝 0)) (hp : Tendsto p l (𝓝 0)) (hv : Tendsto v l (𝓝 U))
    (h₂ : Tendsto z₂ l (𝓝 0)) (h₃ : Tendsto z₃ l (𝓝 0)) (hU : U ≠ 0) :
    Tendsto (fun i => quarticBarrierRegularSecond a (r i) ℓ₀ ℓ₁ δ M L c
      (p i) (v i) (z₂ i) (z₃ i)) l
      (𝓝 (quarticUnpenalizedSecond a 0 ℓ₀ ℓ₁ 0 U+2*δ*speedSq U+2*M*(L U)^2)) := by
  have hA := (acceleration_smooth_origin (n := 1) a hU).continuousAt
  have hF := (quarticUnpenalizedSecond_continuousAt (r := 0) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁)
    hA).tendsto.comp (hr.prodMk_nhds (hp.prodMk_nhds hv))
  have hB := hA.tendsto.comp (hp.prodMk_nhds hv)
  have hB' (j : Fin 4) := ((continuous_apply j).tendsto _).comp hB
  have hv' (j : Fin 4) := ((continuous_apply j).tendsto _).comp hv
  have hp' (j : Fin 4) := ((continuous_apply j).tendsto _).comp hp
  have hV := (L.continuous.tendsto _).comp hv
  have hL := (L.continuous.tendsto _).comp hp
  have hLB := (L.continuous.tendsto _).comp hB
  have hsum := tendsto_finset_sum Finset.univ (fun j _ =>
    ((hv' j).pow 2 |>.const_mul 2).add (((hp' j).const_mul 2).mul (hB' j)))
  have H := ((((hF.add ((h₂.const_mul 2).mul (hB' 2))).add
    ((h₃.const_mul 2).mul (hB' 3))).add (hsum.const_mul δ)).add
    ((((hV.pow 2).const_mul 2).add
      ((((hL.add (hr.mul_const c)).const_mul 2).sub hr).mul hLB)).const_mul M))
  simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, map_zero, sub_zero,
    ← Finset.mul_sum, ← mul_assoc, mul_comm δ 2] at H
  simpa [quarticBarrierRegularSecond,physicalSlack,speedSq,mul_assoc,mul_left_comm,mul_comm] using H

/-- At a horizontal unit velocity the regular part of the barrier has a
strict lower margin for large enough slack penalty. -/
theorem coupled_horizontal_barrier_margin
    {a ℓ₀ ℓ₁ δ M m k κ x y : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hk : k = 1/8 ∨ k = 1/4) (hm : 2*m = k*(1+m^2)) (hκ : κ ≠ 0)
    (L : Point →L[ℝ] ℝ) (hL : ∀ x y, L (horizontal x y) = κ*(y-m*x))
    (hMpos : 0 < M)
    (hM : (4*a*(1+(1/4 : ℝ))*(|2-k*m|+|k|)/|κ|)^2 ≤ M*δ)
    (hunit : 0 < x^2+y^2) :
    0 < quarticUnpenalizedSecond a 0 ℓ₀ ℓ₁ 0 (horizontal x y)+
      2*δ*speedSq (horizontal x y)+2*M*(L (horizontal x y))^2 := by
  rw [quarticUnpenalizedSecond_zero,horizontal_speed]
  let C := 4*a*(1+(1/4 : ℝ))*(|2-k*m|+|k|)/|κ|
  let s := L (horizontal x y)
  let v := |x|+|y|
  have he : C*|s| * v = 4*a*(1+(1/4 : ℝ))*(|2-k*m|+|k|)*|y-m*x| * v := by
    dsimp [C,s]
    rw [hL,abs_mul]
    have hn := abs_ne_zero.mpr hκ
    field_simp
    ring
  have hlo := neg_le_abs (planarGap a x y)
  have hgap := coupled_edge_gap_bound ha hk hm x y
  have hH : -C*|s| * v ≤ 2*planarGap a x y := by
    rw [neg_mul,neg_mul,he]
    change -(_ * (|x|+|y|)) ≤ _
    linarith only [hlo,hgap]
  have hsq : 0 ≤ 2*M*s^2 - C*|s| * v + δ*v^2/8 := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 8*M by positivity)
    have H := sq_nonneg (4*M*|s|-C*v)
    rw [show (4*M*|s|-C*v)^2 =
        16*M^2*s^2-8*M*C*|s| * v+C^2*v^2 by rw [← sq_abs s]; ring] at H
    have hM' : C^2 ≤ M*δ := hM
    have hmul := mul_nonneg (sub_nonneg.mpr hM') (sq_nonneg v)
    convert add_nonneg H hmul using 1
    rw [mul_comm _ (8*M)]
    ring
  have hV : v^2 ≤ 2*(x^2+y^2) := by
    have H := sq_nonneg (|x|-|y|)
    dsimp [v]
    nlinarith only [H,sq_abs x,sq_abs y]
  have hd := mul_le_mul_of_nonneg_left hV hδ.le
  have hp := mul_pos hδ hunit
  change 0 < 2*planarGap a x y+2*δ*(x^2+y^2)+2*M*s^2
  have hH' : 0 ≤ C*|s| * v+2*planarGap a x y := by nlinarith only [hH]
  have hd' : δ*v^2/8 ≤ δ*(x^2+y^2)/4 := by
    calc
      δ*v^2/8 ≤ (δ*(2*(x^2+y^2)))/8 := div_le_div_of_nonneg_right hd (by norm_num)
      _ = _ := by ring
  have hsum : 0 ≤ 2*planarGap a x y+2*M*s^2+δ*v^2/8 := by
    convert add_nonneg hH' hsq using 1
    ring
  calc
    0 < (7/4)*(δ*(x^2+y^2)) := by positivity
    _ ≤ 2*planarGap a x y+2*δ*(x^2+y^2)+2*M*s^2 := by
      linarith only [hsum,hd']

/-- Positivity of the actual edge-barrier Hessian on a uniform normal slab.
The argument normalizes velocity, then passes to a horizontal limit if a
negative Hessian is found at arbitrarily small scales. -/
theorem quartic_edge_hessian_on_slab
    {a ℓ₀ ℓ₁ δ M c m k κ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hk : k = 1/8 ∨ k = 1/4) (hm : 2*m = k*(1+m^2)) (hκ : κ ≠ 0)
    (L : Point →L[ℝ] ℝ) (hL : ∀ x y, L (horizontal x y) = κ*(y-m*x))
    (hMpos : 0 < M)
    (hM : (4*a*(1+(1/4 : ℝ))*(|2-k*m|+|k|)/|κ|)^2 ≤ M*δ)
    (R : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p v : Point,
      ‖p‖ ≤ R*r → |p 2| ≤ R*r^2 → |p 3| ≤ R*r^2 →
      0 ≤ quarticBarrierRegularSecond a r ℓ₀ ℓ₁ δ M L c p v (p 2/r) (p 3/r)
        + 2*(v 2^2+v 3^2)/r := by
  classical
  let J := fun r (p v : Point) => quarticBarrierRegularSecond a r ℓ₀ ℓ₁ δ M L c p v
      (p 2/r) (p 3/r) + 2*(v 2^2+v 3^2)/r
  have hhom r p v u : J r p (u • v) = u^2*J r p v := by
    dsimp only [J,quarticBarrierRegularSecond,quarticUnpenalizedSecond]
    rw [acceleration_velocity_smul]
    simp only [Pi.smul_apply,smul_eq_mul,horizontalQuadratic,map_smul,Fin.sum_univ_four]
    ring
  suffices H : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p v : Point,
      ‖p‖ ≤ R*r → |p 2| ≤ R*r^2 → |p 3| ≤ R*r^2 → ‖v‖ = 1 → 0 ≤ J r p v by
    filter_upwards [H] with r h
    intro p v hp h₂ h₃
    change 0 ≤ J r p v
    by_cases hv : v = 0
    · rw [hv, ← zero_smul ℝ (0 : Point),hhom]
      simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
      have hf := h p (‖v‖⁻¹ • v) hp h₂ h₃ hunit
      rw [hhom] at hf
      exact nonneg_of_mul_nonneg_right hf (sq_pos_of_pos (inv_pos.mpr hn))
  by_contra hn
  have hbad (n : ℕ) : ∃ (r : ℝ) (p v : Point),
      0 < r ∧ r < 1/((n : ℝ)+1) ∧ ‖p‖ ≤ R*r ∧ |p 2| ≤ R*r^2 ∧
      |p 3| ≤ R*r^2 ∧ ‖v‖ = 1 ∧ J r p v < 0 := by
    have hε : 0 < 1/((n : ℝ)+1) := by positivity
    by_contra! hh
    apply hn
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨_,hε,?_⟩
    rintro r ⟨hr,hr₀⟩ p v hp h₂ h₃ hu
    have hrp : 0 < r := hr₀
    have hry : r < 1/((n : ℝ)+1) := by
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hrp] using hr
    exact hh r p v hrp hry hp h₂ h₃ hu
  choose r p v h using hbad
  obtain ⟨U,hU,subseq,hsubseq,hv⟩ :=
    (isCompact_sphere (0 : Point) 1).tendsto_subseq (x := v)
      (fun n => by simpa [Metric.mem_sphere] using (h n).2.2.2.2.2.1)
  have hUn : ‖U‖ = 1 := by simpa [Metric.mem_sphere] using hU
  have hUne : U ≠ 0 := by
    intro hh
    rw [hh,norm_zero] at hUn
    norm_num at hUn
  have hr₀ : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n => (h n).1.le)
    (fun n => (h n).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hp₀ : Tendsto p atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).2.2.1) (by simpa using hr₀.const_mul R)
  have hz (j : Fin 4) (hj : ∀ n, |p n j| ≤ R*(r n)^2) :
      Tendsto (fun n => p n j/r n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hr₀.const_mul R)
    intro n
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (h n).1,div_le_iff₀ (h n).1]
    convert hj n using 1
    ring
  let Z := fun n => quarticBarrierRegularSecond a (r (subseq n)) ℓ₀ ℓ₁ δ M L c
    (p (subseq n)) (v (subseq n)) (p (subseq n) 2/r (subseq n)) (p (subseq n) 3/r (subseq n))
  let lim := quarticUnpenalizedSecond a 0 ℓ₀ ℓ₁ 0 U+2*δ*speedSq U+2*M*(L U)^2
  have hlim : Tendsto Z atTop (𝓝 lim) :=
    quartic_barrier_regular_limit L (hr₀.comp hsubseq.tendsto_atTop) (hp₀.comp hsubseq.tendsto_atTop) hv
      ((hz 2 fun n => (h n).2.2.2.1).comp hsubseq.tendsto_atTop)
      ((hz 3 fun n => (h n).2.2.2.2.1).comp hsubseq.tendsto_atTop) hUne
  have hevent : ∀ᶠ n in atTop, Z n ≥ lim-1 :=
    (hlim.neg.eventually_lt_const (show -lim < -(lim-1) by linarith)).mono (by intro n hn; linarith)
  have hsmall : ∀ᶠ n in atTop, (v (subseq n) 2)^2+(v (subseq n) 3)^2 ≤
      (1-lim)*r (subseq n)/2 := by
    filter_upwards [hevent] with n hn
    have H := (h (subseq n)).2.2.2.2.2.2
    change Z n+2*((v (subseq n) 2)^2+(v (subseq n) 3)^2)/r (subseq n) < 0 at H
    let e := (v (subseq n) 2)^2+(v (subseq n) 3)^2
    change Z n+2*e/r (subseq n) < 0 at H
    have hdiv : 2*e/r (subseq n) ≤ 1-lim := by
      calc
        2*e/r (subseq n) ≤ 0-Z n :=
          ((le_sub_iff_add_le).mpr (by simpa [add_comm] using H.le))
        _ ≤ 0-(lim-1) := sub_le_sub_left hn _
        _ = 1-lim := by ring
    change e ≤ (1-lim)*r (subseq n)/2
    apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
    convert (div_le_iff₀ (h (subseq n)).1).mp hdiv using 1
    ring
  have hv' (j : Fin 4) : Tendsto (fun n => v (subseq n) j) atTop (𝓝 (U j)) :=
    ((continuous_apply j).tendsto U).comp hv
  have hs := le_of_tendsto_of_tendsto (((hv' 2).pow 2).add ((hv' 3).pow 2))
    (show Tendsto (fun n => (1-lim)*r (subseq n)/2) atTop (𝓝 0) by
      simpa using ((hr₀.comp hsubseq.tendsto_atTop).const_mul (1-lim)).div_const 2) hsmall
  have h₂ : U 2 = 0 := by nlinarith only [hs,sq_nonneg (U 3)]
  have h₃ : U 3 = 0 := by nlinarith only [hs,sq_nonneg (U 2)]
  have hhor : horizontal (U 0) (U 1) = U := by
    ext i
    fin_cases i <;> simp [horizontal,h₂,h₃]
  have hunit : 0 < (U 0)^2+(U 1)^2 := by
    by_contra! hh
    have h₀ : U 0 = 0 := by nlinarith only [hh,sq_nonneg (U 1)]
    have h₁ : U 1 = 0 := by nlinarith only [hh,sq_nonneg (U 0)]
    apply hUne
    rw [← hhor,h₀,h₁]
    ext i
    fin_cases i <;> rfl
  have hlpos : 0 < lim := by
    dsimp only [lim]
    rw [← hhor]
    exact coupled_horizontal_barrier_margin ha hδ hk hm hκ L hL hMpos hM hunit
  obtain ⟨n,hn⟩ := (hlim.neg.eventually_lt_const (neg_neg_of_pos hlpos)).exists
  have H := (h (subseq n)).2.2.2.2.2.2
  change Z n+2*((v (subseq n) 2)^2+(v (subseq n) 3)^2)/r (subseq n) < 0 at H
  have hrn := (h (subseq n)).1
  have hnn : 0 ≤ 2*((v (subseq n) 2)^2+(v (subseq n) 3)^2)/r (subseq n) := by positivity
  linarith only [H,hn,hnn]

/-- All three barriers on the actual short-hull closure. The slacks are given
by their affine data, their exact vertex values and their slopes. -/
theorem quartic_three_edge_barriers
    {a ℓ₀ ℓ₁ δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (g : ShortExponential (acceleration a) 0) (S : Set Point)
    (hS : Bornology.IsBounded S) (hhor : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0)
    (hobj : ∀ p ∈ S, horizontalQuadratic a p = ℓ₀*p 0+ℓ₁*p 1)
    {R : ℝ} (hR : ∀ p ∈ S, speedSq p ≤ R)
    (L : Fin 3 → Point →L[ℝ] ℝ) (c m k e : Fin 3 → ℝ)
    (hk : ∀ i, k i = 1/8 ∨ k i = 1/4) (hm : ∀ i, 2*m i = k i*(1+(m i)^2))
    (he : ∀ i, e i ≠ 0) (hL : ∀ i x y, L i (horizontal x y) = e i*(y-m i*x))
    (hslack : ∀ i p, p ∈ S → L i p+c i = 0 ∨ L i p+c i = 1) :
    ∃ M : Fin 3 → ℝ, (∀ i, 0 < M i) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ p ∈ closure (shortHull g ((r • ·) '' S)), ∀ i,
        quarticEdgeBarrier a r ℓ₀ ℓ₁ δ (M i) (L i) (c i) p ≤ δ*R*r^2 := by
  obtain ⟨C,hC,B,hB,htrap⟩ := quartic_trap_normal_slab_and_chords a g hS hhor
  let N := max C B
  let K := fun i => 4*a*(1+(1/4 : ℝ))*(|2-k i*m i|+|k i|)/|e i|
  let M := fun i => (K i)^2/δ+1
  have hM (i : Fin 3) : 0 < M i := by dsimp [M]; positivity
  have hM' (i : Fin 3) : (K i)^2 ≤ M i*δ := by
    dsimp [M]
    rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul]
    linarith only [hδ]
  have hEv : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin 3, ∀ p v : Point,
      ‖p‖ ≤ N*r → |p 2| ≤ N*r^2 → |p 3| ≤ N*r^2 →
      0 ≤ quarticBarrierRegularSecond a r ℓ₀ ℓ₁ δ (M i) (L i) (c i) p v (p 2/r) (p 3/r)
        + 2*(v 2^2+v 3^2)/r := by
    exact Filter.eventually_all.mpr (fun i => quartic_edge_hessian_on_slab
      ha hδ (hk i) (hm i) (he i) (L i) (hL i) (hM i) (hM' i) N)
  refine ⟨M,hM,?_⟩
  filter_upwards [self_mem_nhdsWithin,htrap,hEv] with r hr ht hE
  have hrp : 0 < r := hr
  let G := (r • ·) '' S
  let Q := closure (shortHull g G)
  intro p hp i
  have hG (y : Point) (hy : y ∈ G) :
      quarticObjective a r ℓ₀ ℓ₁ y = 0 ∧ speedSq y ≤ R*r^2 ∧
        (physicalSlack (L i) r (c i) y = 0 ∨ physicalSlack (L i) r (c i) y = r) := by
    obtain ⟨q,hq,rfl⟩ := hy
    have hq₂ := (hhor q hq).1
    have hq₃ := (hhor q hq).2
    refine ⟨?_,?_,?_⟩
    · unfold quarticObjective
      have H : horizontalQuadratic a (r • q) = r^2*horizontalQuadratic a q := by
        simp only [horizontalQuadratic,Pi.smul_apply,smul_eq_mul]
        ring
      rw [H,hobj q hq]
      simp [Pi.smul_apply,smul_eq_mul,hq₂,hq₃]
      ring
    · have H : speedSq (r • q) = speedSq q*r^2 := by
        simp only [speedSq,Fin.sum_univ_four,Pi.smul_apply,smul_eq_mul]
        ring
      exact H.trans_le (mul_le_mul_of_nonneg_right (hR q hq) (sq_nonneg r))
    · have H : physicalSlack (L i) r (c i) (r • q) = r*(L i q+c i) := by
        simp [physicalSlack]
        ring
      rw [H]
      rcases hslack i q hq with h|h <;> simp [h]
  apply quartic_edge_barrier_on_hull g (L i) hδ.le hG ht.2.1 _ p hp
  intro ab ha₀ ha₁ hab
  let z := g.endpointChart.symm ab
  let X := fun t => (g.path z t).1
  let V := fun t => (g.path z t).2
  have hX t (htm : t ∈ interval) : HasDerivWithinAt X (V t) interval t :=
    (g.follows z hab.1.2 t htm).fst
  have hV t (htm : t ∈ interval) : HasDerivWithinAt V
      (acceleration a (X t,V t)) interval t :=
    (g.follows z hab.1.2 t htm).snd
  apply quartic_edge_barrier_convex (L i) hX hV
  intro t htm
  have hpos : X t ∈ Q := (ht.2.1 ab ha₀ ha₁).2 t htm
  obtain ⟨h₂,h₃,hb⟩ := ht.2.2 _ hpos
  have hh := hE i (X t) (V t)
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrp.le))
    (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)))
    (h₃.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)))
  convert hh using 1
  rw [objectiveCovector_apply]
  unfold quarticBarrierRegularSecond quarticUnpenalizedSecond
  ring

/-- The unpenalized physical objective, whose division by r squared is the
corrected height in scaled coordinates. -/
def quarticHeight (a r ℓ₀ ℓ₁ : ℝ) (p : Point) : ℝ :=
  p 2+horizontalQuadratic a p-r*(ℓ₀*p 0+ℓ₁*p 1)

private theorem second_bound_at_time {f f₁ f₂ : ℝ → ℝ} {q ε : ℝ}
    (hf : ∀ t ∈ interval, HasDerivWithinAt f (f₁ t) interval t)
    (hf₁ : ∀ t ∈ interval, HasDerivWithinAt f₁ (f₂ t) interval t)
    (h : ∀ t ∈ interval, |f₂ t - q| ≤ ε) {t : ℝ} (ht : t ∈ interval) :
    |f t - ((1-t)*f 0+t*f 1-q*t*(1-t)/2)| ≤ ε*t*(1-t)/2 := by
  have comp (F F₁ F₂ : ℝ → ℝ) (c : ℝ)
      (hF : ∀ s ∈ interval, HasDerivWithinAt F (F₁ s) interval s)
      (hF₁ : ∀ s ∈ interval, HasDerivWithinAt F₁ (F₂ s) interval s)
      (hc : ∀ s ∈ interval, c ≤ F₂ s) :
      F t ≤ (1-t)*F 0+t*F 1-c*t*(1-t)/2 := by
    let G := fun s : ℝ => F s - (c/2)*s^2
    have hconv : ConvexOn ℝ interval G := by
      apply KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
        (f₁ := fun s => F₁ s-c*s) (f₂ := fun s => F₂ s-c)
      · intro s hs
        convert (hF s hs).sub (((hasDerivWithinAt_id s interval).pow 2).const_mul (c/2))
          using 1
        simp
        ring
      · intro s hs
        simpa using (hF₁ s hs).sub ((hasDerivWithinAt_id s interval).const_mul c)
      · exact fun s hs => sub_nonneg.mpr (hc s hs)
    have H := hconv.2 (show (0 : ℝ) ∈ interval by norm_num [interval])
      (show (1 : ℝ) ∈ interval by norm_num [interval]) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,G,zero_pow (by norm_num : 2 ≠ 0),
      one_pow,sub_zero] at H
    convert add_le_add_right H ((c/2)*t^2) using 1 <;> ring
  have hlo := comp f f₁ f₂ (q-ε) hf hf₁ (fun s hs => by linarith only [(abs_le.mp (h s hs)).1])
  have hhi := comp (fun s => -f s) (fun s => -f₁ s) (fun s => -f₂ s) (-(q+ε))
    (fun s hs => (hf s hs).neg) (fun s hs => (hf₁ s hs).neg)
    (fun s hs => by
      change -(q+ε) ≤ -f₂ s
      linarith only [(abs_le.mp (h s hs)).2])
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    convert sub_le_sub_right hhi (-((1-t)*f 0+t*f 1-q*t*(1-t)/2)) using 1 <;> ring
  · convert sub_le_sub_right hlo ((1-t)*f 0+t*f 1-q*t*(1-t)/2) using 1
    ring

private def quarticHeightDerivative (a r ℓ₀ ℓ₁ : ℝ) (p v : Point) : ℝ :=
  (a*(17/8*p 0-3/2*p 1)-r*ℓ₀)*v 0 +
    (a*(17/8*p 1-3/2*p 0)-r*ℓ₁)*v 1 + v 2

private theorem quarticHeight_along (a r ℓ₀ ℓ₁ : ℝ) {X V : ℝ → Point} {t : ℝ}
    (hX : HasDerivWithinAt X (V t) interval t) :
    HasDerivWithinAt (fun s => quarticHeight a r ℓ₀ ℓ₁ (X s))
      (quarticHeightDerivative a r ℓ₀ ℓ₁ (X t) (V t)) interval t := by
  have hxx (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hX
  have HA := ((((hxx 0).pow 2).add ((hxx 1).pow 2)).const_mul (17/16)).sub
    (((hxx 0).mul (hxx 1)).const_mul (3/2))
  have HL := (((hxx 0).const_mul ℓ₀).add ((hxx 1).const_mul ℓ₁)).const_mul r
  convert (((hxx 2).add (HA.const_mul a)).sub HL) using 1
  · funext s
    simp only [quarticHeight,horizontalQuadratic,ev,Function.comp_apply,proj_apply]
    ring
  · simp only [quarticHeightDerivative,ev,Function.comp_apply,proj_apply,pow_one]
    ring

private theorem quarticHeightDerivative_along (a r ℓ₀ ℓ₁ : ℝ) {X V : ℝ → Point} {t : ℝ}
    (hX : HasDerivWithinAt X (V t) interval t)
    (hV : HasDerivWithinAt V (acceleration a (X t,V t)) interval t) :
    HasDerivWithinAt (fun s => quarticHeightDerivative a r ℓ₀ ℓ₁ (X s) (V s))
      (quarticUnpenalizedSecond a r ℓ₀ ℓ₁ (X t) (V t)) interval t := by
  have hxx (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hX
  have hvv (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hV
  have H₀ := ((((hxx 0).const_mul (17/8)).sub ((hxx 1).const_mul (3/2))).const_mul a)
    |>.sub_const (r*ℓ₀)
  have H₁ := ((((hxx 1).const_mul (17/8)).sub ((hxx 0).const_mul (3/2))).const_mul a)
    |>.sub_const (r*ℓ₁)
  convert (((H₀.mul (hvv 0)).add (H₁.mul (hvv 1))).add (hvv 2)) using 1
  simp only [quarticUnpenalizedSecond,ev,Function.comp_apply,proj_apply,horizontalQuadratic]
  ring

/-- Uniform corrected-height interpolation when the normalized endpoint
difference tends to a nonzero horizontal vector. -/
theorem quartic_height_interpolation {a ℓ₀ ℓ₁ x y : ℝ}
    (g : ShortExponential (acceleration a) 0) {P Q : ℝ → Point}
    (hp₀ : Tendsto P (𝓝[>] 0) (𝓝 0)) (hq₀ : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (hD : Tendsto (fun r => r⁻¹ • (Q r-P r)) (𝓝[>] 0) (𝓝 (horizontal x y)))
    (hd : horizontal x y ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (P r,Q r) ∈ g.segmentDomain ∧ ∀ t ∈ interval,
      |quarticHeight a r ℓ₀ ℓ₁ (g.segment (P r,Q r) t)/r^2 -
        ((1-t)*(quarticHeight a r ℓ₀ ℓ₁ (P r)/r^2)+t*(quarticHeight a r ℓ₀ ℓ₁ (Q r)/r^2)
          - planarGap a x y*t*(1-t))| ≤ ε := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨C,hC,hvel⟩ := quartic_chord_uniform_velocity a g
  have hph := (hp₀.prodMk_nhds hq₀).eventually hvel
  have hcont := quarticUnpenalizedSecond_continuousAt (r := 0) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁)
    (acceleration_smooth_origin (n := 1) a hd).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η,hη,hnear⟩ := hcont ε hε
  let D := fun r => r⁻¹ • (Q r-P r)
  have hd₀ : Tendsto (fun r => ‖Q r-P r‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hq₀.sub hp₀).norm
  have htame : Tendsto (fun r => C*‖Q r-P r‖*‖D r‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hd₀.const_mul C).mul hD.norm
  have hsmall := hr.eventually (Metric.ball_mem_nhds _ hη)
  have hpossmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖P r‖+2*‖Q r-P r‖ < η :=
    ((hp₀.norm.add (hd₀.const_mul 2)).congr' (Eventually.of_forall fun _ => rfl)
      |>.eventually_lt_const (by simpa using hη))
  have hDsmall := hD.eventually (Metric.ball_mem_nhds _ (half_pos hη))
  have herrsmall := htame.eventually_lt_const (half_pos hη)
  filter_upwards [hpos,hph,hsmall,hpossmall,hDsmall,herrsmall] with r hrp hh hrη hpη hdη heη
  obtain ⟨hab,hVbound⟩ := hh
  refine ⟨hab,?_⟩
  let z := g.endpointChart.symm (P r,Q r)
  let X := fun t => (g.path z t).1
  let V := fun t => (g.path z t).2
  have hX t (ht : t ∈ interval) : HasDerivWithinAt X (V t) interval t :=
    (g.follows z hab.1.2 t ht).fst
  have hV t (ht : t ∈ interval) :
      HasDerivWithinAt V (acceleration a (X t,V t)) interval t :=
    (g.follows z hab.1.2 t ht).snd
  have hB t (ht : t ∈ interval) :
      |quarticUnpenalizedSecond a r ℓ₀ ℓ₁ (X t) (V t)/r^2-2*planarGap a x y| ≤ ε := by
    obtain ⟨_,hu,hx⟩ := hVbound t ht
    have huv : ‖r⁻¹ • V t - D r‖ ≤ C*‖Q r-P r‖*‖D r‖ := by
      dsimp only [D]
      rw [← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrp)]
      calc
        _ ≤ r⁻¹*(C*‖Q r-P r‖^2) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hrp.le)
        _ = _ := by ring
    have hdir : ‖r⁻¹ • V t-horizontal x y‖ < η := by
      have hh' := norm_sub_le_norm_sub_add_norm_sub (r⁻¹ • V t) (D r) (horizontal x y)
      have hd' : ‖D r-horizontal x y‖ < η/2 := by simpa [Metric.mem_ball,dist_eq_norm] using hdη
      have he' := huv.trans_lt heη
      linarith only [hh',hd',he']
    have hdist : dist (r,X t,r⁻¹ • V t) (0,(0 : Point),horizontal x y) < η := by
      rw [show dist (r,X t,r⁻¹ • V t) (0,(0 : Point),horizontal x y) =
        max (dist r 0) (max (dist (X t) 0) (dist (r⁻¹ • V t) (horizontal x y))) by rfl]
      exact max_lt_iff.mpr ⟨hrη, max_lt_iff.mpr
        ⟨by simpa using hx.trans_lt hpη, by simpa [dist_eq_norm] using hdir⟩⟩
    have H := (hnear hdist).le
    rw [quarticUnpenalizedSecond_zero,Real.dist_eq] at H
    have heq : quarticUnpenalizedSecond a r ℓ₀ ℓ₁ (X t) (r⁻¹ • V t) =
        quarticUnpenalizedSecond a r ℓ₀ ℓ₁ (X t) (V t)/r^2 := by
      unfold quarticUnpenalizedSecond
      rw [acceleration_velocity_smul]
      simp only [horizontalQuadratic,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    simpa only [heq] using H
  intro t ht
  have H := second_bound_at_time
    (fun s hs => (quarticHeight_along a r ℓ₀ ℓ₁ (hX s hs)).div_const (r^2))
    (fun s hs => (quarticHeightDerivative_along a r ℓ₀ ℓ₁ (hX s hs) (hV s hs)).div_const (r^2))
    hB ht
  have h₀ : X 0 = P r := g.segment_zero hab
  have h₁ : X 1 = Q r := g.segment_one hab
  have H' : ε*t*(1-t)/2 ≤ ε := by
    have Hp : t*(1-t) ≤ 1 := by nlinarith only [sq_nonneg t,ht.2]
    have Hm := mul_le_mul_of_nonneg_left Hp hε.le
    nlinarith only [Hm,hε]
  rw [h₀,h₁] at H
  have He : 2*planarGap a x y*t*(1-t)/2 = planarGap a x y*t*(1-t) := by ring
  rw [He] at H
  exact H.trans H'

/-- First-order endpoint interpolation for points on the actual first stage. -/
theorem quartic_generator_chord_limit (a : ℝ) (g : ShortExponential (acceleration a) 0)
    (p q : Point) {t : ℝ} (ht : t ∈ interval) :
    Tendsto (fun r : ℝ => r⁻¹ • g.segment (r • p,r • q) t) (𝓝[>] 0)
      (𝓝 (p+t • (q-p))) := by
  obtain ⟨C,hC,hvel⟩ := quartic_chord_uniform_velocity a g
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpair : Tendsto (fun r : ℝ => (r • p,r • q)) (𝓝[>] 0) (𝓝 (0,0)) := by
    simpa using (hr.smul (tendsto_const_nhds (x := p))).prodMk_nhds (hr.smul (tendsto_const_nhds (x := q)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (show Tendsto (fun r : ℝ => C*r*‖q-p‖^2) (𝓝[>] 0) (𝓝 0) by
      simpa using (hr.const_mul C).mul_const (‖q-p‖^2))
  filter_upwards [self_mem_nhdsWithin,hpair.eventually hvel] with r hrp hh
  have hrp' : 0 < r := hrp
  obtain ⟨hab,hb⟩ := hh
  let z := g.endpointChart.symm (r • p,r • q)
  let X := fun t => (g.path z t).1
  let V := fun t => (g.path z t).2
  let F := fun t : ℝ => X t-r • p-t • (r • (q-p))
  have hf s (hs : s ∈ interval) :
      HasDerivWithinAt F (V s-r • (q-p)) interval s := by
    have hx : HasDerivWithinAt X (V s) interval s := (g.follows z hab.1.2 s hs).fst
    simpa [F] using (hx.sub_const (r • p)).sub
      (((hasDerivAt_id s).smul_const (r • (q-p))).hasDerivWithinAt (s := interval))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun s hs => by simpa [smul_sub] using (hb s (Ico_subset_Icc_self hs)).2.1) t ht
  have h₀ : X 0 = r • p := g.segment_zero hab
  have hf₀ : F 0 = 0 := by simp [F,h₀]
  rw [hf₀,sub_zero,sub_zero, ← smul_sub,norm_smul, Real.norm_eq_abs,abs_of_pos hrp'] at h
  have hXY : ‖F t‖ ≤ C*(r*‖q-p‖)^2 :=
    h.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hh : r⁻¹ • g.segment (r • p,r • q) t-(p+t • (q-p)) = r⁻¹ • F t := by
    change r⁻¹ • X t-(p+t • (q-p)) = r⁻¹ • (X t-r • p-t • (r • (q-p)))
    have E₀ : r⁻¹ • (r • p) = p := by rw [smul_smul,inv_mul_cancel₀ hrp'.ne',one_smul]
    have E : r⁻¹ • (t • (r • (q-p))) = t • (q-p) := by
      rw [smul_comm t r (q-p),smul_smul,inv_mul_cancel₀ hrp'.ne',one_smul]
    rw [smul_sub (r⁻¹) (X t-r • p) (t • (r • (q-p))),
      smul_sub (r⁻¹) (X t) (r • p),E₀,E]
    abel
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrp')]
  refine (mul_le_mul_of_nonneg_left hXY (inv_nonneg.mpr hrp'.le)).trans_eq ?_
  field_simp [hrp'.ne']
  ring

private theorem quartic_vertex_height_zero {a ℓ₀ ℓ₁ r : ℝ} {v : Point} (hz : v 2 = 0)
    (h : horizontalQuadratic a v = ℓ₀*v 0+ℓ₁*v 1) :
    quarticHeight a r ℓ₀ ℓ₁ (r • v) = 0 := by
  have H : horizontalQuadratic a (r • v) = r^2*horizontalQuadratic a v := by
    simp only [horizontalQuadratic,Pi.smul_apply,smul_eq_mul]
    ring
  rw [quarticHeight,H,h]
  simp only [Pi.smul_apply,smul_eq_mul,hz,mul_zero]
  ring

private theorem horiz_sub (x y u v : ℝ) :
    horizontal x y-horizontal u v = horizontal (x-u) (y-v) := by
  ext i
  fin_cases i <;> simp [horizontal]

private theorem horizontal_ne_zero_of_fst {x y : ℝ} (h : x ≠ 0) : horizontal x y ≠ 0 := by
  intro h0
  exact h (congrFun h0 0)

/-- Positive witness in the actual second stage for the fixed triangle and
two feet given by the three slopes. -/
theorem quartic_positive_H2
    {a ℓ₀ ℓ₁ : ℝ} (ha : 0 < a) (g : ShortExponential (acceleration a) 0)
    {m₁ m₂ m₃ b t : ℝ} (hb : 1 < b) (ht : t ∈ Ioo 0 1)
    (h₁ : 2*m₁ = (1/8)*(1+m₁^2))
    (h₃ : 2*m₃ = (1/8)*(1+m₃^2)) (hbe : b*m₂-m₁ = m₃*(b-1))
    (hB : horizontalQuadratic a (horizontal 1 m₁) = ℓ₀+ℓ₁*m₁)
    (hC : horizontalQuadratic a (horizontal b (b*m₂)) = ℓ₀*b+ℓ₁*(b*m₂))
    (hdir : let x := (1-t)+t*b-1/2
            let y := (1-t)*m₁+t*b*m₂-m₁/2
            0 < x ∧ 2*x*y = (3/16)*(x^2+y^2)) :
    ∃ ω > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S : Set Point := {0,r • horizontal 1 m₁,r • horizontal b (b*m₂)}
      let L := g.segment (0,r • horizontal 1 m₁) (1/2)
      let R := g.segment (r • horizontal 1 m₁,r • horizontal b (b*m₂)) t
      let W := g.segment (L,R) (1/2)
      let join := fun x y (τ : unitInterval) =>
        @ite Point ((x,y) ∈ g.segmentDomain) (Classical.propDecidable _) (g.segment (x,y) (τ : ℝ)) x
      W ∈ KKM.HullStageDescent.stage join S 2 ∧
        ω*r^2 ≤ quarticObjective a r ℓ₀ ℓ₁ W := by
  classical
  let B := horizontal 1 m₁
  let C := horizontal b (b*m₂)
  let L := fun r : ℝ => g.segment (0,r • B) (1/2)
  let R := fun r : ℝ => g.segment (r • B,r • C) t
  let x := (1-t)+t*b-1/2
  let y := (1-t)*m₁+t*b*m₂-m₁/2
  have hx : 0 < x := hdir.1
  have hxy : 0 < x^2+y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)
  let ω := a*(x^2+y^2)/2048
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hm : (1/2 : ℝ) ∈ interval := by norm_num [interval]
  have him := Ioo_subset_Icc_self ht
  have hr₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrp (p : Point) : Tendsto (fun r : ℝ => r • p) (𝓝[>] 0) (𝓝 0) := by
    simpa using hr₀.smul (tendsto_const_nhds (x := p))
  have hdiff (p q : Point) :
      Tendsto (fun r : ℝ => r⁻¹ • (r • q-r • p)) (𝓝[>] 0) (𝓝 (q-p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with r hp
    rw [← smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  have hLc : Tendsto (fun r => r⁻¹ • L r) (𝓝[>] 0) (𝓝 ((1/2 : ℝ) • B)) := by
    simpa [L] using quartic_generator_chord_limit a g 0 B hm
  have hRc :
      Tendsto (fun r => r⁻¹ • R r) (𝓝[>] 0) (𝓝 (B+t • (C-B))) :=
    quartic_generator_chord_limit a g B C him
  have hL₀ : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun r => r • (r⁻¹ • L r)) (𝓝[>] 0) (𝓝 0) by
      simpa using hr₀.smul hLc).congr'
    filter_upwards [hpos] with r pos
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have hR₀ : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun r => r • (r⁻¹ • R r)) (𝓝[>] 0) (𝓝 0) by
      simpa using hr₀.smul hRc).congr'
    filter_upwards [hpos] with r pos
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have hdS : B+t • (C-B)-(1/2 : ℝ) • B = horizontal x y := by
    ext i
    fin_cases i <;> simp [B,C,horizontal,x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have hdD : Tendsto (fun r => r⁻¹ • (R r-L r)) (𝓝[>] 0) (𝓝 (horizontal x y)) := by
    simpa only [smul_sub,← hdS] using hRc.sub hLc
  have hdC : C-B = horizontal (b-1) (b*m₂-m₁) := horiz_sub _ _ _ _
  have hLB : Tendsto (fun r : ℝ => r⁻¹ • (r • B-(0 : Point))) (𝓝[>] 0)
      (𝓝 (horizontal 1 m₁)) := by simpa [B] using hdiff 0 B
  have hRC : Tendsto (fun r : ℝ => r⁻¹ • (r • C-r • B)) (𝓝[>] 0)
      (𝓝 (horizontal (b-1) (b*m₂-m₁))) := by rw [← hdC]; exact hdiff B C
  have hLgap : planarGap a 1 m₁ = 0 := by
    have hs : 1^2+m₁^2 ≠ 0 := by positivity
    rw [planarGap_eq,planarSine,(div_eq_iff hs).mpr (by simpa using h₁)]
    ring
  have hRgap : planarGap a (b-1) (b*m₂-m₁) = 0 := by
    have hs : (b-1)^2+(b*m₂-m₁)^2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hb)) (sq_nonneg _)).ne'
    have H : 2*(b-1)*(b*m₂-m₁) = (1/8)*((b-1)^2+(b*m₂-m₁)^2) := by
      rw [hbe]
      linear_combination (b-1)^2*h₃
    rw [planarGap_eq,planarSine,(div_eq_iff hs).mpr H]
    ring
  have hl := quartic_height_interpolation (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) g
    tendsto_const_nhds (hrp B) hLB (horizontal_ne_zero_of_fst one_ne_zero) ω hω
  have hr := quartic_height_interpolation (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) g
    (hrp B) (hrp C) hRC (horizontal_ne_zero_of_fst (sub_ne_zero.mpr hb.ne')) ω hω
  have hw := quartic_height_interpolation (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) g
    hL₀ hR₀ hdD (horizontal_ne_zero_of_fst hx.ne') ω hω
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpos,hl,hr,hw] with r hrp hl hr hw
  let G : Set Point := {0,r • B,r • C}
  let join := fun x y (τ : unitInterval) =>
    if (x,y) ∈ g.segmentDomain then g.segment (x,y) (τ : ℝ) else x
  let stage := KKM.HullStageDescent.stage join G
  let W := g.segment (L r,R r) (1/2)
  change W ∈ stage 2 ∧ ω*r^2 ≤ quarticObjective a r ℓ₀ ℓ₁ W
  have hZ : (0 : Point) ∈ stage 0 := by simp [stage,KKM.HullStageDescent.stage,G]
  have hB₀ : r • B ∈ stage 0 := by simp [stage,KKM.HullStageDescent.stage,G]
  have hC₀ : r • C ∈ stage 0 := by simp [stage,KKM.HullStageDescent.stage,G]
  have hLa : L r ∈ stage 1 := Or.inr ⟨0,hZ,r • B,hB₀,⟨1/2,hm⟩,by simp [join,L,hl.1]⟩
  have hRa : R r ∈ stage 1 := Or.inr ⟨r • B,hB₀,r • C,hC₀,⟨t,him⟩,by simp [join,R,hr.1]⟩
  refine ⟨Or.inr ⟨L r,hLa,R r,hRa,⟨1/2,hm⟩,by simp [join,W,hw.1]⟩,?_⟩
  have hz : quarticHeight a r ℓ₀ ℓ₁ 0 = 0 := by simp [quarticHeight,horizontalQuadratic]
  have hB' : quarticHeight a r ℓ₀ ℓ₁ (r • B) = 0 :=
    quartic_vertex_height_zero rfl (by simpa [B,horizontal] using hB)
  have hC' : quarticHeight a r ℓ₀ ℓ₁ (r • C) = 0 :=
    quartic_vertex_height_zero rfl (by simpa [C,horizontal] using hC)
  have hl' : |quarticHeight a r ℓ₀ ℓ₁ (L r)/r^2| ≤ ω := by
    simpa [L,hz,hB',hLgap] using hl.2 _ hm
  have hr' : |quarticHeight a r ℓ₀ ℓ₁ (R r)/r^2| ≤ ω := by
    simpa [R,hB',hC',hRgap] using hr.2 _ him
  have h := (abs_le.mp (hw.2 _ hm)).1
  change -ω ≤ quarticHeight a r ℓ₀ ℓ₁ W/r^2 - _ at h
  rw [coupled_midpoint_gap a x y hdir.2] at h
  have hq : ω ≤ quarticHeight a r ℓ₀ ℓ₁ W/r^2 := by
    have hgain : (-a*(x^2+y^2)/128)*(1/2)*(1-1/2) = -4*ω := by
      dsimp [ω]
      ring
    rw [hgain] at h
    rw [show (1 : ℝ)-1/2 = 1/2 by norm_num] at h
    linarith only [h,(abs_le.mp hl').1,(abs_le.mp hr').1,hω]
  have hP : 0 < r^2 := sq_pos_of_pos hrp
  have hq' := (le_div_iff₀ hP).mp hq
  calc
    _ ≤ quarticHeight a r ℓ₀ ℓ₁ W := hq'
    _ ≤ quarticObjective a r ℓ₀ ℓ₁ W := by
      have H : quarticObjective a r ℓ₀ ℓ₁ W =
          quarticHeight a r ℓ₀ ℓ₁ W+(W 2^2+W 3^2)/r := rfl
      rw [H]
      exact le_add_of_nonneg_right (by positivity)

/-- The selected triangle has an attained second-stage point of uniformly
positive scaled height. Every maximizing point of its closed short hull
has all three normalized affine slacks bounded away from zero. -/
theorem quartic_maximizers_in_triangle_interior
    {a : ℝ} (ha : 0 < a) (g : ShortExponential (acceleration a) 0) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ) (L : Fin 3 → Point →L[ℝ] ℝ) (c : Fin 3 → ℝ)
      (ω η : ℝ), 0 < ω ∧ 0 < η ∧
      (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      (B 0*C 1-B 1*C 0 ≠ 0) ∧
      (∀ i p, L i p = L i (horizontal (p 0) (p 1))) ∧
      (∀ i, c i = if i = 0 then 1 else 0) ∧
      (∀ i, L i B+c i = if i = 1 then 1 else 0) ∧
      (∀ i, L i C+c i = if i = 2 then 1 else 0) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let Q := closure (shortHull g G)
        let join := fun x y (τ : unitInterval) =>
          @ite Point ((x,y) ∈ g.segmentDomain) (Classical.propDecidable _)
            (g.segment (x,y) (τ : ℝ)) x
        (∃ W ∈ KKM.HullStageDescent.stage join G 2,
          ω*r^2 ≤ quarticObjective a r ℓ₀ ℓ₁ W) ∧
        (∃ p ∈ Q, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q p) ∧
        ∀ p ∈ Q, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q p →
          ∀ i, η ≤ physicalSlack (L i) r (c i) p/r := by
  classical
  obtain ⟨m₁,m₂,m₃,b,t,hm₁,hm₁₂,hm₂₃,hb,ht,h₁,h₂,h₃,hbe,hdir⟩ := coupled_triangle_and_feet
  let B := horizontal 1 m₁
  let C := horizontal b (b*m₂)
  let S : Set Point := {0,B,C}
  let A := horizontalQuadratic a
  let ℓ₁ := (A C/b-A B)/(m₂-m₁)
  let ℓ₀ := A B-ℓ₁*m₁
  have hb₀ : b ≠ 0 := by linarith
  have hd : m₂-m₁ ≠ 0 := (sub_pos.mpr hm₁₂).ne'
  have hd₃ : m₃-m₁ ≠ 0 := (sub_pos.mpr (hm₁₂.trans hm₂₃)).ne'
  have hB : A B = ℓ₀+ℓ₁*m₁ := by dsimp [ℓ₀]; ring
  have hC : A C = ℓ₀*b+ℓ₁*(b*m₂) := by
    have h : ℓ₁*(m₂-m₁) = A C/b-A B := div_mul_cancel₀ _ hd
    have h' := (div_mul_cancel₀ (A C) hb₀)
    dsimp [ℓ₀]
    linear_combination -b*h-h'
  obtain ⟨ω,hω,hW⟩ := quartic_positive_H2 ha g hb ht h₁ h₃ hbe hB hC hdir
  let k : Fin 3 → ℝ := ![1/8,1/4,1/8]
  let m : Fin 3 → ℝ := ![m₃,m₂,m₁]
  let e : Fin 3 → ℝ := ![(m₃-m₁)⁻¹,-(m₂-m₁)⁻¹,(b*(m₂-m₁))⁻¹]
  let L : Fin 3 → Point →L[ℝ] ℝ := fun i => e i • (ev 1 - m i • ev 0)
  let c : Fin 3 → ℝ := ![1,0,0]
  have hc (i : Fin 3) : c i = if i = 0 then 1 else 0 := by
    fin_cases i <;> norm_num [c]
  have hL (i : Fin 3) (x y : ℝ) : L i (horizontal x y) = e i*(y-m i*x) := by
    simp [L,ev,horizontal]
  have hhB (i : Fin 3) : L i B+c i = if i = 1 then 1 else 0 := by
    change L i (horizontal 1 m₁)+c i = _
    rw [hL]
    fin_cases i <;> norm_num [e,m,c] <;> field_simp
  have hhC (i : Fin 3) : L i C+c i = if i = 2 then 1 else 0 := by
    change L i (horizontal b (b*m₂))+c i = _
    rw [hL]
    fin_cases i
    · change (m₃-m₁)⁻¹*(b*m₂-m₃*b)+1 = 0
      have hbc : b*(m₂-m₃) = -(m₃-m₁) := by linear_combination hbe
      rw [show b*m₂-m₃*b = b*(m₂-m₃) by ring,hbc,mul_neg,inv_mul_cancel₀ hd₃]
      norm_num
    · change (-(m₂-m₁)⁻¹)*(b*m₂-m₂*b)+0 = 0
      ring
    · change (b*(m₂-m₁))⁻¹*(b*m₂-m₁*b)+0 = 1
      rw [show b*m₂-m₁*b = b*(m₂-m₁) by ring,add_zero,inv_mul_cancel₀ (mul_ne_zero hb₀ hd)]
  let D := 1+speedSq B+speedSq C
  have hBsq : 0 ≤ speedSq B := by unfold speedSq; positivity
  have hCsq : 0 ≤ speedSq C := by unfold speedSq; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  let δ := ω/(2*D)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδD : δ*D ≤ ω/2 := by
    dsimp [δ]
    exact le_of_eq (by field_simp [hD.ne']; ring)
  have hbounded : Bornology.IsBounded S := (show S.Finite by simp [S]).isBounded
  have hhor : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0 := by
    intro p hp
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  have hobj : ∀ p ∈ S, horizontalQuadratic a p = ℓ₀*p 0+ℓ₁*p 1 := by
    intro p hp
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · simp [horizontalQuadratic]
    · simpa [B,horizontal] using hB
    · simpa [C,horizontal] using hC
  have hR : ∀ p ∈ S, speedSq p ≤ D := by
    intro p hp
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · simpa [speedSq] using hD.le
    · dsimp [D]; linarith
    · dsimp [D]; linarith
  have hsk (i : Fin 3) : k i = 1/8 ∨ k i = 1/4 := by
    fin_cases i <;> norm_num [k]
  have hsm (i : Fin 3) : 2*m i = k i*(1+(m i)^2) := by
    fin_cases i
    · exact h₃
    · exact h₂
    · exact h₁
  have hse (i : Fin 3) : e i ≠ 0 := by
    fin_cases i <;> simp [e,hd,hd₃,hb₀]
  have hsl (i : Fin 3) (p : Point) (hp : p ∈ S) :
      L i p+c i = 0 ∨ L i p+c i = 1 := by
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    have aux (j : Fin 3) : (if i = j then (1 : ℝ) else 0) = 0 ∨
        (if i = j then (1 : ℝ) else 0) = 1 := by split <;> simp
    rcases hp with rfl|rfl|rfl
    · simpa only [map_zero,zero_add,hc] using aux 0
    · simpa only [hhB] using aux 1
    · simpa only [hhC] using aux 2
  obtain ⟨M,hM,hbar⟩ :=
    quartic_three_edge_barriers ha.le hδ g S hbounded hhor hobj hR L c m k e hsk hsm hse hL hsl
  let η := min (ω/(2*M 0)) (min (ω/(2*M 1)) (ω/(2*M 2)))
  have hη : 0 < η := lt_min (div_pos hω (by linarith [hM 0]))
    (lt_min (div_pos hω (by linarith [hM 1])) (div_pos hω (by linarith [hM 2])))
  have hmin (i : Fin 3) : η ≤ ω/(2*M i) := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hdet : B 0*C 1-B 1*C 0 ≠ 0 := by
    change 1*(b*m₂)-m₁*b ≠ 0
    rw [show 1*(b*m₂)-m₁*b = b*(m₂-m₁) by ring]
    exact mul_ne_zero hb₀ hd
  have hproj (i : Fin 3) (p : Point) : L i p = L i (horizontal (p 0) (p 1)) := by
    simp [L,ev,horizontal]
  obtain ⟨_,_,hcpt⟩ := quartic_trap_normal_slab a g hbounded hhor
  refine ⟨B,C,ℓ₀,ℓ₁,L,c,ω,η,hω,hη,⟨rfl,rfl,rfl,rfl⟩,hdet,hproj,hc,hhB,hhC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hW,hbar,hcpt] with r hr hpW hpbar hcomp
  have hrr : 0 < r := hr
  let G : Set Point := {0,r • B,r • C}
  have hG : (r • ·) '' S = G := by simp [S,G,Set.image_insert_eq,Set.image_singleton]
  obtain ⟨hwMem,hwVal⟩ := hpW
  have hwHull : g.segment (g.segment (0,r • B) (1/2),
      g.segment (r • B,r • C) t) (1/2) ∈ shortHull g G :=
    mem_iUnion.mpr ⟨2,hwMem⟩
  have hcpt' : IsCompact (closure (shortHull g G)) := by
    have H := hcomp.1
    rwa [hG] at H
  have hcont : Continuous (quarticObjective a r ℓ₀ ℓ₁) := by
    unfold quarticObjective horizontalQuadratic
    fun_prop
  refine ⟨⟨_,hwMem,hwVal⟩,
    hcpt'.exists_isMaxOn ⟨_,subset_closure hwHull⟩ hcont.continuousOn,?_⟩
  intro p hp hmax i
  have hmax' := hwVal.trans (hmax (subset_closure hwHull))
  have hb' (i : Fin 3) := hpbar p (by rwa [hG]) i
  have hn : 0 ≤ speedSq p := by unfold speedSq; positivity
  exact (hmin i).trans (coupled_maximizer_slack_margin hrr hδ.le hn hδD hmax'
    M (fun i => physicalSlack (L i) r (c i) p) hM hb' i)

end
end KKM.CoupledQuarticSpray
