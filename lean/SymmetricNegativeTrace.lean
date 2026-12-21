import SymmetricHadamardFlat
import HadamardAtlasComparison
import RealSpaceFormChords
import SmoothExponentialChart

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace unitInterval
namespace KKM.SymmetricNegativeTrace
open GaussLemma InterpolationRauch ParallelJacobi CovariantJacobi RadialJacobiIsometry
open CoordinateCurvature ShortGeodesicChart VariationalFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar hyperbolic Jacobi mode in a fixed parallel frame. -/
theorem jacobi_hyperbolic_mode (B : E →L[ℝ] E) (l : ℝ) (hl : l ≠ 0) (w : E)
    (hw : B w = -(l^2) • w) {j dj : ℝ → E}
    (hj : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt j (dj t) (Icc 0 1) t ∧
      HasDerivWithinAt dj (-(B (j t))) (Icc 0 1) t)
    (h0 : j 0 = 0 ∧ dj 0 = w) :
    j 1 = (Real.sinh l / l) • w := by
  let z := fun t : ℝ => (Real.sinh (l*t) / l) • w
  let dz := fun t : ℝ => Real.cosh (l*t) • w
  have hz (t : ℝ) : HasDerivAt z (dz t) t := by
    have h := (((Real.hasDerivAt_sinh (l*t)).comp t
      ((hasDerivAt_id t).const_mul l)).div_const l).smul_const w
    simpa only [z,dz,Function.comp_apply,id_eq,mul_one,mul_div_cancel_right₀ _ hl] using h
  have hdz (t : ℝ) : HasDerivAt dz ((l * Real.sinh (l*t)) • w) t := by
    have h := ((Real.hasDerivAt_cosh (l*t)).comp t
      ((hasDerivAt_id t).const_mul l)).smul_const w
    simpa only [dz,Function.comp_apply,id_eq,mul_one,mul_comm (Real.sinh _) l] using h
  have hh (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt z (dz t) (Icc 0 1) t ∧
      HasDerivWithinAt dz (-(B (z t))) (Icc 0 1) t := by
    refine ⟨(hz t).hasDerivWithinAt,?_⟩
    have he : -(B (z t)) = (l * Real.sinh (l*t)) • w := by
      dsimp [z]
      rw [map_smul,hw,smul_smul,← neg_smul]
      congr 1
      field_simp
      ring
    rw [he]
    exact (hdz t).hasDerivWithinAt
  have he := jacobi_ivp_compare B hj hh
    (show j 0 = z 0 ∧ dj 0 = dz 0 by simpa [z,dz] using h0)
    (show (1:ℝ) ∈ Icc 0 1 by exact ⟨zero_le_one,le_rfl⟩)
  simpa only [z,mul_one] using he


set_option maxHeartbeats 1800000 in
/-- The transverse metric in global normal coordinates of a space form.
The coefficient is obtained from the actual Jacobi field in a parallel
frame, with the affine radial parameter. -/
theorem normal_metric_transverse [FiniteDimensional ℝ E] [CompleteSpace E]
    (m : MetricConnection E) (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (k : ℝ) (hk : k < 0)
    (hR : ∀ x a b c, riemann m.Γ x a b c =
      k • (m.g x b c • a - m.g x a c • b))
    (v w z : E) (hv : v ≠ 0) (hw : ⟪w,v⟫_ℝ = 0) (hz : ⟪z,v⟫_ℝ = 0) :
    let l := Real.sqrt (-k) * ‖v‖
    m.g v w z = (Real.sinh l / l)^2 * ⟪w,z⟫_ℝ := by
  let l := Real.sqrt (-k) * ‖v‖
  have hl : 0 < l := mul_pos (Real.sqrt_pos.2 (neg_pos.mpr hk)) (norm_pos_iff.mpr hv)
  have hl2 : l^2 = -k * ⟪v,v⟫_ℝ := by
    dsimp [l]
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ -k), real_inner_self_eq_norm_sq]
  let J := Icc (0:ℝ) 1
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  let γ := normalRay v
  have hγ (t : ℝ) (_ : t ∈ J) : HasDerivWithinAt γ
      (ShortGeodesicChart.spray (christoffelAcceleration m.Γ) (γ t)) J t := by
    have h := (((hasDerivAt_id t).smul_const v).prodMk
      (hasDerivAt_const t v)).hasDerivWithinAt (s := J)
    simpa only [γ,normalRay,ShortGeodesicChart.spray,christoffelAcceleration,
      hrad,neg_zero,id_eq,one_smul] using h
  have hc : ContinuousOn (fun t => m.Γ (γ t).1 (γ t).2) J := by
    change ContinuousOn (fun t => m.Γ (t • v) v) J
    exact ((hΓ.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hc
  have hm (t : ℝ) (_ : t ∈ J) : (γ t).1 ∈ m.domain := by simp [hdom]
  have hp (t : ℝ) (ht : t ∈ J) (a b : E) :
      m.g (t • v) (P.P t a) (P.P t b) = ⟪a,b⟫_ℝ := by
    simpa only [γ,normalRay,zero_smul,hzero] using parallel_metric P hγ hm a b ht
  have hvP (t : ℝ) (ht : t ∈ J) : P.P t v = v := parallel_velocity P hγ ht
  let B := curvatureOperator m.Γ 0 v
  have hB (t : ℝ) (ht : t ∈ J) (a : E) :
      P.Q t (curvatureOperator m.Γ (t • v) v (P.P t a)) = B a := by
    have h₁ : m.g (t • v) v v = ⟪v,v⟫_ℝ := by
      simpa only [hvP t ht] using hp t ht v v
    have h₂ : m.g (t • v) (P.P t a) v = ⟪a,v⟫_ℝ := by
      simpa only [hvP t ht] using hp t ht a v
    have hQ : P.Q t v = v := by
      calc
        P.Q t v = P.Q t (P.P t v) := congrArg (P.Q t) (hvP t ht).symm
        _ = v := P.QP t ht v
    change P.Q t (riemann m.Γ (t • v) (P.P t a) v v) = riemann m.Γ 0 a v v
    rw [hR, hR, h₁,h₂,hzero,hzero]
    simp only [map_smul,map_sub,P.QP t ht,hQ]
  have hBw (a : E) (ha : ⟪a,v⟫_ℝ = 0) : B a = -(l^2) • a := by
    change riemann m.Γ 0 a v v = _
    rw [hR,hzero,hzero,ha,zero_smul,sub_zero,hl2]
    simp only [smul_smul,neg_mul,neg_neg]
  have hq (a : E) (ha : ⟪a,v⟫_ℝ = 0) : P.Q 1 a = (Real.sinh l / l) • a := by
    let Y := fun (t : ℝ) => (t • a, a + m.Γ (t • v) v (t • a))
    let j := fun t => P.Q t (Y t).1
    let dj := fun t => P.Q t (Y t).2
    have hY : IsCovariantJacobi m.Γ γ Y :=
      normal_ray_jacobi m hdom (hΓ.of_le (by norm_num)) hrad v a
    have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt j (dj t) J t ∧
        HasDerivWithinAt dj (-(B (j t))) J t := by
      obtain ⟨h₁,h₂⟩ := jacobi_in_parallel_frame P hY (U := fun _ => v) (l := 1)
        (fun _ _ => (one_smul ℝ v).symm) t ht
      have heq : P.Q t (curvatureOperator m.Γ (γ t).1 v (P.P t (j t))) = B (j t) :=
        hB t ht _
      change HasDerivWithinAt dj (-(1:ℝ)^2 •
        (P.Q t (curvatureOperator m.Γ (γ t).1 v (P.P t (j t))))) J t at h₂
      refine ⟨h₁,?_⟩
      simpa only [one_pow,neg_smul,one_smul,heq] using h₂
    have he := jacobi_hyperbolic_mode B l hl.ne' a (hBw a ha) hd
      (show j 0 = 0 ∧ dj 0 = a by simp [j,dj,Y,P.Q₀])
    simpa only [j,Y,one_smul] using he
  have he := hp 1 h1 (P.Q 1 w) (P.Q 1 z)
  rw [P.PQ 1 h1,P.PQ 1 h1,one_smul] at he
  rw [hq w hw,hq z hz,real_inner_smul_left,real_inner_smul_right] at he
  change m.g v w z = (Real.sinh l / l)^2 * ⟪w,z⟫_ℝ
  rw [he]
  ring


set_option maxHeartbeats 1800000 in
/-- Full polar form of the radial normal metric. -/
theorem normal_metric_polar [FiniteDimensional ℝ E] [CompleteSpace E]
    (m : MetricConnection E) (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (k : ℝ) (hk : k < 0)
    (hR : ∀ x a b c, riemann m.Γ x a b c =
      k • (m.g x b c • a - m.g x a c • b))
    (v w z : E) (hv : v ≠ 0) :
    let l := Real.sqrt (-k) * ‖v‖
    m.g v w z = ⟪w,z⟫_ℝ + ((Real.sinh l / l)^2 - 1) *
      (⟪w,z⟫_ℝ - ⟪w,v⟫_ℝ * ⟪z,v⟫_ℝ / ⟪v,v⟫_ℝ) := by
  let l := Real.sqrt (-k) * ‖v‖
  let α := ⟪w,v⟫_ℝ / ⟪v,v⟫_ℝ
  let β := ⟪z,v⟫_ℝ / ⟪v,v⟫_ℝ
  let u := w - α • v
  let d := z - β • v
  have hvv : ⟪v,v⟫_ℝ ≠ 0 := by simpa only [real_inner_self_eq_norm_sq] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hα : α * ⟪v,v⟫_ℝ = ⟪w,v⟫_ℝ := div_mul_cancel₀ _ hvv
  have hβ : β * ⟪v,v⟫_ℝ = ⟪z,v⟫_ℝ := div_mul_cancel₀ _ hvv
  have hu : ⟪u,v⟫_ℝ = 0 := by
    simp only [u,inner_sub_left,real_inner_smul_left]
    linarith
  have hd : ⟪d,v⟫_ℝ = 0 := by
    simp only [d,inner_sub_left,real_inner_smul_left]
    linarith
  have he := normal_metric_transverse m hdom hΓ hzero hrad k hk hR v u d hv hu hd
  change m.g v u d = (Real.sinh l / l)^2 * ⟪u,d⟫_ℝ at he
  have hgv (x : E) : m.g v v x = ⟪v,x⟫_ℝ := normal_gauss m hdom hzero hrad v x
  have hvg (x : E) : m.g v x v = ⟪x,v⟫_ℝ := by
    rw [m.symmetric v (by simp [hdom]) x v, hgv, real_inner_comm]
  have hw : w = u + α • v := by dsimp [u]; module
  have hz : z = d + β • v := by dsimp [d]; module
  have hd' : ⟪v,d⟫_ℝ = 0 := (real_inner_comm _ _).trans hd
  have hwhole : m.g v w z = m.g v u d + α * β * ⟪v,v⟫_ℝ := by
    conv_lhs => rw [hw, hz]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hgv,hvg,
      hu, hd', hd, mul_zero,add_zero,zero_add]
    ring
  have hinner : ⟪w,z⟫_ℝ = ⟪u,d⟫_ℝ + α * β * ⟪v,v⟫_ℝ := by
    conv_lhs => rw [hw, hz]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hu,hd',hd,mul_zero,add_zero,zero_add]
    ring
  have hquot : ⟪w,v⟫_ℝ * ⟪z,v⟫_ℝ / ⟪v,v⟫_ℝ = α * β * ⟪v,v⟫_ℝ := by
    rw [← hα, ← hβ]
    field_simp
    ring
  change m.g v w z = ⟪w,z⟫_ℝ + ((Real.sinh l / l)^2 - 1) *
    (⟪w,z⟫_ℝ - ⟪w,v⟫_ℝ * ⟪z,v⟫_ℝ / ⟪v,v⟫_ℝ)
  rw [hwhole,he,hquot,hinner]
  ring


/-- The radial change from normal coordinates to Klein coordinates. -/
noncomputable def kleinRadial (k : ℝ) (v : E) : E :=
  (Real.tanh (Real.sqrt (-k) * ‖v‖) / (Real.sqrt (-k) * ‖v‖)) • v

private theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos _).le

private theorem tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _)]
  have h := Real.cosh_sq_sub_sinh_sq x
  have hc := Real.cosh_pos x
  nlinarith [sq_nonneg (Real.cosh x - Real.sinh x)]

private theorem tanh_exp (x : ℝ) :
    Real.tanh x = (Real.exp (2*x) - 1) / (Real.exp (2*x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show 2*x = x+x by ring, Real.exp_add, Real.exp_neg]
  have h := (Real.exp_pos x).ne'
  field_simp

private theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  rw [tanh_exp, tanh_exp, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := Real.exp_lt_exp.mpr (show 2*x < 2*y by linarith)
  nlinarith

private theorem exists_tanh {y : ℝ} (hy : -1 < y) (hy' : y < 1) :
    ∃ x : ℝ, Real.tanh x = y := by
  let r := (1+y)/(1-y)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  refine ⟨Real.log r / 2, ?_⟩
  rw [tanh_exp, show 2 * (Real.log r / 2) = Real.log r by ring, Real.exp_log hr]
  dsimp [r]
  have h : 1 - y ≠ 0 := by linarith
  field_simp
  ring

theorem kleinRadial_norm (k : ℝ) (hk : k < 0) (v : E) :
    ‖kleinRadial k v‖ = Real.tanh (Real.sqrt (-k) * ‖v‖) / Real.sqrt (-k) := by
  have hs : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (by linarith)
  by_cases hv : v = 0
  · simp [hv, kleinRadial]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht := tanh_nonneg (mul_nonneg hs.le hn.le)
  rw [kleinRadial, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ht (mul_nonneg hs.le hn.le))]
  field_simp
  ring

theorem kleinRadial_density (k : ℝ) (hk : k < 0) (v : E) :
    RealSpaceFormChart.density k (kleinRadial k v) =
      (Real.cosh (Real.sqrt (-k) * ‖v‖))⁻¹ ^ 2 := by
  have hs : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (by linarith)
  have hs2 := Real.sq_sqrt (show 0 ≤ -k by linarith)
  let s := Real.sqrt (-k)
  let c := Real.cosh (s * ‖v‖)
  let d := Real.sinh (s * ‖v‖)
  have hc : c ≠ 0 := (Real.cosh_pos _).ne'
  have h : c^2 - d^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hks : k / s^2 = -1 := by
    dsimp [s]
    rw [hs2]
    field_simp [ne_of_lt hk]
  rw [RealSpaceFormChart.density, real_inner_self_eq_norm_sq, kleinRadial_norm k hk,
    Real.tanh_eq_sinh_div_cosh]
  change 1 + k * ((d / c) / s)^2 = c⁻¹ ^ 2
  calc
    _ = 1 + (k / s^2) * (d / c)^2 := by ring
    _ = 1 - (d / c)^2 := by rw [hks]; ring
    _ = c⁻¹ ^ 2 := by field_simp; nlinarith

theorem kleinRadial_mem (k : ℝ) (hk : k < 0) (v : E) :
    kleinRadial k v ∈ RealSpaceFormChart.domain k := by
  change 0 < RealSpaceFormChart.density k (kleinRadial k v)
  rw [kleinRadial_density k hk]
  positivity

theorem kleinRadial_injective (k : ℝ) (hk : k < 0) :
    Function.Injective (kleinRadial (E := E) k) := by
  have hs : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (by linarith)
  intro x y h
  have hn := congrArg norm h
  rw [kleinRadial_norm k hk, kleinRadial_norm k hk] at hn
  have ht : Real.tanh (Real.sqrt (-k) * ‖x‖) = Real.tanh (Real.sqrt (-k) * ‖y‖) :=
    (div_left_inj' hs.ne').mp hn
  have he : ‖x‖ = ‖y‖ := (mul_left_cancel₀ hs.ne' (tanh_strictMono.injective ht))
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by simpa [hx] using he.symm)
    simp [hx,hy]
  have hp : 0 < Real.tanh (Real.sqrt (-k) * ‖x‖) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hs (norm_pos_iff.mpr hx))) (Real.cosh_pos _)
  change _ • x = _ • y at h
  rw [← he] at h
  exact (smul_right_injective E (div_ne_zero hp.ne' (mul_ne_zero hs.ne' (norm_ne_zero_iff.mpr hx)))) h

theorem kleinRadial_surj (k : ℝ) (hk : k < 0) {y : E}
    (hy : y ∈ RealSpaceFormChart.domain k) : ∃ v, kleinRadial k v = y := by
  let s := Real.sqrt (-k)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s^2 = -k := Real.sq_sqrt (by linarith)
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [kleinRadial,hy0]⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy' : 0 < 1 + k * ‖y‖^2 := by
    simpa only [RealSpaceFormChart.domain,Set.mem_setOf_eq,RealSpaceFormChart.density,
      real_inner_self_eq_norm_sq] using hy
  have hq : s * ‖y‖ < 1 := by
    have he : (s * ‖y‖)^2 = -k * ‖y‖^2 := by rw [mul_pow,hs2]
    nlinarith [mul_pos hs hn]
  obtain ⟨u,hu⟩ := exists_tanh (show -1 < s*‖y‖ by have := mul_pos hs hn; linarith) hq
  have hu0 : 0 < u := tanh_strictMono.lt_iff_lt.mp (by
    rw [Real.tanh_zero,hu]
    exact mul_pos hs hn)
  let v := (u / (s * ‖y‖)) • y
  have hv : s * ‖v‖ = u := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hu0 (mul_pos hs hn))]
    field_simp
    ring
  refine ⟨v,?_⟩
  change (Real.tanh (s * ‖v‖) / (s * ‖v‖)) • v = y
  rw [hv,hu]
  dsimp [v]
  rw [smul_smul]
  have he : s * ‖y‖ / u * (u / (s * ‖y‖)) = 1 := by
    field_simp
  rw [he,one_smul]

theorem kleinRadial_range (k : ℝ) (hk : k < 0) :
    Set.range (kleinRadial (E := E) k) = RealSpaceFormChart.domain k := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact kleinRadial_mem k hk v
  · exact kleinRadial_surj k hk

private theorem hasDerivAt_tanh_aux (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) /
      Real.cosh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq x
    field_simp
    nlinarith
  rw [show Real.tanh = (fun y => Real.sinh y / Real.cosh y) from funext Real.tanh_eq_sinh_div_cosh]
  exact h.congr_deriv he

set_option maxHeartbeats 1800000 in
theorem kleinRadial_fderiv (k : ℝ) (hk : k < 0) (v : E) (hv : v ≠ 0) :
    let s := Real.sqrt (-k)
    let l := s * ‖v‖
    HasFDerivAt (kleinRadial k)
      ((Real.tanh l / l) • ContinuousLinearMap.id ℝ E +
        (((((Real.cosh l)⁻¹)^2 * l - Real.tanh l) / l^2) •
          ((s / ‖v‖) • innerSL ℝ v)).smulRight v) v := by
  let s := Real.sqrt (-k)
  let l := s * ‖v‖
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hl : l ≠ 0 := (mul_pos hs hn).ne'
  have hnD : HasFDerivAt (fun x : E => ‖x‖) ((‖v‖)⁻¹ • innerSL ℝ v) v := by
    have h := ((hasFDerivAt_id v).norm_sq).sqrt (show ‖v‖^2 ≠ 0 by positivity)
    convert h using 1
    · ext x
      simp only [id_eq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    · ext x
      simp only [id_eq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),
        smul_apply,comp_apply,innerSL_apply,smul_eq_mul]
      field_simp
      ring
  have hL : HasFDerivAt (fun x : E => s * ‖x‖) ((s / ‖v‖) • innerSL ℝ v) v := by
    simpa only [smul_smul,div_eq_mul_inv] using hnD.const_mul s
  have hA := ((hasDerivAt_tanh_aux l).div (hasDerivAt_id l) hl).comp_hasFDerivAt v hL
  have hφ := hA.smul (hasFDerivAt_id v)
  simpa only [kleinRadial,Function.comp_apply,Pi.div_apply,id_eq,mul_one] using hφ


set_option maxHeartbeats 1800000 in
/-- Algebra of the Klein metric under a radial differential. -/
theorem klein_radial_pairing (v w z : E) (a b d A k : ℝ)
    (hv : v ≠ 0) (hd : d ≠ 0)
    (hab : a + b * ⟪v,v⟫_ℝ = d)
    (ha : a^2 = d * A) (hk : d = 1 + k * a^2 * ⟪v,v⟫_ℝ) :
    d⁻¹ * ⟪a • w + (b * ⟪v,w⟫_ℝ) • v,
        a • z + (b * ⟪v,z⟫_ℝ) • v⟫_ℝ -
      (k * d⁻¹^2) *
        (⟪a • v, a • w + (b * ⟪v,w⟫_ℝ) • v⟫_ℝ *
         ⟪a • v, a • z + (b * ⟪v,z⟫_ℝ) • v⟫_ℝ) =
      A * ⟪w,z⟫_ℝ + (1-A) * (⟪v,w⟫_ℝ * ⟪v,z⟫_ℝ / ⟪v,v⟫_ℝ) := by
  have hvv : ⟪v,v⟫_ℝ ≠ 0 := by
    simpa only [real_inner_self_eq_norm_sq] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have h₁ : d⁻¹ * a^2 = A := by
    rw [ha, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have h₂ : d⁻¹ * (2*a*b+b^2*⟪v,v⟫_ℝ) - k*d⁻¹^2*(a*d)^2 =
      (1-A)/⟪v,v⟫_ℝ := by
    have h : 2*a*b+b^2*⟪v,v⟫_ℝ = (d^2-a^2)/⟪v,v⟫_ℝ := by
      apply (eq_div_iff hvv).2
      have hh := congrArg (fun t : ℝ => t^2) hab
      change (a + b * ⟪v,v⟫_ℝ)^2 = d^2 at hh
      nlinarith only [hh]
    have h₀ : d⁻¹^2 * (a*d)^2 = a^2 := by
      field_simp
      ring
    have h₃ : d^2-a^2-k*d*a^2*⟪v,v⟫_ℝ = d*(1-A) := by
      linear_combination d * hk - ha
    rw [h]
    rw [mul_assoc k, h₀]
    calc
      _ = (d^2-a^2-k*d*a^2*⟪v,v⟫_ℝ) / (d*⟪v,v⟫_ℝ) := by
        field_simp
        ring
      _ = _ := by rw [h₃]; field_simp; ring
  have hpair (x : E) :
      ⟪a • v, a • x + (b * ⟪v,x⟫_ℝ) • v⟫_ℝ = a*d*⟪v,x⟫_ℝ := by
    simp only [inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [← hab]
    ring
  have hexp :
      ⟪a • w + (b * ⟪v,w⟫_ℝ) • v, a • z + (b * ⟪v,z⟫_ℝ) • v⟫_ℝ =
        a^2*⟪w,z⟫_ℝ + (2*a*b+b^2*⟪v,v⟫_ℝ)*(⟪v,w⟫_ℝ * ⟪v,z⟫_ℝ) := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm w v]
    ring
  rw [hpair w,hpair z,hexp]
  calc
    _ = (d⁻¹*a^2)*⟪w,z⟫_ℝ +
        (d⁻¹*(2*a*b+b^2*⟪v,v⟫_ℝ)-k*d⁻¹^2*(a*d)^2) *
          (⟪v,w⟫_ℝ*⟪v,z⟫_ℝ) := by ring
    _ = _ := by rw [h₁,h₂]; ring

set_option maxHeartbeats 2400000 in
/-- Pullback of the projective metric away from the center. -/
theorem kleinRadial_metric_nonzero [FiniteDimensional ℝ E] [CompleteSpace E]
    (m : MetricConnection E) (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (k : ℝ) (hk : k < 0)
    (hR : ∀ x a b c, riemann m.Γ x a b c =
      k • (m.g x b c • a - m.g x a c • b))
    (v w z : E) (hv : v ≠ 0) :
    (RealSpaceFormChart.model k).g (kleinRadial k v)
      (fderiv ℝ (kleinRadial k) v w) (fderiv ℝ (kleinRadial k) v z) = m.g v w z := by
  let s := Real.sqrt (-k)
  let l := s * ‖v‖
  let a := Real.tanh l / l
  let d := (Real.cosh l)⁻¹^2
  let A := (Real.sinh l / l)^2
  let b := ((d*l - Real.tanh l)/l^2) * (s/‖v‖)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hl : 0 < l := mul_pos hs hn
  have hc : Real.cosh l ≠ 0 := (Real.cosh_pos _).ne'
  have hd : d ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
  have hab : a + b * ⟪v,v⟫_ℝ = d := by
    dsimp only [a,b,l]
    rw [real_inner_self_eq_norm_sq]
    field_simp
    ring
  have ha : a^2 = d * A := by
    dsimp only [a,d,A]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hφ : kleinRadial k v = a • v := rfl
  have hden : RealSpaceFormChart.density k (kleinRadial k v) = d :=
    kleinRadial_density k hk v
  have hkd : d = 1 + k*a^2*⟪v,v⟫_ℝ := by
    rw [← hden,hφ,RealSpaceFormChart.density]
    simp only [real_inner_smul_left,real_inner_smul_right]
    ring
  have hder (x : E) : fderiv ℝ (kleinRadial k) v x = a • x + (b * ⟪v,x⟫_ℝ) • v := by
    rw [(kleinRadial_fderiv k hk v hv).fderiv]
    change (((a • ContinuousLinearMap.id ℝ E +
      (((d*l - Real.tanh l)/l^2) • ((s/‖v‖) • innerSL ℝ v)).smulRight v) :
      E →L[ℝ] E) x) = _
    simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,smulRight_apply,
      innerSL_apply,smul_eq_mul]
    dsimp only [b]
    congr 1
    congr 1
    ring
  have hmet := normal_metric_polar m hdom hΓ hzero hrad k hk hR v w z hv
  change m.g v w z = ⟪w,z⟫_ℝ + (A-1) *
    (⟪w,z⟫_ℝ - ⟪w,v⟫_ℝ * ⟪z,v⟫_ℝ / ⟪v,v⟫_ℝ) at hmet
  rw [RealSpaceFormChart.g_apply,hden,hφ,hder,hder]
  rw [klein_radial_pairing v w z a b d A k hv hd hab ha hkd, hmet]
  have hwv : ⟪w,v⟫_ℝ = ⟪v,w⟫_ℝ := real_inner_comm _ _
  have hzv : ⟪z,v⟫_ℝ = ⟪v,z⟫_ℝ := real_inner_comm _ _
  rw [hwv,hzv]
  ring

private noncomputable def tanhc (x : ℝ) : ℝ := if x = 0 then 1 else Real.tanh x / x

private theorem continuousAt_tanhc : ContinuousAt tanhc 0 := by
  have h : HasDerivAt Real.tanh 1 0 := by
    simpa using hasDerivAt_tanh_aux 0
  have hc := h.continuousAt_div
  have he : Function.update (fun x : ℝ => (Real.tanh x - Real.tanh 0) / (x - 0)) 0 1 = tanhc := by
    funext x
    by_cases hx : x = 0
    · subst x; simp [tanhc]
    · simp [Function.update_of_ne hx,tanhc,hx]
  rw [he] at hc
  exact hc

private theorem kleinRadial_eq_tanhc (k : ℝ) (hk : k < 0) (x : E) :
    kleinRadial k x = tanhc (Real.sqrt (-k) * ‖x‖) • x := by
  by_cases hx : x = 0
  · simp [hx,kleinRadial]
  have hs : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  simp only [kleinRadial,tanhc,if_neg (mul_ne_zero hs (norm_ne_zero_iff.mpr hx))]

theorem kleinRadial_fderiv_zero (k : ℝ) (hk : k < 0) :
    HasFDerivAt (kleinRadial (E := E) k) (ContinuousLinearMap.id ℝ E) 0 := by
  have hL : ContinuousAt (fun x : E => Real.sqrt (-k) * ‖x‖) 0 :=
    continuousAt_const.mul continuous_norm.continuousAt
  have hc : ContinuousAt (fun x : E => tanhc (Real.sqrt (-k) * ‖x‖)) 0 := by
    have h : ContinuousAt tanhc (Real.sqrt (-k) * ‖(0:E)‖) := by
      simpa using continuousAt_tanhc
    exact h.comp_of_eq hL (by simp)
  apply hasFDerivAt_iff_tendsto.mpr
  have hh : Tendsto (fun x : E => |tanhc (Real.sqrt (-k) * ‖x‖) - 1|) (𝓝 0) (𝓝 0) := by
    have hsub : ContinuousAt (fun x : E => tanhc (Real.sqrt (-k) * ‖x‖) - 1) 0 :=
      hc.sub continuousAt_const
    simpa only [norm_zero,mul_zero,show tanhc 0 = 1 by simp [tanhc],sub_self,abs_zero] using
      hsub.abs.tendsto
  apply hh.congr'
  filter_upwards [] with x
  simp only [sub_zero,ContinuousLinearMap.id_apply,kleinRadial_eq_tanhc k hk,smul_zero,
    norm_smul,Real.norm_eq_abs]
  by_cases hx : x = 0
  · simp [hx,tanhc]
  rw [show tanhc (Real.sqrt (-k) * ‖x‖) • x - x =
      (tanhc (Real.sqrt (-k) * ‖x‖) - 1) • x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs]
  field_simp

theorem kleinRadial_metric_zero (k : ℝ) (hk : k < 0) (w z : E) :
    (RealSpaceFormChart.model k).g (kleinRadial k (0:E))
      (fderiv ℝ (kleinRadial k) 0 w) (fderiv ℝ (kleinRadial k) 0 z) = ⟪w,z⟫_ℝ := by
  rw [(kleinRadial_fderiv_zero k hk).fderiv]
  simp only [kleinRadial,smul_zero,ContinuousLinearMap.id_apply,RealSpaceFormChart.g_zero]

/-- Inverse radial parameter on the Klein ball. -/
private noncomputable def atanhAux (t : ℝ) : ℝ := Real.log ((1+t)/(1-t)) / 2

private theorem tanh_atanhAux {t : ℝ} (ht : -1 < t) (ht' : t < 1) :
    Real.tanh (atanhAux t) = t := by
  have hr : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  rw [atanhAux,tanh_exp,show 2 * (Real.log ((1+t)/(1-t)) / 2) =
    Real.log ((1+t)/(1-t)) by ring,Real.exp_log hr]
  have h : 1-t ≠ 0 := by linarith
  field_simp
  ring

private theorem atanhAux_tanh {t : ℝ} (ht : 0 ≤ t) : atanhAux (Real.tanh t) = t := by
  apply tanh_strictMono.injective
  rw [tanh_atanhAux (by have := tanh_nonneg ht; linarith) (tanh_lt_one t)]

private theorem hasDerivAt_atanhAux_zero : HasDerivAt atanhAux 1 0 := by
  have h₁ := (hasDerivAt_const (0:ℝ) 1).add (hasDerivAt_id 0)
  have h₂ := (hasDerivAt_const (0:ℝ) 1).sub (hasDerivAt_id 0)
  have h := (((h₁.div h₂ (by norm_num)).log (by norm_num)).div_const 2)
  convert h using 1
  norm_num [atanhAux]

private noncomputable def atanhc (t : ℝ) : ℝ :=
  if t = 0 then 1 else atanhAux t / t

private theorem continuousAt_atanhc_zero : ContinuousAt atanhc 0 := by
  have hc := hasDerivAt_atanhAux_zero.continuousAt_div
  have he : Function.update (fun x : ℝ => (atanhAux x - atanhAux 0) / (x-0)) 0 1 = atanhc := by
    funext x
    by_cases hx : x = 0
    · subst x
      simp [atanhc]
    · simp [Function.update_of_ne hx,atanhc,hx,atanhAux]
  rw [he] at hc
  exact hc

private theorem continuousAt_atanhc {t : ℝ} (ht : -1 < t) (ht' : t < 1) :
    ContinuousAt atanhc t := by
  by_cases hz : t = 0
  · simpa [hz] using continuousAt_atanhc_zero
  have hc : ContinuousAt atanhAux t := by
    unfold atanhAux
    exact (((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by linarith : 1-t ≠ 0)).log
      (ne_of_gt (div_pos (by linarith : 0 < 1+t) (by linarith : 0 < 1-t)))).div_const 2
  have hh : ContinuousAt (fun x => atanhAux x / x) t := hc.div continuousAt_id hz
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with x hx
  simp [atanhc,hx]

/-- Inverse coordinate map, restricted to the positive-density domain. -/
noncomputable def kleinUnradial (k : ℝ) (y : E) : E :=
  (atanhc (Real.sqrt (-k) * ‖y‖)) • y

theorem kleinUnradial_leftInverse (k : ℝ) (hk : k < 0) (x : E) :
    kleinUnradial k (kleinRadial k x) = x := by
  let s := Real.sqrt (-k)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  by_cases hx : x = 0
  · simp [hx,kleinUnradial,kleinRadial]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hl : 0 < s*‖x‖ := mul_pos hs hn
  have ht : 0 < Real.tanh (s*‖x‖) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hl) (Real.cosh_pos _)
  have he : s * ‖kleinRadial k x‖ = Real.tanh (s*‖x‖) := by
    rw [kleinRadial_norm k hk]
    change s * (Real.tanh (s*‖x‖) / s) = _
    field_simp
  change atanhc (s * ‖kleinRadial k x‖) • kleinRadial k x = x
  rw [he,atanhc,if_neg ht.ne',atanhAux_tanh hl.le,kleinRadial,smul_smul]
  change (s*‖x‖ / Real.tanh (s*‖x‖) * (Real.tanh (s*‖x‖) / (s*‖x‖))) • x = x
  rw [div_mul_div_comm,mul_comm (s*‖x‖),div_self (mul_ne_zero ht.ne' hl.ne'),one_smul]

theorem kleinUnradial_continuousAt (k : ℝ) (hk : k < 0) {y : E}
    (hy : y ∈ RealSpaceFormChart.domain k) : ContinuousAt (kleinUnradial k) y := by
  let s := Real.sqrt (-k)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s^2 = -k := Real.sq_sqrt (by linarith)
  have hy' : 0 < 1 + k * ‖y‖^2 := by
    simpa only [RealSpaceFormChart.domain,Set.mem_setOf_eq,RealSpaceFormChart.density,
      real_inner_self_eq_norm_sq] using hy
  have hlt : s * ‖y‖ < 1 := by
    have he : (s*‖y‖)^2 = -k * ‖y‖^2 := by rw [mul_pow,hs2]
    nlinarith [mul_nonneg hs.le (norm_nonneg y)]
  have hL : ContinuousAt (fun y : E => s * ‖y‖) y :=
    continuousAt_const.mul continuous_norm.continuousAt
  change ContinuousAt (fun y : E => atanhc (s*‖y‖) • y) y
  have hc : ContinuousAt (fun y : E => atanhc (s*‖y‖)) y := by
    have ht : ContinuousAt atanhc (s*‖y‖) :=
      continuousAt_atanhc (by have := mul_nonneg hs.le (norm_nonneg y); linarith) hlt
    exact ht.comp_of_eq hL rfl
  exact hc.smul continuousAt_id

theorem kleinRadial_rightInverse (k : ℝ) (hk : k < 0) {y : E}
    (hy : y ∈ RealSpaceFormChart.domain k) : kleinRadial k (kleinUnradial k y) = y := by
  obtain ⟨x,rfl⟩ := kleinRadial_surj k hk hy
  rw [kleinUnradial_leftInverse k hk]

theorem kleinRadial_continuous (k : ℝ) (hk : k < 0) :
    Continuous (kleinRadial (E := E) k) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact (kleinRadial_fderiv_zero k hk).continuousAt
  · exact (kleinRadial_fderiv k hk x hx).continuousAt

/-- The global Klein coordinate homeomorphism of normal coordinate space. -/
noncomputable def kleinHomeomorph (k : ℝ) (hk : k < 0) :
    E ≃ₜ (RealSpaceFormChart.domain (E := E) k) where
  toFun x := ⟨kleinRadial k x,kleinRadial_mem k hk x⟩
  invFun y := kleinUnradial k y
  left_inv x := kleinUnradial_leftInverse k hk x
  right_inv y := Subtype.ext (kleinRadial_rightInverse k hk y.property)
  continuous_toFun := (kleinRadial_continuous k hk).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun y =>
    (kleinUnradial_continuousAt k hk y.property).comp_of_eq continuous_subtype_val.continuousAt rfl

/-- The normal metric is the pullback of the Klein metric at every point,
including the origin. -/
theorem kleinRadial_metric [FiniteDimensional ℝ E] [CompleteSpace E]
    (m : MetricConnection E) (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (k : ℝ) (hk : k < 0)
    (hR : ∀ x a b c, riemann m.Γ x a b c =
      k • (m.g x b c • a - m.g x a c • b))
    (v w z : E) :
    (RealSpaceFormChart.model k).g (kleinRadial k v)
      (fderiv ℝ (kleinRadial k) v w) (fderiv ℝ (kleinRadial k) v z) = m.g v w z := by
  by_cases hv : v = 0
  · subst v
    rw [kleinRadial_metric_zero k hk, hzero]
  · exact kleinRadial_metric_nonzero m hdom hΓ hzero hrad k hk hR v w z hv

#print axioms KKM.SymmetricNegativeTrace.normal_metric_polar
#print axioms KKM.SymmetricNegativeTrace.kleinHomeomorph
#print axioms KKM.SymmetricNegativeTrace.kleinRadial_metric

theorem kleinDomain_eq_ball (k : ℝ) (hk : k < 0) :
    RealSpaceFormChart.domain (E := E) k = Metric.ball 0 (1 / Real.sqrt (-k)) := by
  have hs : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (by linarith)
  have hs2 : (Real.sqrt (-k))^2 = -k := Real.sq_sqrt (by linarith)
  ext x
  simp only [RealSpaceFormChart.domain,mem_setOf_eq,RealSpaceFormChart.density,
    real_inner_self_eq_norm_sq,mem_ball_zero_iff,lt_div_iff₀ hs]
  have he : (Real.sqrt (-k) * ‖x‖)^2 = -k * ‖x‖^2 := by rw [mul_pow,hs2]
  constructor <;> intro h
  · nlinarith [mul_nonneg hs.le (norm_nonneg x)]
  · nlinarith [mul_nonneg hs.le (norm_nonneg x)]

theorem kleinDomain_convex (k : ℝ) (hk : k < 0) :
    Convex ℝ (RealSpaceFormChart.domain (E := E) k) := by
  rw [kleinDomain_eq_ball k hk]
  exact convex_ball _ _

#print axioms KKM.SymmetricNegativeTrace.kleinDomain_convex

/-- The explicitly parametrized model radial geodesic. -/
noncomputable def kleinRay (l : ℝ) (v : E) (t : ℝ) : E :=
  (Real.tanh (l*t) / l) • v

noncomputable def kleinRayVel (l : ℝ) (v : E) (t : ℝ) : E :=
  ((Real.cosh (l*t))⁻¹^2) • v

theorem kleinRay_deriv {l : ℝ} (hl : l ≠ 0) (v : E) (t : ℝ) :
    HasDerivAt (kleinRay l v) (kleinRayVel l v t) t := by
  have h := (((hasDerivAt_tanh_aux (l*t)).comp t ((hasDerivAt_id t).const_mul l)).div_const l).smul_const v
  simpa only [kleinRay,kleinRayVel,Function.comp_apply,id_eq,mul_one,
    mul_div_cancel_right₀ _ hl] using h

theorem kleinRayVel_deriv (l : ℝ) (v : E) (t : ℝ) :
    HasDerivAt (kleinRayVel l v)
      ((-2 * l * Real.tanh (l*t) * (Real.cosh (l*t))⁻¹^2) • v) t := by
  have h := (((Real.hasDerivAt_cosh (l*t)).comp t
    ((hasDerivAt_id t).const_mul l)).inv (Real.cosh_pos _).ne').pow 2
  have hh : (2:ℝ) * (Real.cosh (l*t))⁻¹ ^ (2-1) *
      (-(Real.sinh (l*t) * (l*1)) / Real.cosh (l*t)^2) =
      -2*l*Real.tanh (l*t)*(Real.cosh (l*t))⁻¹^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  simpa only [kleinRayVel,Function.comp_apply,Pi.pow_apply,Pi.inv_apply,id_eq,
    Nat.cast_ofNat,Nat.reduceSub,one_mul,zero_add,hh] using h.smul_const v

theorem kleinRay_density (k l : ℝ) (v : E) (hl : l ≠ 0)
    (hk : l^2 = -k * ⟪v,v⟫_ℝ) (t : ℝ) :
    RealSpaceFormChart.density k (kleinRay l v t) = (Real.cosh (l*t))⁻¹^2 := by
  have hc := (Real.cosh_pos (l*t)).ne'
  have hh := Real.cosh_sq_sub_sinh_sq (l*t)
  rw [RealSpaceFormChart.density]
  simp only [kleinRay,real_inner_smul_left,real_inner_smul_right]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  have he : k * ⟪v,v⟫_ℝ = -l^2 := by linarith only [hk]
  linear_combination
    ((Real.cosh (l*t)^2 + 1) * Real.sinh (l*t)^2) * he +
    (l^2 * (Real.cosh (l*t)^2 + 1)) * hh -
    l^2 * hh - (Real.sinh (l*t)^2) * he

theorem kleinRay_affine (k l : ℝ) (v : E) (hl : l ≠ 0)
    (hk : l^2 = -k * ⟪v,v⟫_ℝ) (t : ℝ) :
    (-2 * l * Real.tanh (l*t) * (Real.cosh (l*t))⁻¹^2) • v =
      - (RealSpaceFormChart.model k).Γ (kleinRay l v t)
        (kleinRayVel l v t) (kleinRayVel l v t) := by
  rw [RealSpaceFormChart.Γ_apply,kleinRay_density k l v hl hk]
  simp only [kleinRay,kleinRayVel,real_inner_smul_left,real_inner_smul_right,
    smul_smul]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos (l*t)).ne'
  have hh : k * ⟪v,v⟫_ℝ = -l^2 := by linarith
  simp only [smul_add,smul_smul,← add_smul,← neg_smul]
  congr 1
  field_simp
  linear_combination
    (2 * Real.sinh (l*t) * (1 - Real.cosh (l*t)^5)) * hh -
    (2 * Real.sinh (l*t)) * hh


theorem kleinRay_initial {l : ℝ} (v : E) :
    (kleinRay l v 0,kleinRayVel l v 0) = (0,v) := by
  simp [kleinRay,kleinRayVel]

theorem kleinRay_follows (k : ℝ) (hk : k < 0) (v : E) (hv : v ≠ 0) (t : ℝ) :
    let l := Real.sqrt (-k) * ‖v‖
    HasDerivAt (fun t => (kleinRay l v t,kleinRayVel l v t))
      (spray (christoffelAcceleration (RealSpaceFormChart.model k).Γ)
        (kleinRay l v t,kleinRayVel l v t)) t := by
  let l := Real.sqrt (-k) * ‖v‖
  have hl : 0 < l := mul_pos (Real.sqrt_pos.2 (by linarith)) (norm_pos_iff.mpr hv)
  have hh : l^2 = -k * ⟪v,v⟫_ℝ := by
    dsimp [l]
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ -k),real_inner_self_eq_norm_sq]
  have h := (kleinRay_deriv hl.ne' v t).prodMk (kleinRayVel_deriv l v t)
  have he := kleinRay_affine k l v hl.ne' hh t
  change HasDerivAt (fun t => (kleinRay l v t,kleinRayVel l v t))
    (kleinRayVel l v t, -(RealSpaceFormChart.model k).Γ (kleinRay l v t)
      (kleinRayVel l v t) (kleinRayVel l v t)) t
  rw [← he]
  exact h

theorem kleinRay_endpoint (k : ℝ) (v : E) :
    kleinRay (Real.sqrt (-k) * ‖v‖) v 1 = kleinRadial k v := by
  simp [kleinRay,kleinRadial]

private theorem kleinRay_norm_le (k : ℝ) (hk : k < 0) (v : E) (hv : v ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kleinRay (Real.sqrt (-k) * ‖v‖) v t‖ ≤ ‖kleinRadial k v‖ := by
  let s := Real.sqrt (-k)
  let l := s * ‖v‖
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hl : 0 < l := mul_pos hs hn
  have ht' : 0 ≤ Real.tanh (l*t) := tanh_nonneg (mul_nonneg hl.le ht.1)
  change ‖kleinRay l v t‖ ≤ _
  rw [kleinRay,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht' hl.le),
    kleinRadial_norm k hk]
  change Real.tanh (l*t) / l * ‖v‖ ≤ Real.tanh l / s
  have he : Real.tanh (l*t) / l * ‖v‖ = Real.tanh (l*t) / s := by
    dsimp only [l]
    field_simp
    ring
  rw [he,div_le_div_iff_of_pos_right hs]
  exact tanh_strictMono.monotone (mul_le_of_le_one_right hl.le ht.2)

private theorem kleinRayVel_norm_le (l : ℝ) (v : E) (t : ℝ) :
    ‖kleinRayVel l v t‖ ≤ ‖v‖ := by
  have hc : 1 ≤ Real.cosh (l*t) := Real.one_le_cosh _
  have hi : (Real.cosh (l*t))⁻¹ ≤ 1 := inv_le_one₀ (by positivity) |>.mpr hc
  rw [kleinRayVel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  nlinarith [inv_nonneg.mpr (Real.cosh_pos (l*t)).le]

set_option maxHeartbeats 2400000 in
/-- The explicit radial model is the actual short exponential germ. -/
theorem eventually_kleinRadial_endpoint [CompleteSpace E]
    (k : ℝ) (hk : k < 0)
    (g : ShortExponential (christoffelAcceleration
      (RealSpaceFormChart.model (E := E) k).Γ) 0) :
    ∀ᶠ v : E in 𝓝 0, g.endpoint (0,v) = kleinRadial k v := by
  let m := RealSpaceFormChart.model (E := E) k
  have hΓ : ContDiffAt ℝ 2 m.Γ 0 := (RealSpaceFormChart.Γ_smooth k
    (RealSpaceFormChart.zero_mem k)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨K,S,hS,hL⟩ :=
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨R,hR,hRS⟩ := Metric.mem_nhds_iff.mp hS
  have hnear : Tendsto (fun v : E => ((0 : E),v)) (𝓝 0) (𝓝 ((0,0) : E × E)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hφ : Tendsto (kleinRadial k : E → E) (𝓝 0) (𝓝 0) := by
    have h := (kleinRadial_continuous (E := E) k hk).continuousAt (x := 0)
    simpa [kleinRadial] using h.tendsto
  filter_upwards [hnear.eventually (g.source_open.mem_nhds g.rest_mem),
    hnear.eventually (shortExponential_phase_stays_near g hS),
    hφ.eventually (ball_mem_nhds _ hR),ball_mem_nhds (0 : E) hR]
    with v hv hg hφv hvR
  by_cases hv0 : v = 0
  · subst v
    simpa [kleinRadial] using g.endpoint_at_rest
  let l := Real.sqrt (-k) * ‖v‖
  let Z := fun t => (kleinRay l v t,kleinRayVel l v t)
  have hZ (t : ℝ) : HasDerivAt Z (spray (christoffelAcceleration m.Γ) (Z t)) t :=
    kleinRay_follows k hk v hv0 t
  have hZS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Z t ∈ S := by
    apply hRS
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    exact ⟨(kleinRay_norm_le k hk v hv0 ht).trans_lt
      (by simpa only [mem_ball,dist_zero_right] using hφv),
      (kleinRayVel_norm_le l v t).trans_lt
        (by simpa only [mem_ball,dist_zero_right] using hvR)⟩
  have heq : EqOn (g.path (0,v)) Z (Icc (0:ℝ) 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray (christoffelAcceleration m.Γ)) (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (g.follows _ hv t ht).continuousWithinAt)
      (fun t ht => (g.follows _ hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hg t (Ico_subset_Icc_self ht))
      (fun t ht => (hZ t).continuousAt.continuousWithinAt)
      (fun t ht => (hZ t).hasDerivWithinAt)
      (fun t ht => hZS t (Ico_subset_Icc_self ht))
    rw [g.initial _ hv]
    exact (kleinRay_initial v).symm
  have he := congrArg Prod.fst (heq (show (1:ℝ) ∈ Icc 0 1 by simp))
  exact he.trans (kleinRay_endpoint k v)


theorem kleinRadial_smoothAt_zero [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℝ) (hk : k < 0) : ContDiffAt ℝ ∞ (kleinRadial (E := E) k) 0 := by
  have hΓ : ContDiffAt ℝ 1 (RealSpaceFormChart.model (E := E) k).Γ 0 :=
    (RealSpaceFormChart.Γ_smooth k (RealSpaceFormChart.zero_mem k)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g⟩ := exists_christoffel_shortExponential hΓ
  have hs := CurvedNormalChart.smooth_exponential_at_zero g
    (RealSpaceFormChart.isOpen_domain k) (RealSpaceFormChart.zero_mem k)
    (fun x hx => RealSpaceFormChart.Γ_smooth k hx)
  exact hs.congr_of_eventuallyEq ((eventually_kleinRadial_endpoint k hk g).mono fun _ h => h.symm)

theorem kleinRadial_smoothAt [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℝ) (hk : k < 0) (v : E) : ContDiffAt ℝ ∞ (kleinRadial k) v := by
  by_cases hv : v = 0
  · subst v
    exact kleinRadial_smoothAt_zero k hk
  have hn : ContDiffAt ℝ ∞ (fun x : E => ‖x‖) v :=
    (contDiffAt_id.norm ℝ hv)
  have hL : ContDiffAt ℝ ∞ (fun x : E => Real.sqrt (-k) * ‖x‖) v := contDiffAt_const.mul hn
  have ht : ContDiff ℝ ∞ Real.tanh := by
    rw [show Real.tanh = (fun x => Real.sinh x / Real.cosh x) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')
  exact ((ht.contDiffAt.comp v hL).div hL
    (mul_ne_zero (Real.sqrt_pos.2 (neg_pos.mpr hk)).ne' (norm_ne_zero_iff.mpr hv))).smul contDiffAt_id

theorem kleinUnradial_smoothAt_zero [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℝ) (hk : k < 0) : ContDiffAt ℝ ∞ (kleinUnradial (E := E) k) 0 := by
  have hf := kleinRadial_smoothAt_zero (E := E) k hk
  have hd : HasFDerivAt (kleinRadial (E := E) k)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    simpa using (kleinRadial_fderiv_zero (E := E) k hk)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let q := hf.toPartialHomeomorph (kleinRadial k) hd hn
  have hq := hf.mem_toPartialHomeomorph_source hd hn
  have hq0 : (0 : E) ∈ q.target := by
    have h := q.map_source hq
    simpa [q,kleinRadial] using h
  have hi := hf.to_localInverse hd hn
  have he : (hf.localInverse hd hn) =ᶠ[𝓝 (kleinRadial k (0:E))] kleinUnradial k := by
    have hq' : kleinRadial k (0:E) ∈ q.target := by simpa [kleinRadial] using hq0
    filter_upwards [q.open_target.mem_nhds hq'] with y hy
    have h := q.right_inv hy
    change kleinRadial k (hf.localInverse hd hn y) = y at h
    exact (kleinUnradial_leftInverse k hk _).symm.trans (congrArg (kleinUnradial k) h)
  have hh := hi.congr_of_eventuallyEq he.symm
  simpa [kleinRadial] using hh


theorem kleinUnradial_smoothAt [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℝ) (hk : k < 0) (y : E) (hy : y ∈ RealSpaceFormChart.domain k) :
    ContDiffAt ℝ ∞ (kleinUnradial k) y := by
  by_cases hy0 : y = 0
  · subst y
    exact kleinUnradial_smoothAt_zero k hk
  let s := Real.sqrt (-k)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s^2 = -k := Real.sq_sqrt (by linarith)
  have hy' : 0 < 1 + k * ‖y‖^2 := by
    simpa only [RealSpaceFormChart.domain,Set.mem_setOf_eq,RealSpaceFormChart.density,
      real_inner_self_eq_norm_sq] using hy
  have hlt : s * ‖y‖ < 1 := by
    have he : (s*‖y‖)^2 = -k * ‖y‖^2 := by rw [mul_pow,hs2]
    nlinarith [mul_nonneg hs.le (norm_nonneg y)]
  have hL : ContDiffAt ℝ ∞ (fun x : E => s * ‖x‖) y :=
    contDiffAt_const.mul (contDiffAt_id.norm ℝ hy0)
  have hplus : 0 < 1 + s * ‖y‖ := by positivity
  have hminus : 0 < 1 - s * ‖y‖ := sub_pos.mpr hlt
  have hA : ContDiffAt ℝ ∞ (fun x : E => atanhAux (s*‖x‖)) y := by
    exact (((contDiffAt_const.add hL).div (contDiffAt_const.sub hL)
      hminus.ne').log (div_ne_zero hplus.ne' hminus.ne')).div_const 2
  have hh : ContDiffAt ℝ ∞ (fun x : E => (atanhAux (s*‖x‖) / (s*‖x‖)) • x) y :=
    (hA.div hL (mul_ne_zero hs.ne' (norm_ne_zero_iff.mpr hy0))).smul contDiffAt_id
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hy0] with x hx
  change atanhc (s * ‖x‖) • x = _
  rw [atanhc,if_neg (mul_ne_zero hs.ne' (norm_ne_zero_iff.mpr hx))]

#print axioms KKM.SymmetricNegativeTrace.kleinRadial_smoothAt
#print axioms KKM.SymmetricNegativeTrace.kleinUnradial_smoothAt
#print axioms KKM.SymmetricNegativeTrace.eventually_kleinRadial_endpoint


/-- The coordinate change from the Klein ball to the entire normal space. -/
noncomputable def kleinToNormal [CompleteSpace E] (k : ℝ) (hk : k < 0) :
    PartialHomeomorph E E := by
  letI : Nonempty (RealSpaceFormChart.domain (E := E) k) :=
    ⟨⟨0,RealSpaceFormChart.zero_mem k⟩⟩
  let h := (RealSpaceFormChart.isOpen_domain (E := E) k).isOpenEmbedding_subtypeVal
  exact (Topology.IsOpenEmbedding.toPartialHomeomorph _ h).symm.transHomeomorph
    (kleinHomeomorph k hk).symm

theorem kleinToNormal_source [CompleteSpace E] (k : ℝ) (hk : k < 0) :
    (kleinToNormal (E := E) k hk).source = RealSpaceFormChart.domain k := by
  letI : Nonempty (RealSpaceFormChart.domain (E := E) k) :=
    ⟨⟨0,RealSpaceFormChart.zero_mem k⟩⟩
  simp [kleinToNormal,PartialHomeomorph.transHomeomorph,PartialHomeomorph.trans_source,
    Topology.IsOpenEmbedding.toPartialHomeomorph_target]

theorem kleinToNormal_target [CompleteSpace E] (k : ℝ) (hk : k < 0) :
    (kleinToNormal (E := E) k hk).target = univ := by
  letI : Nonempty (RealSpaceFormChart.domain (E := E) k) :=
    ⟨⟨0,RealSpaceFormChart.zero_mem k⟩⟩
  simp [kleinToNormal,PartialHomeomorph.transHomeomorph,PartialHomeomorph.trans_target]

theorem kleinToNormal_symm [CompleteSpace E] (k : ℝ) (hk : k < 0) (x : E) :
    (kleinToNormal (E := E) k hk).symm x = kleinRadial k x := by
  rfl

theorem kleinToNormal_apply [CompleteSpace E] (k : ℝ) (hk : k < 0)
    {x : E} (hx : x ∈ RealSpaceFormChart.domain k) :
    kleinToNormal k hk x = kleinUnradial k x := by
  have he := (kleinToNormal (E := E) k hk).left_inv
    (show x ∈ (kleinToNormal (E := E) k hk).source by rwa [kleinToNormal_source])
  have hh := congrArg (kleinUnradial k) he
  simpa only [kleinToNormal_symm,kleinUnradial_leftInverse k hk] using hh

theorem kleinToNormal_smooth [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℝ) (hk : k < 0) (x : E) (hx : x ∈ (kleinToNormal (E := E) k hk).source) :
    ContDiffAt ℝ ∞ (kleinToNormal k hk) x := by
  have hx' : x ∈ RealSpaceFormChart.domain k := kleinToNormal_source (E := E) k hk ▸ hx
  apply (kleinUnradial_smoothAt k hk x hx').congr_of_eventuallyEq
  exact (show ∀ᶠ y in 𝓝 x, y ∈ RealSpaceFormChart.domain k from
    (RealSpaceFormChart.isOpen_domain k).mem_nhds hx').mono fun _ hy => kleinToNormal_apply (E := E) k hk hy

theorem kleinToNormal_symm_smooth [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℝ) (hk : k < 0) (x : E) :
    ContDiffAt ℝ ∞ (kleinToNormal (E := E) k hk).symm x := by
  have he : ((kleinToNormal (E := E) k hk).symm : E → E) = kleinRadial k :=
    funext (kleinToNormal_symm k hk)
  rw [he]
  exact kleinRadial_smoothAt k hk x

theorem kleinToNormal_metric [FiniteDimensional ℝ E] [CompleteSpace E]
    (m : MetricConnection E) (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (k : ℝ) (hk : k < 0)
    (hR : ∀ x a b c, riemann m.Γ x a b c =
      k • (m.g x b c • a - m.g x a c • b))
    (x : E) (hx : x ∈ RealSpaceFormChart.domain k) (a b : E) :
    (RealSpaceFormChart.model k).g x a b =
      m.g (kleinToNormal k hk x) (fderiv ℝ (kleinToNormal k hk) x a)
        (fderiv ℝ (kleinToNormal k hk) x b) := by
  let q := kleinToNormal (E := E) k hk
  have hxs : x ∈ q.source := (kleinToNormal_source (E := E) k hk).symm ▸ hx
  have hd := (kleinToNormal_smooth k hk x hxs).differentiableAt (by simp)
  have he : (fun y => kleinRadial k (q y)) =ᶠ[𝓝 x] id := by
    filter_upwards [q.open_source.mem_nhds hxs] with y hy
    simpa only [q,kleinToNormal_symm] using q.left_inv hy
  have hf := ((kleinRadial_smoothAt k hk (q x)).differentiableAt (by simp)).hasFDerivAt.comp x hd.hasFDerivAt
  have hD := (hf.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have hJ (u : E) : fderiv ℝ (kleinRadial k) (q x) (fderiv ℝ q x u) = u :=
    congrArg (fun L : E →L[ℝ] E => L u) hD
  have heq := kleinRadial_metric m hdom hΓ hzero hrad k hk hR
    (q x) (fderiv ℝ q x a) (fderiv ℝ q x b)
  have hqx : kleinRadial k (q x) = x := by
    simpa only [q,kleinToNormal_symm] using q.left_inv hxs
  rw [hqx,hJ,hJ] at heq
  exact heq

#print axioms KKM.SymmetricNegativeTrace.kleinToNormal_metric

open KKM.ManifoldLength KKM.EinsteinRepeatedAmbientHull KKM.SymmetricHadamardHull
  KKM.CartanHadamardNormalAtlas KKM.InterpolationTreeClipping
open RealSpaceFormChart
variable {M ι κ₁ : Type*} [MetricSpace M]

/-- Constant curvature is invariant under a compatible chart extension. -/
theorem space_form_in_extension
    (A : MetricAtlas ι E M) (hs : SmoothTransitions A) (Q : κ₁ → CompatibleChart A)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → DifferentiableAt ℝ (A.metric i).Γ x)
    (k : ℝ)
    (hR : ∀ i x, x ∈ (A.chart i).target → ∀ a b c, riemann (A.metric i).Γ x a b c =
      k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b))
    (i : ι ⊕ κ₁) (x : E) (hx : x ∈ ((extend hs Q).chart i).target)
    (hd : DifferentiableAt ℝ ((extend hs Q).metric i).Γ x) (a b c : E) :
    riemann ((extend hs Q).metric i).Γ x a b c =
      k • (((extend hs Q).metric i).g x b c • a - ((extend hs Q).metric i).g x a c • b) := by
  let B := extend hs Q
  obtain ⟨j,hj⟩ := A.covers ((B.chart i).symm x)
  have hj' : (B.chart i).symm x ∈ (B.chart (Sum.inl j)).source := hj
  let q := B.chart (Sum.inl j) ∘ (B.chart i).symm
  let J := fderiv ℝ q x
  have hJ : Function.Injective J := by
    intro u v huv
    apply sub_eq_zero.mp
    by_contra hn
    have hp := B.positive i x hx (u-v) hn
    have he := B.overlap i (Sum.inl j) x hx hj' (u-v) (u-v)
    change (B.metric (Sum.inl j)).g _ (J (u-v)) (J (u-v)) = _ at he
    rw [map_sub,huv,sub_self] at he
    simp only [map_zero,ContinuousLinearMap.zero_apply] at he
    linarith only [hp,he]
  have hq : ContDiffAt ℝ 3 (B.chart (Sum.inl j) ∘ (B.chart i).symm) x := by
    cases i with
    | inl l => exact (hs l j x hx hj).of_le (WithTop.coe_le_coe.mpr le_top)
    | inr l => exact ((Q l).forward j x hx hj).of_le (WithTop.coe_le_coe.mpr le_top)
  have he := CubicHullCurvatureOverlap.riemann_overlap B hx hj' hq hd
    (hΓ j _ ((A.chart j).map_source hj)) a b c
  change riemann (A.metric j).Γ (q x) (J a) (J b) (J c) =
    J (riemann (B.metric i).Γ x a b c) at he
  have hbc : (A.metric j).g (q x) (J b) (J c) = (B.metric i).g x b c :=
    B.overlap i (Sum.inl j) x hx hj' b c
  have hac : (A.metric j).g (q x) (J a) (J c) = (B.metric i).g x a c :=
    B.overlap i (Sum.inl j) x hx hj' a c
  have hh := hR j _ ((A.chart j).map_source hj) (J a) (J b) (J c)
  change riemann (A.metric j).Γ (q x) (J a) (J b) (J c) =
    k • ((A.metric j).g (q x) (J b) (J c) • J a -
      (A.metric j).g (q x) (J a) (J c) • J b) at hh
  apply hJ
  rw [hh,hbc,hac] at he
  simpa only [map_smul,map_sub] using he.symm

/-- A global Klein chart sends each affine chord to the full projective segment. -/
theorem trace_of_klein_chart (B : MetricAtlas ι E M) (i : ι) (k : ℝ)
    (hs : (B.chart i).source = univ) (ht : (B.chart i).target = RealSpaceFormChart.domain k)
    (hm : B.metric i = RealSpaceFormChart.model k)
    {x y : E} (hx : x ∈ RealSpaceFormChart.domain k) (hy : y ∈ RealSpaceFormChart.domain k)
    (D : AffineChord B ((B.chart i).symm x) ((B.chart i).symm y)) :
    D.pos '' times = (B.chart i).symm '' segment ℝ x y := by
  have hsrc : MapsTo D.pos (Icc (0:ℝ) 1) (B.chart i).source := by
    intro t ht'
    simp only [hs,mem_univ]
  obtain ⟨γ,hγ,_,hpos⟩ := D.in_chart i 0 1 (by simp [times]) (by simp [times])
    zero_lt_one hsrc
  rw [hm] at hγ
  have hseg : γ.pos '' times = segment ℝ x y := by
    have hh := RealSpaceFormChart.affine_image_eq_segment γ
      (show (B.chart i).target ⊆ RealSpaceFormChart.domain k by rw [ht]) hγ
    have hx' : (B.chart i) ((B.chart i).symm x) = x := (B.chart i).right_inv (ht.symm ▸ hx)
    have hy' : (B.chart i) ((B.chart i).symm y) = y := (B.chart i).right_inv (ht.symm ▸ hy)
    calc
      _ = segment ℝ (B.chart i (D.pos 0)) (B.chart i (D.pos 1)) := hh
      _ = _ := by rw [D.start,D.finish,hx',hy']
  calc
    _ = (B.chart i).symm '' (γ.pos '' times) := by
      rw [image_image]
      apply image_congr
      intro t ht'
      change D.pos t = (B.chart i).symm (γ.pos t)
      rw [hpos t ht']
      simp only [sub_zero,one_mul,zero_add]
      exact ((B.chart i).left_inv (hsrc ht')).symm
    _ = _ := by rw [hseg]

section GlobalNegative

variable [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace M] [SimplyConnectedSpace M]

set_option maxHeartbeats 2500000 in
/-- The constant negative curvature case, in the original atlas. -/
theorem compact_hull_of_negative
    (A : MetricAtlas ι E M) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (k : ℝ) (hk : k < 0)
    (hR : ∀ i x, x ∈ (A.chart i).target → ∀ a b c, riemann (A.metric i).Γ x a b c =
      k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b))
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (S : Set M) (hS : S.Finite) : IsCompact (hull A S) := by
  classical
  have hsec : OriginalNonpositive A := by
    intro i x hx v w
    have hp : x ∈ (A.metric i).domain := A.domain i ▸ hx
    have hn (u : E) : 0 ≤ (A.metric i).g x u u := by
      by_cases hu : u = 0
      · simp [hu]
      · exact (A.positive i x hx u hu).le
    have hc := KKM.NoConjugatePoints.pairing_sq_le ((A.metric i).g x)
      ((A.metric i).symmetric x hp) hn v w
    rw [← riemann_jacobi, hR i x hx]
    simp only [map_smul,map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [(A.metric i).symmetric x hp w v]
    exact mul_nonpos_of_nonpos_of_nonneg hk.le (by nlinarith only [hc])
  let F := constructedExponentialChart A hs hΓ hsec hdist
  let Q := fun p => (F p).chart
  let B := extend hs Q
  let p : M := Classical.choice (inferInstance : Nonempty M)
  let i : ι ⊕ M := Sum.inr p
  have hΓ₂ (j x) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 2 (A.metric j).Γ x :=
    (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have H : NormalAtlasData B i := normalAtlasData hs F hg hΓ₂ hdist p
  have hR' (x a b c : E) : riemann (B.metric i).Γ x a b c =
      k • ((B.metric i).g x b c • a - (B.metric i).g x a c • b) := by
    have hx : x ∈ (B.chart i).target := by simp [H.target]
    exact space_form_in_extension A hs Q
      (fun j y hy => (hΓ j y hy).differentiableAt (by simp)) k hR i x hx
      ((H.smoothSymbols.differentiable (by norm_num)) x) a b c
  let q := kleinToNormal (E := E) k hk
  have hq : ∀ x ∈ q.source, ContDiffAt ℝ 3 q x := fun x hx =>
    (kleinToNormal_smooth k hk x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hiq : ∀ x ∈ q.target, ContDiffAt ℝ 3 q.symm x := fun x _ =>
    (kleinToNormal_symm_smooth k hk x).of_le (WithTop.coe_le_coe.mpr le_top)
  have hmet : ∀ x ∈ q.source, ∀ a b,
      (RealSpaceFormChart.model k).g x a b =
        (B.metric i).g (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) := by
    intro x hx a b
    exact kleinToNormal_metric (B.metric i) ((B.domain i).trans H.target)
      H.smoothSymbols H.metricZero H.radial k hk hR' x
      ((kleinToNormal_source (E := E) k hk) ▸ hx) a b
  obtain ⟨C,R,hC,hM⟩ := CubicHullSchur.exists_refinement_with_metric_chart B
    (fun l j x hx hy => (extend_smooth hs Q l j x hx hy).of_le
      (WithTop.coe_le_coe.mpr le_top)) p i q (RealSpaceFormChart.model k)
    (by rw [kleinToNormal_target,H.target]) (kleinToNormal_source k hk).symm hq hiq hmet
  let j : (ι ⊕ M) ⊕ M := Sum.inr p
  have hsource : (C.chart j).source = univ := by
    rw [hC,PartialHomeomorph.trans_source]
    simp [H.source,q,kleinToNormal_target]
  have htarget : (C.chart j).target = RealSpaceFormChart.domain k := by
    rw [hC,PartialHomeomorph.trans_target]
    simp [H.target,q,kleinToNormal_source]
  have hB (x y : M) : dist x y = B.pathLengthDistance x y :=
    A.dist_eq_pathLengthDistance_of_chart_extension B Sum.inl (fun _ => rfl)
      (fun _ => rfl) hdist x y
  let g := constructedInterpolation A hs hg hΓ hsec hdist
  have hchar := constructedInterpolation_eq_iff_dist A hs hg hΓ hsec hdist
  have hexA (x y : M) : ∃ D : AffineChord A x y, D.Minimizing := by
    obtain ⟨D,hD,_⟩ := exists_original_minimizer A hs Q Sum.inr
      (fun z => normalAtlasData hs F hg hΓ₂ hdist z) (fun z => (F z).center) hdist x y
    exact ⟨D,hD⟩
  have hexB (x y : M) : ∃ D : AffineChord B x y, D.Minimizing :=
    exists_minimizing_affineChord_of_global_normal_atlas B Sum.inr
      (normalAtlasData hs F hg hΓ₂ hdist) (fun z => (F z).center) x y
  have hexC (x y : M) : ∃ D : AffineChord C x y, D.Minimizing := by
    obtain ⟨D,hD⟩ := hexB x y
    obtain ⟨D',hD',_,_⟩ := (R.minimizing_iff D.pos D.length).mp ⟨D,hD,rfl,rfl⟩
    exact ⟨D',hD'⟩
  have hAC : hull A S = hull C S := by
    rw [hull_eq_interpolation A hdist g hchar hexA S,
      ← hull_eq_interpolation B hB g hchar hexB S]
    exact R.hull_eq S
  let f := (C.chart j).symm
  let V := RealSpaceFormChart.domain (E := E) k
  let T := (C.chart j) '' S
  have hT : T ⊆ V := by
    rintro x ⟨y,hy,rfl⟩
    change C.chart j y ∈ RealSpaceFormChart.domain k
    rw [← htarget]
    exact (C.chart j).map_source (by simp [hsource])
  have hTS : f '' T = S := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
      have hh : f (C.chart j y) = y := (C.chart j).left_inv (by simp [hsource])
      exact (hh.symm.trans he) ▸ hy
    · intro hx
      exact ⟨C.chart j x,⟨x,hx,rfl⟩,(C.chart j).left_inv (by simp [hsource])⟩
  rw [hAC, ← hTS]
  apply compact_hull_of_global_projective_chart C (kleinDomain_convex k hk) hT
    (hS.image _)
  · exact (C.chart j).continuousOn_symm.mono (by rw [htarget])
  · intro x hx y hy
    obtain ⟨D,hD⟩ := hexC (f x) (f y)
    exact ⟨⟨D,hD⟩,fun D _ => trace_of_klein_chart C j k hsource htarget hM
      hx hy D⟩

/- A space-form coefficient on a nonpositively curved manifold is nonpositive. -/
omit [CompleteSpace E] in
theorem space_form_nonpositive
    (A : MetricAtlas ι E M) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hdim : 2 < Module.finrank ℝ E) (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (k : ℝ)
    (hR : ∀ i x, x ∈ (A.chart i).target → ∀ a b c, riemann (A.metric i).Γ x a b c =
      k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b)) : k ≤ 0 := by
  classical
  let F := constructedExponentialChart A hs hΓ hsec hdist
  let p : M := Classical.choice (inferInstance : Nonempty M)
  have hΓ₂ (j x) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 2 (A.metric j).Γ x :=
    (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let Q := fun z => (F z).chart
  let B := extend hs Q
  let i : ι ⊕ M := Sum.inr p
  have H : NormalAtlasData B i := normalAtlasData hs F hg hΓ₂ hdist p
  obtain ⟨a,ha,_,_⟩ := CubicHullRigidity.common_perpendicular hdim (0:E) 0
  obtain ⟨b,hb,hab,_⟩ := CubicHullRigidity.common_perpendicular hdim a a
  have hx : (0:E) ∈ (B.chart i).target := by simp [H.target]
  have hh := space_form_in_extension A hs Q
    (fun j y hy => (hΓ j y hy).differentiableAt (by simp)) k hR i 0 hx
    ((H.smoothSymbols.differentiable (by norm_num)) 0) b a a
  have hn : (B.metric i).g 0 (curvatureOperator (B.metric i).Γ 0 a b) b ≤ 0 :=
    normalAtlas_nonpositive hs F hg hΓ₂ hsec p 0 a b
  rw [← riemann_jacobi,hh] at hn
  change (B.metric i).g 0
    (k • ((B.metric i).g 0 a a • b - (B.metric i).g 0 b a • a)) b ≤ 0 at hn
  have hzero : ∀ u v, (B.metric i).g 0 u v = ⟪u,v⟫_ℝ := H.metricZero
  have hba : ⟪b,a⟫_ℝ = 0 := (real_inner_comm a b).trans hab
  simp only [map_smul,map_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    smul_eq_mul,hzero,real_inner_self_eq_norm_sq,hab,hba,zero_mul,sub_zero] at hn
  have hpa : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hpb : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  by_contra hk
  have hpos := mul_pos (lt_of_not_ge hk) (mul_pos hpa hpb)
  nlinarith only [hn,hpos]

/-- Every finite ordinary hull is compact for a nonpositively curved space form. -/
theorem compact_hull_of_constant
    (A : MetricAtlas ι E M) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hdim : 2 < Module.finrank ℝ E) (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hR : CubicHullSchur.HasConstantSectionalCurvature A)
    (S : Set M) (hS : S.Finite) : IsCompact (hull A S) := by
  obtain ⟨k,hk⟩ := hR
  have hle := space_form_nonpositive A hs hg hΓ hdim hsec hdist k hk
  rcases hle.eq_or_lt with he | hn
  · subst k
    apply compact_hull_of_flat A hs hg hΓ _ hdist S hS
    intro i x hx a b c
    simpa only [zero_smul] using hk i x hx a b c
  · exact compact_hull_of_negative A hs hg hΓ k hn hk hdist S hS

/-- For the original smooth Hadamard atlas, compactness of all genuine
three-point hulls is equivalent to constant sectional curvature. -/
theorem symmetric_hadamard_compact_triples_iff
    (G : SmoothRiemannianAtlas ι E M) [PreconnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hsec : OriginalNonpositive G.toMetricAtlas)
    (hdist : ∀ x y, dist x y = G.toMetricAtlas.pathLengthDistance x y)
    (_hsym : PointSymmetric M) :
    (∀ S : Set M, S.ncard = 3 → IsCompact (hull G.toMetricAtlas S)) ↔
      CubicHullSchur.HasConstantSectionalCurvature G.toMetricAtlas := by
  constructor
  · exact constant_of_compact_triples G hdim
  · intro hR S hS
    exact compact_hull_of_constant G.toMetricAtlas (smooth_transitions G)
      (fun i x hx => (G.g_smooth i x hx).of_le (WithTop.coe_le_coe.mpr le_top))
      (smooth_connection G) hdim hsec hdist hR S (Set.finite_of_ncard_pos (by omega))

/-- Classification and the local nonclosed witness for a symmetric Hadamard atlas. -/
theorem symmetric_hadamard_classification
    (G : SmoothRiemannianAtlas ι E M) [PreconnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hsec : OriginalNonpositive G.toMetricAtlas)
    (hdist : ∀ x y, dist x y = G.toMetricAtlas.pathLengthDistance x y)
    (hsym : PointSymmetric M) :
    ((∀ S : Set M, S.ncard = 3 → IsCompact (hull G.toMetricAtlas S)) ↔
      CubicHullSchur.HasConstantSectionalCurvature G.toMetricAtlas) ∧
    (¬ CubicHullSchur.HasConstantSectionalCurvature G.toMetricAtlas →
      ∀ (q : M) (r : ℝ), 0 < r →
        ∃ S : Set M, S ⊆ ball q r ∧ S.ncard = 3 ∧
          ¬ IsClosed (hull G.toMetricAtlas S) ∧ IsCompact (closure (hull G.toMetricAtlas S))) :=
  ⟨symmetric_hadamard_compact_triples_iff G hdim hsec hdist hsym,
    fun hn q _r hr => symmetric_hadamard_nonclosed G hdim hsec hdist hsym hn q hr⟩

end GlobalNegative

#print axioms KKM.SymmetricNegativeTrace.space_form_in_extension
#print axioms KKM.SymmetricNegativeTrace.trace_of_klein_chart
#print axioms KKM.SymmetricNegativeTrace.compact_hull_of_negative
#print axioms KKM.SymmetricNegativeTrace.space_form_nonpositive
#print axioms KKM.SymmetricNegativeTrace.compact_hull_of_constant
#print axioms KKM.SymmetricNegativeTrace.symmetric_hadamard_compact_triples_iff

end KKM.SymmetricNegativeTrace

#print axioms KKM.SymmetricNegativeTrace.symmetric_hadamard_classification
