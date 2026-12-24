import InterpolationDepthOracle
import RadialJacobiIsometry
import CoordinateCurvature
import ManifoldLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The upper Rauch estimate used to pack the interpolation hull. -/

open Set Metric Filter
open scoped Topology InnerProductSpace

namespace KKM.InterpolationRauch

private abbrev times : Set ℝ := Icc 0 1
private theorem zero_time : (0 : ℝ) ∈ times := ⟨le_rfl, zero_le_one⟩
private theorem one_time : (1 : ℝ) ∈ times := ⟨zero_le_one, le_rfl⟩

/-- The model solution with initial position zero and initial speed one. -/
noncomputable def model (a t : ℝ) : ℝ :=
  if a = 0 then t else Real.sinh (a * t) / a

@[simp] theorem model_zero (a : ℝ) : model a 0 = 0 := by simp [model]

@[simp] theorem model_flat (t : ℝ) : model 0 t = t := by simp [model]

private theorem model_deriv (a t : ℝ) :
    HasDerivAt (model a) (Real.cosh (a * t)) t := by
  by_cases ha : a = 0
  · subst a
    have he : model 0 = (fun x : ℝ => x) := funext (by simp [model])
    rw [he, zero_mul, Real.cosh_zero]
    exact hasDerivAt_id t
  have h := (Real.hasDerivAt_sinh (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  have hh := h.div_const a
  have he : model a = (fun x => Real.sinh (a * x) / a) := funext (by simp [model, ha])
  rw [he]
  simpa only [Function.comp_apply, id_eq, mul_one, mul_div_cancel_right₀ _ ha] using hh

private theorem cosh_deriv (a t : ℝ) :
    HasDerivAt (fun x => Real.cosh (a * x)) (a ^ 2 * model a t) t := by
  have h := (Real.hasDerivAt_cosh (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  change HasDerivAt (fun x => Real.cosh (a * x)) _ t at h
  simp only [id, mul_one] at h
  convert h using 1
  by_cases ha : a = 0
  · simp [ha]
  · simp only [model, if_neg ha]
    field_simp
    ring

private theorem model_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ model a t := by
  by_cases h : a = 0
  · simpa [model, h] using ht
  · simpa only [model, if_neg h] using
      div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg ha ht)) ha

theorem model_one_ge_one (a : ℝ) : 1 ≤ model a 1 := by
  let f (t : ℝ) := model a t - t
  have h (t : ℝ) : HasDerivAt f (Real.cosh (a * t) - 1) t :=
    (model_deriv a t).sub (hasDerivAt_id t)
  have hm : MonotoneOn f times := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    (fun t _ => by rw [(h t).deriv]; exact sub_nonneg.mpr (Real.one_le_cosh _))
  simpa [f] using hm zero_time one_time zero_le_one

private theorem integral_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f v : ℝ → E}
    (hf : ∀ t ∈ times, HasDerivWithinAt f (v t) times t)
    (hv : ContinuousOn v times) {t : ℝ} (ht : t ∈ times) :
    (∫ s in (0 : ℝ)..t, v s) = f t - f 0 := by
  have hsub : Icc 0 t ⊆ times := Icc_subset_Icc_right ht.2
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
  · have hc : ContinuousOn f times := fun s hs => (hf s hs).continuousWithinAt
    exact hc.mono hsub
  · intro s hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact ((hf s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivWithinAt
  · exact (hv.mono hsub).intervalIntegrable_of_Icc ht.1

private theorem norm_increment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f v : ℝ → E} {F V : ℝ → ℝ}
    (hf : ∀ t ∈ times, HasDerivWithinAt f (v t) times t) (hv : ContinuousOn v times)
    (hF : ∀ t ∈ times, HasDerivWithinAt F (V t) times t) (hV : ContinuousOn V times)
    (h : ∀ t ∈ times, ‖v t‖ ≤ V t) {t : ℝ} (ht : t ∈ times) :
    ‖f t - f 0‖ ≤ F t - F 0 := by
  rw [← integral_derivative hf hv ht, ← integral_derivative hF hV ht]
  have hsub : Icc 0 t ⊆ times := Icc_subset_Icc_right ht.2
  exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_on ht.1
      ((hv.norm.mono hsub).intervalIntegrable_of_Icc ht.1)
      ((hV.mono hsub).intervalIntegrable_of_Icc ht.1) (fun s hs => h s (hsub hs)))

/-- Jacobi comparison in an isometric parallel frame. The proof bounds
position and velocity together and includes the flat coefficient. -/
theorem jacobi_norm_le_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) {y dy ddy : ℝ → E}
    (h₀ : y 0 = 0)
    (h₁ : ∀ t ∈ times, HasDerivWithinAt y (dy t) times t)
    (h₂ : ∀ t ∈ times, HasDerivWithinAt dy (ddy t) times t)
    (hcont : ContinuousOn ddy times) (hbound : ∀ t ∈ times, ‖ddy t‖ ≤ a ^ 2 * ‖y t‖)
    {t : ℝ} (ht : t ∈ times) :
    ‖y t‖ ≤ ‖dy 0‖ * model a t := by
  have hy : ContinuousOn y times := fun t ht => (h₁ t ht).continuousWithinAt
  have hdy : ContinuousOn dy times := fun t ht => (h₂ t ht).continuousWithinAt
  have hpert (ε : ℝ) (hε : 0 < ε) :
      ∀ t ∈ times, ‖y t‖ ≤ ε * Real.cosh (a * t) + (‖dy 0‖ + ε) * model a t := by
    let F := fun t => ε * Real.cosh (a * t) + (‖dy 0‖ + ε) * model a t
    let G := fun t => ε * (a ^ 2 * model a t) + (‖dy 0‖ + ε) * Real.cosh (a * t)
    have hF (t : ℝ) : HasDerivAt F (G t) t :=
      ((cosh_deriv a t).const_mul ε).add ((model_deriv a t).const_mul (‖dy 0‖ + ε))
    have hG (t : ℝ) : HasDerivAt G (a ^ 2 * F t) t := by
      convert (((model_deriv a t).const_mul (a ^ 2)).const_mul ε).add
        ((cosh_deriv a t).const_mul (‖dy 0‖ + ε)) using 1
      dsimp [F]
      ring
    have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
    have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)
    have hFpos (s : ℝ) (hs : s ∈ times) : 0 < F s := by
      dsimp only [F]
      exact add_pos_of_pos_of_nonneg
        (mul_pos hε ((by norm_num : (0 : ℝ) < 1).trans_le (Real.one_le_cosh _)))
        (mul_nonneg (by positivity) (model_nonneg ha hs.1))
    have hGpos (s : ℝ) (hs : s ∈ times) : 0 < G s := by
      dsimp only [G]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hε.le (mul_nonneg (sq_nonneg _) (model_nonneg ha hs.1)))
        (mul_pos (by positivity) ((by norm_num : (0 : ℝ) < 1).trans_le (Real.one_le_cosh _)))
    let f := fun s => max (‖y s‖ / F s) (‖dy s‖ / G s)
    have hfc : ContinuousOn f times :=
      (hy.norm.div hFc.continuousOn (fun s hs => (hFpos s hs).ne')).sup
        (hdy.norm.div hGc.continuousOn (fun s hs => (hGpos s hs).ne'))
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_time⟩ hfc
    let c := f s
    have hc : c ≤ 1 := by
      apply le_of_not_gt
      intro hlt
      have hyb (u) (hu : u ∈ times) : ‖y u‖ ≤ c * F u :=
        (div_le_iff₀ (hFpos u hu)).1 ((le_max_left _ _).trans (hmax hu))
      have hdyb (u) (hu : u ∈ times) : ‖dy u‖ ≤ c * G u :=
        (div_le_iff₀ (hGpos u hu)).1 ((le_max_right _ _).trans (hmax hu))
      have hstep₁ := norm_increment_le h₁ hdy
        (fun u _ => ((hF u).const_mul c).hasDerivWithinAt)
        (continuous_const.mul hGc).continuousOn hdyb hs
      have hstep₂ := norm_increment_le h₂ hcont
        (fun u _ => ((hG u).const_mul c).hasDerivWithinAt)
        ((continuous_const.mul (continuous_const.mul hFc)).continuousOn)
        (fun u hu => (hbound u hu).trans (by
          rw [mul_left_comm c]
          exact mul_le_mul_of_nonneg_left (hyb u hu) (sq_nonneg _))) hs
      have hF0 : F 0 = ε := by simp [F]
      have hG0 : G 0 = ‖dy 0‖ + ε := by simp [G]
      rw [h₀, sub_zero, hF0] at hstep₁
      rw [hG0] at hstep₂
      have hpos := mul_pos (zero_lt_one.trans hlt) hε
      have hdy_norm := norm_add_le (dy s - dy 0) (dy 0)
      rw [sub_add_cancel] at hdy_norm
      have hmul := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg (dy 0))
      have hy' : ‖y s‖ / F s < c := (div_lt_iff₀ (hFpos s hs)).2 (by linarith only [hstep₁, hpos])
      have hdy' : ‖dy s‖ / G s < c := (div_lt_iff₀ (hGpos s hs)).2 (by
        nlinarith only [hstep₂, hdy_norm, hmul, hpos])
      exact (lt_irrefl c) (max_lt hy' hdy')
    intro u hu
    have h := (le_max_left (‖y u‖ / F u) (‖dy u‖ / G u)).trans ((hmax hu).trans hc)
    simpa only [one_mul] using (div_le_iff₀ (hFpos u hu)).1 h
  apply le_of_not_gt
  intro hlt
  let N := Real.cosh (a * t) + model a t
  have hN : 0 < N := add_pos_of_pos_of_nonneg
    ((by norm_num : (0 : ℝ) < 1).trans_le (Real.one_le_cosh _)) (model_nonneg ha ht.1)
  let ε := (‖y t‖ - ‖dy 0‖ * model a t) / (2 * N)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have he : ε * (2 * N) = ‖y t‖ - ‖dy 0‖ * model a t := div_mul_cancel₀ _ (by positivity)
  have hh := hpert ε hε t ht
  dsimp only [N] at he
  nlinarith only [hh, he, hlt]


theorem model_one_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    model a 1 ≤ model b 1 := by
  have ha₂ := pow_le_pow_left₀ ha hab 2
  have hc : Continuous (fun t => a ^ 2 * model a t) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr (fun t => (model_deriv a t).continuousAt))
  have h := jacobi_norm_le_model (ha.trans hab) (model_zero a)
    (fun t _ => (model_deriv a t).hasDerivWithinAt)
    (fun t _ => (cosh_deriv a t).hasDerivWithinAt) hc.continuousOn
    (fun t ht => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (model_nonneg ha ht.1)]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg a) (model_nonneg ha ht.1))]
      exact mul_le_mul_of_nonneg_right ha₂ (model_nonneg ha ht.1)) one_time
  simpa only [mul_one, mul_zero, Real.cosh_zero, Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (model_nonneg ha zero_le_one)] using h

section CoordinateMetric

open GaussLemma CovariantJacobi ParallelJacobi CoordinateCurvature
open ShortGeodesicChart VariationalFlow RadialJacobiIsometry ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A self-adjoint operator with bounded quadratic form has the same
bound on its norm, by polarization and a test in the output direction. -/
private theorem norm_apply_le_of_quadratic {A : E →L[ℝ] E} {k : ℝ} (hk : 0 ≤ k)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (h : ∀ x, -k * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ ∧ ⟪A x, x⟫_ℝ ≤ k * ‖x‖ ^ 2)
    (x : E) : ‖A x‖ ≤ k * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hAx : A x = 0
  · simpa [hAx] using mul_nonneg hk (norm_nonneg x)
  have hx₀ := norm_pos_iff.mpr hx
  have hA₀ := norm_pos_iff.mpr hAx
  let y := (‖x‖ / ‖A x‖) • A x
  have hy : ‖y‖ = ‖x‖ := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hx₀ hA₀), div_mul_cancel₀ _ hA₀.ne']
  have hp := (h (x + y)).2
  have hm := (h (x - y)).1
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  have hcross : ⟪A y, x⟫_ℝ = ⟪A x, y⟫_ℝ := (hsym y x).trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    hcross] at hp hm
  have hh : ⟪A x, y⟫_ℝ ≤ k * ‖x‖ ^ 2 := by
    rw [hy] at hp hm
    linarith only [hp, hm]
  dsimp only [y] at hh
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  have he : ‖x‖ / ‖A x‖ * ‖A x‖ ^ 2 = ‖A x‖ * ‖x‖ := by
    field_simp
    ring
  rw [he, pow_two, ← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh hx₀

def normalRay (v : E) (t : ℝ) : E × E := (t • v, v)

set_option maxHeartbeats 900000 in
/-- Differentiating the defining radial identity of normal coordinates
gives the actual radial variation, with endpoint vector w. -/
theorem normal_ray_jacobi (m : MetricConnection E) (hdom : m.domain = univ)
    (hΓ : ContDiff ℝ 1 m.Γ) (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (v w : E) :
    IsCovariantJacobi m.Γ (normalRay v)
      (fun t => (t • w, w + m.Γ (t • v) v (t • w))) := by
  intro t ht
  have hs (x : E) (u v : E) : m.Γ x u v = m.Γ x v u :=
    m.torsion_free x (by simp [hdom]) u v
  have hd : DifferentiableAt ℝ m.Γ (t • v) := hΓ.differentiable (by simp) _
  have hf : HasDerivAt (fun s : ℝ => s • w) w t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const w
  have hv : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
  have hdΓ : HasFDerivAt m.Γ (fderiv ℝ m.Γ (t • v)) (t • v) :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) hd
  have hgdir : HasDerivAt (fun s : ℝ => m.Γ (s • v)) (fderiv ℝ m.Γ (t • v) v) t := by
    exact HasFDerivAt.comp_hasDerivAt (F := E) (E := E →L[ℝ] E →L[ℝ] E) t hdΓ hv
  have hder : HasDerivAt (fun s : ℝ => m.Γ (s • v) v)
      (fderiv ℝ m.Γ (t • v) v v) t := by
    simpa only [map_zero, add_zero] using hgdir.clm_apply (hasDerivAt_const t v)
  have hY : HasDerivAt (fun s : ℝ => w + m.Γ (s • v) v (s • w))
      (fderiv ℝ m.Γ (t • v) v v (t • w) + m.Γ (t • v) v w) t := by
    exact (hder.clm_apply hf).const_add w
  have hinit : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have htv : HasDerivAt (fun s : ℝ => t • (v + s • w)) (t • w) 0 := hinit.const_smul t
  have hΓv : HasFDerivAt m.Γ (fderiv ℝ m.Γ (t • v)) (t • (v + (0 : ℝ) • w)) := by
    simpa only [zero_smul, add_zero] using hdΓ
  have hstep : HasDerivAt (fun s : ℝ => m.Γ (t • (v + s • w)))
      (fderiv ℝ m.Γ (t • v) (t • w)) 0 := by
    exact HasFDerivAt.comp_hasDerivAt (F := E) (E := E →L[ℝ] E →L[ℝ] E) 0 hΓv htv
  have hstep₁ : HasDerivAt (fun s : ℝ => m.Γ (t • (v + s • w)) (v + s • w))
      (fderiv ℝ m.Γ (t • v) (t • w) v + m.Γ (t • v) w) 0 := by
    simpa only [zero_smul, add_zero] using hstep.clm_apply hinit
  have hlin : HasDerivAt (fun s : ℝ => m.Γ (t • (v + s • w)) (v + s • w) (v + s • w))
      (fderiv ℝ m.Γ (t • v) (t • w) v v + m.Γ (t • v) w v + m.Γ (t • v) v w) 0 := by
    simpa only [zero_smul, add_zero, add_apply] using hstep₁.clm_apply hinit
  have hz : fderiv ℝ m.Γ (t • v) (t • w) v v + m.Γ (t • v) w v +
      m.Γ (t • v) v w = 0 := by
    have he : (fun x : ℝ => m.Γ (t • (v + x • w)) (v + x • w) (v + x • w)) =
        fun _ => 0 := funext fun x => hrad t _
    rw [he] at hlin
    exact hlin.unique (hasDerivAt_const (0 : ℝ) (0 : E))
  constructor
  · simpa only [normalRay, add_sub_cancel_right] using hf.hasDerivWithinAt
  · convert hY.hasDerivWithinAt (s := times) using 1
    simp only [normalRay, curvature, map_add, hrad, map_zero, sub_zero, neg_sub, neg_add_rev,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, add_zero, zero_add]
    rw [symbols_derivative_symmetric hd (Filter.Eventually.of_forall (fun x => hs x)) v (t • w) v]
    rw [hs (t • v) w v] at hz
    have he : -(fderiv ℝ m.Γ (t • v) (t • w) v v) =
        m.Γ (t • v) v w + m.Γ (t • v) v w :=
      neg_eq_iff_add_eq_zero.mpr (by rw [← add_assoc]; exact hz)
    rw [hs (t • v) (t • w) v, ← neg_neg (fderiv ℝ m.Γ (t • v) (t • w) v v), he]
    abel

/-- Gauss' identity in normal coordinates, obtained by varying the initial
velocity of a straight radial geodesic. -/
theorem normal_gauss (m : MetricConnection E) (hdom : m.domain = univ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x, y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0) (v w : E) :
    m.g v v w = ⟪v, w⟫_ℝ := by
  let u (s : ℝ) := v + s • w
  have hu (s : ℝ) : HasDerivAt u w s := by
    simpa only [u, id_eq, one_smul] using ((hasDerivAt_id s).smul_const w).const_add v
  have hline (x : E) (t : ℝ) : HasDerivAt (fun a : ℝ => a • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have h := gauss_pairing (m := m) (q := fun s t => t • u s) (u := fun s _ => u s)
    (Y := fun t => t • w) (W := fun _ => w) (p := 0) (v := v) (w := w)
    (Eventually.of_forall fun s => zero_smul ℝ (u s)) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun s => ⟨fun t _ => by simp [hdom],
      fun t _ => (hline (u s) t).hasDerivWithinAt,
      fun t _ => by simpa only [hrad, neg_zero] using
        (hasDerivAt_const t (u s)).hasDerivWithinAt (s := times)⟩)
    (fun t _ => (hu 0).const_smul t) (fun _ _ => hu 0)
    (fun t _ => (hline w t).hasDerivWithinAt) one_time
  simpa only [u, zero_smul, add_zero, one_smul, one_mul, hzero] using h

/-- The sectional bounds, written without dividing by the plane's Gram determinant. -/
def SectionalBounds (m : MetricConnection E) (K D : ℝ) : Prop :=
  ∀ x ∈ closedBall (0 : E) D, ∀ u w,
    -K * (m.g x u u * m.g x w w - (m.g x u w) ^ 2) ≤
      m.g x (curvatureOperator m.Γ x u w) w ∧
    m.g x (curvatureOperator m.Γ x u w) w ≤ 0

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Lower and upper sectional bounds in the exponential chart imply the
upper Rauch bound for the pullback metric, uniformly on the tangent ball. -/
theorem normal_metric_rauch (m : MetricConnection E) (hdom : m.domain = univ)
    (hg : ContDiff ℝ 2 m.g) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x, y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsec : SectionalBounds m K D)
    {v : E} (hv : ‖v‖ ≤ D) (w : E) :
    Real.sqrt (m.g v w w) ≤ model (Real.sqrt K * D) 1 * ‖w‖ := by
  let γ := normalRay v
  have hgdiff : ContDiff ℝ 1 m.Γ := hΓ.of_le (by norm_num)
  have hγ (t : ℝ) (_ : t ∈ times) : HasDerivWithinAt γ
      (spray (christoffelAcceleration m.Γ) (γ t)) times t := by
    have h := (((hasDerivAt_id t).smul_const v).prodMk (hasDerivAt_const t v)).hasDerivWithinAt (s := times)
    simpa only [γ, normalRay, spray, christoffelAcceleration, hrad, neg_zero, id_eq, one_smul] using h
  have hγc : Continuous γ := (continuous_id.smul continuous_const).prodMk continuous_const
  have hC : ContinuousOn (fun t => m.Γ (γ t).1 (γ t).2) times :=
    (((hΓ.continuous.comp (continuous_fst.comp hγc)).clm_apply (continuous_snd.comp hγc))).continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hC
  have hmem (t : ℝ) (_ : t ∈ times) : (γ t).1 ∈ m.domain := by simp [hdom]
  have hmetric (t : ℝ) (ht : t ∈ times) (x y : E) :
      m.g (γ t).1 (P.P t x) (P.P t y) = ⟪x, y⟫_ℝ := by
    simpa only [γ, normalRay, zero_smul, hzero] using parallel_metric P hγ hmem x y ht
  have hvelocity (t : ℝ) (ht : t ∈ times) : P.P t v = v := parallel_velocity P hγ ht
  let Y := fun (t : ℝ) => (t • w, w + m.Γ (t • v) v (t • w))
  let y := fun t => P.Q t (Y t).1
  let dy := fun t => P.Q t (Y t).2
  let A := fun t => (P.Q t).comp ((curvatureOperator m.Γ (γ t).1 v).comp (P.P t))
  let a := Real.sqrt K * D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₂ : a ^ 2 = K * D ^ 2 := by dsimp [a]; rw [mul_pow, Real.sq_sqrt hK]
  have hY : IsCovariantJacobi m.Γ γ Y := normal_ray_jacobi m hdom hgdiff hrad v w
  have hEq (t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt y (dy t) times t ∧ HasDerivWithinAt dy (-(A t (y t))) times t := by
    simpa only [y, dy, A, one_pow, one_smul, neg_smul, neg_one_smul] using
      jacobi_in_parallel_frame P hY (U := fun _ => v) (l := 1)
        (fun _ _ => (one_smul ℝ v).symm) t ht
  have hA (t : ℝ) (ht : t ∈ times) (x : E) : ‖A t x‖ ≤ a ^ 2 * ‖x‖ := by
    have hqp (z : E) : P.P t (A t z) = curvatureOperator m.Γ (γ t).1 v (P.P t z) :=
      P.PQ t ht _
    have hpair (u z : E) : ⟪A t u, z⟫_ℝ =
        m.g (γ t).1 (curvatureOperator m.Γ (γ t).1 v (P.P t u)) (P.P t z) := by
      rw [← hmetric t ht, hqp]
    apply norm_apply_le_of_quadratic (sq_nonneg a) _ _ x
    · intro u z
      calc
        ⟪A t u, z⟫_ℝ = _ := hpair u z
        _ = m.g (γ t).1 (P.P t u) (curvatureOperator m.Γ (γ t).1 v (P.P t z)) :=
          riemann_jacobi_self_adjoint m (by simp [hdom]) hg.contDiffAt
            (hgdiff.differentiable (by simp) _) v (P.P t u) (P.P t z)
        _ = ⟪A t z, u⟫_ℝ :=
          (m.symmetric _ (hmem t ht) _ _).trans (hpair z u).symm
        _ = ⟪u, A t z⟫_ℝ := real_inner_comm _ _
    · intro u
      have hx : (γ t).1 ∈ closedBall (0 : E) D := by
        rw [mem_closedBall, dist_zero_right]
        change ‖t • v‖ ≤ D
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_eq (one_mul _)).trans hv
      have hh := hsec _ hx v (P.P t u)
      rw [← hvelocity t ht, hmetric t ht, hmetric t ht, hmetric t ht] at hh
      change _ ≤ m.g (γ t).1 (curvatureOperator m.Γ (γ t).1 (P.P t v) (P.P t u)) (P.P t u) ∧ _ at hh
      rw [hvelocity t ht, ← hpair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
      have hsq := pow_le_pow_left₀ (norm_nonneg v) hv 2
      have hb := mul_le_mul_of_nonneg_right hsq (show 0 ≤ K * ‖u‖ ^ 2 by positivity)
      have hc := mul_nonneg hK (sq_nonneg (⟪v, u⟫_ℝ))
      rw [ha₂]
      exact ⟨by nlinarith only [hh.1, hb, hc], hh.2.trans (by positivity)⟩
  have hyc : ContinuousOn y times := fun t ht => ((hEq t ht).1).continuousWithinAt
  have hΓc : Continuous (fun t => m.Γ (γ t).1) := hΓ.continuous.comp (continuous_fst.comp hγc)
  have hdΓc : Continuous (fun t => fderiv ℝ m.Γ (γ t).1) :=
    (hΓ.continuous_fderiv (by norm_num)).comp (continuous_fst.comp hγc)
  have hPc : ContinuousOn P.P times := fun t ht => (P.Pderiv t ht).continuousWithinAt
  have hQc : ContinuousOn P.Q times := fun t ht => (P.Qderiv t ht).continuousWithinAt
  have hcurvc (u : ℝ → E) (hu : ContinuousOn u times) :
      ContinuousOn (fun t => curvatureOperator m.Γ (γ t).1 v (u t)) times := by
    simp only [curvatureOperator_apply, curvature]
    have hG := hΓc.continuousOn (s := times)
    have hDΓ := hdΓc.continuousOn (s := times)
    have hvv : ContinuousOn (fun _ : ℝ => v) times := continuousOn_const
    exact ((((hDΓ.clm_apply hu).clm_apply hvv).clm_apply hvv).sub
      (((hDΓ.clm_apply hvv).clm_apply hu).clm_apply hvv)).add
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hvv).clm_apply hvv)) |>.sub
      ((hG.clm_apply hvv).clm_apply ((hG.clm_apply hu).clm_apply hvv))
  have hcont : ContinuousOn (fun t => -(A t (y t))) times :=
    (hQc.clm_apply (hcurvc _ (hPc.clm_apply hyc))).neg
  have hdy0 : dy 0 = w := by simp [dy, Y, P.Q₀]
  have h := jacobi_norm_le_model ha (y := y) (dy := dy)
    (by simp [y, Y]) (fun t ht => (hEq t ht).1) (fun t ht => (hEq t ht).2) hcont
    (fun t ht => by rw [norm_neg]; exact hA t ht (y t)) one_time
  have hnorm : Real.sqrt (m.g v w w) = ‖y 1‖ := by
    have hm := hmetric 1 one_time (y 1) (y 1)
    change m.g (γ 1).1 (P.P 1 (P.Q 1 (Y 1).1)) (P.P 1 (P.Q 1 (Y 1).1)) = _ at hm
    rw [P.PQ 1 one_time, real_inner_self_eq_norm_sq] at hm
    simp only [γ, normalRay, Y, one_smul] at hm
    rw [hm, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, hdy0] at *
  exact h.trans_eq (mul_comm _ _)

end CoordinateMetric


section DistanceAndPacking

open ManifoldLength GaussLemma NormalChartLength
open InterpolationTreeClipping HullStageDescent
variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M]

/-- A global exponential chart with its pullback metric and compatibility
of the ambient distance with the atlas path length. -/
structure NormalAtlasData (A : MetricAtlas ι E M) (i : ι) : Prop where
  source : (A.chart i).source = univ
  target : (A.chart i).target = univ
  smoothMetric : ContDiff ℝ 2 (A.metric i).g
  smoothSymbols : ContDiff ℝ 2 (A.metric i).Γ
  metricZero : ∀ x y, (A.metric i).g 0 x y = ⟪x, y⟫_ℝ
  radial : ∀ (t : ℝ) (v : E), (A.metric i).Γ (t • v) v v = 0
  pathDistance : ∀ a b, dist a b = A.pathLengthDistance a b

theorem NormalAtlasData.dist_le_length {A : MetricAtlas ι E M} {i : ι}
    (H : NormalAtlasData A i) {a b : M} (P : Piece A a b) : dist a b ≤ P.length := by
  rw [H.pathDistance]
  exact A.pathLengthDistance_le_piece P

private def NormalAtlasData.straightPiece {A : MetricAtlas ι E M} {i : ι}
    (H : NormalAtlasData A i) (u v : E) :
    Piece A ((A.chart i).symm u) ((A.chart i).symm v) where
  index := i
  start_mem := (A.chart i).map_target (by simp [H.target])
  finish_mem := (A.chart i).map_target (by simp [H.target])
  curve :=
    { pos := fun t => u + t • (v - u)
      vel := fun _ => v - u
      start := by rw [(A.chart i).right_inv (by simp [H.target])]; simp
      finish := by rw [(A.chart i).right_inv (by simp [H.target])]; simp
      mem := fun _ _ => by simp [H.target]
      deriv := fun t _ => by
        simpa only [id_eq, one_smul] using
          (((hasDerivAt_id t).smul_const (v - u)).const_add u).hasDerivWithinAt
      vel_cont := continuousOn_const }

/-- The chart radius can increase by at most the length of a path piece,
even if the piece was originally parametrized in a different chart. -/
private theorem NormalAtlasData.radius_change_le_piece {A : MetricAtlas ι E M} {i : ι}
    (H : NormalAtlasData A i) {a b : M} (P : Piece A a b) :
    ‖A.chart i b‖ - ‖A.chart i a‖ ≤ P.length := by
  let m := A.metric i
  have hdom : m.domain = univ := (A.domain i).trans H.target
  have hgauss := normal_gauss m hdom H.metricZero H.radial
  have hU : MapsTo ((A.chart i) ∘ P.pos) times (univ : Set E) := mapsTo_univ _ _
  have hi : MapsTo P.pos times (A.chart i).source := H.source ▸ mapsTo_univ _ _
  have he (y : E) : HasFDerivAt (fun x : E => ‖x‖ ^ 2) ((2 : ℝ) • m.g y y) y := by
    have heq : m.g y y = innerSL ℝ y := by
      ext w
      exact hgauss y w
    rw [heq]
    simpa only [two_nsmul, two_smul ℝ] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hn (y : E) (hy : y ∈ (univ : Set E)) (v : E) : 0 ≤ m.g y v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i y (H.target ▸ hy) v hv).le
  rw [← P.rechart_length i hU hi]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    radialEnergy_change_le_length H.smoothMetric.continuous.continuousOn
      (fun y _ => m.symmetric y (by simp [hdom])) hn continuousOn_id
      (fun y _ => he y) (fun y _ => (hgauss y y).trans (real_inner_self_eq_norm_sq y))
      (P.rechart i hU hi)

/-- The radial segment attains the infimum of all piecewise differentiable
lengths from the chart center. -/
theorem NormalAtlasData.radialDistance {A : MetricAtlas ι E M} {i : ι}
    (H : NormalAtlasData A i) (x : M) : ‖A.chart i x‖ = dist ((A.chart i).symm 0) x := by
  let c := A.chart i
  let m := A.metric i
  let o := c.symm 0
  let v := c x
  have hv : c.symm v = x := c.left_inv (by simp [c, H.source])
  have hcenter : c o = 0 := c.right_inv (by simp [c, H.target])
  have hdom : m.domain = univ := (A.domain i).trans H.target
  have hspeed (t : ℝ) (ht : t ∈ times) : m.g (t • v) v v = ‖v‖ ^ 2 := by
    have h := m.geodesic_speed_sq (q := fun t : ℝ => t • v) (u := fun _ => v)
      (fun t _ => by simp [hdom])
      (fun t _ => by simpa only [id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const v).hasDerivWithinAt (s := times))
      (fun t _ => by
        have hr : m.Γ (t • v) v v = 0 := H.radial t v
        simpa only [hr, neg_zero] using
          (hasDerivAt_const t v).hasDerivWithinAt (s := times)) ht
    exact h.trans (by simpa only [zero_smul] using
      (H.metricZero v v).trans (real_inner_self_eq_norm_sq v))
  have hlen : (H.straightPiece 0 v).length = ‖v‖ := by
    change (∫ t in (0 : ℝ)..1, Real.sqrt (m.g (0 + t • (v - 0)) (v - 0) (v - 0))) = ‖v‖
    simp only [sub_zero, zero_add]
    calc
      _ = ∫ _ in (0 : ℝ)..1, ‖v‖ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        exact (congrArg Real.sqrt (hspeed t ht)).trans (Real.sqrt_sq (norm_nonneg _))
      _ = ‖v‖ := by simp
  have hex : ∃ P : Piece A o x, P.length = ‖v‖ := by
    have hex' : ∃ P : Piece A o (c.symm v), P.length = ‖v‖ :=
      ⟨H.straightPiece 0 v, hlen⟩
    rwa [hv] at hex'
  obtain ⟨P, hP⟩ := hex
  apply le_antisymm _ ((H.dist_le_length P).trans_eq hP)
  rw [H.pathDistance]
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := P.exists_path
    exact ⟨P.length, Q, hQ⟩
  · rintro l ⟨Q, rfl⟩
    have hsum : ‖c x‖ - ‖c o‖ ≤ Q.length := by
      calc
        _ = ∑ j : Fin Q.n, (‖c (Q.point (j.val + 1))‖ - ‖c (Q.point j)‖) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => ‖c (Q.point (j + 1))‖ - ‖c (Q.point j)‖),
            Finset.sum_range_sub (fun j => ‖c (Q.point j)‖), Q.finish, Q.start]
        _ ≤ _ := Finset.sum_le_sum fun j _ => H.radius_change_le_piece (Q.piece j)
    simpa only [hcenter, norm_zero, sub_zero] using hsum

/-- An everywhere expanding normal metric makes its log map 1-Lipschitz
for the ambient path-length distance. -/
theorem NormalAtlasData.log_dist_le [CompleteSpace E]
    {A : MetricAtlas ι E M} {i : ι} (H : NormalAtlasData A i)
    (hexpand : ∀ u v : E, ‖v‖ ≤ Real.sqrt ((A.metric i).g u v v))
    (a b : M) : dist (A.chart i a) (A.chart i b) ≤ dist a b := by
  let c := A.chart i
  have piece_bound {x y : M} (P : Piece A x y) : ‖c y - c x‖ ≤ P.length := by
    have hu : MapsTo (c ∘ P.pos) times (univ : Set E) := mapsTo_univ _ _
    have hi : MapsTo P.pos times c.source := H.source ▸ mapsTo_univ _ _
    let Q := P.rechart i hu hi
    have hvel := integral_derivative Q.deriv Q.vel_cont one_time
    rw [Q.start, Q.finish] at hvel
    rw [← hvel, ← P.rechart_length i hu hi]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one
      (Q.vel_cont.norm.intervalIntegrable_of_Icc zero_le_one)
    · exact ((Real.continuous_sqrt.comp_continuousOn
        (((H.smoothMetric.continuous.comp_continuousOn
          (fun t ht => (Q.deriv t ht).continuousWithinAt)).clm_apply Q.vel_cont).clm_apply
          Q.vel_cont))).intervalIntegrable_of_Icc zero_le_one
    · exact fun t _ => hexpand (Q.pos t) (Q.vel t)
  have P : Piece A a b := by
    have hsource (x : M) : x ∈ c.source := H.source.symm ▸ mem_univ x
    have ha : c.symm (c a) = a := c.left_inv (hsource a)
    have hb : c.symm (c b) = b := c.left_inv (hsource b)
    exact ha ▸ hb ▸ H.straightPiece (c a) (c b)
  rw [H.pathDistance]
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := P.exists_path
    exact ⟨P.length, Q, hQ⟩
  · rintro l ⟨Q, rfl⟩
    have hsum : (∑ j : Fin Q.n, (c (Q.point (j.val + 1)) - c (Q.point j))) = c b - c a := by
      rw [Fin.sum_univ_eq_sum_range (fun j => c (Q.point (j + 1)) - c (Q.point j)),
        Finset.sum_range_sub (fun j => c (Q.point j)), Q.finish, Q.start]
    rw [dist_comm, dist_eq_norm, ← hsum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => piece_bound (Q.piece j))

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Integrating the differential bound along a straight line gives the
Rauch Lipschitz constant for the exponential map on the tangent ball. -/
theorem exp_dist_le {A : MetricAtlas ι E M} {i : ι} (H : NormalAtlasData A i)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hsec : SectionalBounds (A.metric i) K D)
    {u v : E} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) :
    dist ((A.chart i).symm u) ((A.chart i).symm v) ≤ model (Real.sqrt K * D) 1 * ‖v - u‖ := by
  let g := (A.metric i).g
  let z := fun t : ℝ => u + t • (v - u)
  apply (H.dist_le_length (H.straightPiece u v)).trans
  let C := model (Real.sqrt K * D) 1 * ‖v - u‖
  change (∫ t in (0 : ℝ)..1, Real.sqrt (g (z t) (v - u) (v - u))) ≤ C
  have hzc : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hgc : Continuous (fun t => Real.sqrt (g (z t) (v - u) (v - u))) :=
    Real.continuous_sqrt.comp (((H.smoothMetric.continuous.comp hzc).clm_apply
      continuous_const).clm_apply continuous_const)
  have hb {t : ℝ} (ht : t ∈ times) : ‖z t‖ ≤ D := by
    have he : z t = (1 - t) • u + t • v := by dsimp [z]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    have h := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hv ht.1)
    linarith only [h]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => C) zero_le_one
    (hgc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) (fun t ht =>
      normal_metric_rauch (A.metric i) ((A.domain i).trans H.target) H.smoothMetric
        H.smoothSymbols H.metricZero H.radial hK hD hsec (hb ht) (v - u))
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hmono

/-- The exact packing budget obtained from the exponential chart. -/
theorem normal_chart_packing {A : MetricAtlas ι E M} {i : ι} (H : NormalAtlasData A i)
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {Q : Set M} {η K D : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D) (hsec : SectionalBounds (A.metric i) K D)
    (hQ : ∀ x ∈ Q, dist ((A.chart i).symm 0) x ≤ D) :
    Oracle.PackingBound Q
      η ((⌈2 * D * (model (Real.sqrt K * D) 1 * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n) := by
  let c := A.chart i
  let L := model (Real.sqrt K * D) 1
  have hL : 0 < L := zero_lt_one.trans_le (model_one_ge_one _)
  have hb (x : M) (hx : x ∈ Q) : ‖c x‖ ≤ D := (H.radialDistance x).trans_le (hQ x hx)
  have hcoord (w : E) (j : Fin n) : |b.repr w j| ≤ ‖w‖ := by
    rw [b.repr_apply_apply]
    simpa only [b.orthonormal.1 j, one_mul] using abs_real_inner_le_norm (b j) w
  have hsum (w : E) : ‖w‖ ≤ ∑ j, |b.repr w j| := by
    calc
      ‖w‖ = ‖∑ j, (b.repr w j) • b j‖ := congrArg norm (b.sum_repr w).symm
      _ ≤ ∑ j, ‖(b.repr w j) • b j‖ := norm_sum_le _ _
      _ = ∑ j, |b.repr w j| := by simp only [norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs]
  apply Oracle.packingBound_at_mesh (fun x j => b.repr (c x) j) hη hL
    (fun x hx j => (hcoord (c x) j).trans (hb x hx))
  intro x hx y hy
  have h := exp_dist_le H hK hD hsec (hb x hx) (hb y hy)
  rw [c.left_inv (by simp [c, H.source]), c.left_inv (by simp [c, H.source])] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hL.le
  simpa only [map_sub, PiLp.sub_apply, abs_sub_comm] using hsum (c y - c x)


/-- The chosen depth, grid and packing budgets have polynomial envelopes
with constants depending only on the dimension and the curvature scale. -/
theorem budget_le_polynomial {C L D ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hεD : ε < D) (n : ℕ) :
    let u := D / ε
    let B := (2 * C) ^ 2 + 2
    let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
    let η := ε / (4 * (m : ℝ))
    let J := ⌈D / η⌉₊
    let P := (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
    (m : ℝ) ≤ B * u ^ 2 ∧ (J : ℝ) + 1 ≤ (4 * B + 2) * u ^ 3 ∧
      (P : ℝ) ≤ (8 * B * L * ((n : ℝ) + 1) + 2) ^ n * u ^ (3 * n) := by
  dsimp only
  let u := D / ε
  let B := (2 * C) ^ 2 + 2
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let J := ⌈D / η⌉₊
  let P := (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
  change (m : ℝ) ≤ B * u ^ 2 ∧ (J : ℝ) + 1 ≤ (4 * B + 2) * u ^ 3 ∧
    (P : ℝ) ≤ (8 * B * L * ((n : ℝ) + 1) + 2) ^ n * u ^ (3 * n)
  have hD := hε.trans hεD
  have hu : 1 ≤ u := (le_div_iff₀ hε).2 (by simpa using hεD.le)
  have hu0 := zero_lt_one.trans_le hu
  have hu₂ : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hu₃ : 1 ≤ u ^ 3 := one_le_pow₀ hu
  have hm : (m : ℝ) ≤ B * u ^ 2 := by
    dsimp only [m, B]
    push_cast
    have h := Nat.ceil_lt_add_one (sq_nonneg (2 * C * D / ε))
    rw [mul_div_assoc] at h ⊢
    nlinarith only [h, hu₂]
  have hmpos : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hratio : D / η = 4 * u * (m : ℝ) := by
    dsimp only [η, u]
    rw [div_div_eq_mul_div]
    ring
  have hgrid : (J : ℝ) + 1 ≤ (4 * B + 2) * u ^ 3 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hD.le hη.le)
    change (J : ℝ) < D / η + 1 at h
    rw [hratio] at h
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * u by positivity)
    nlinarith only [h, hh, hu₃]
  refine ⟨hm, hgrid, ?_⟩
  let A := 2 * (L * ((n : ℝ) + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  have he : 2 * D * (L * ((n : ℝ) + 1)) / η = A * (D / η) := by dsimp [A]; ring
  have hmesh : (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ : ℝ) + 1 ≤
      (8 * B * L * ((n : ℝ) + 1) + 2) * u ^ 3 := by
    rw [he, hratio]
    have h := Nat.ceil_lt_add_one (mul_nonneg hA.le (div_nonneg hD.le hη.le))
    rw [hratio] at h
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ A * (4 * u) by positivity)
    dsimp only [A] at h hh
    nlinarith only [h, hh, hu₃]
  dsimp only [P]
  push_cast
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hmesh n

/-- Polynomial upper bounds for both exact query counts, with the optional
initial diameter search included in the distance-query budget. -/
theorem query_counts_le_polynomial {C L D ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hεD : ε < D) (n N : ℕ) :
    let u := D / ε
    let B := (2 * C) ^ 2 + 2
    let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
    let η := ε / (4 * (m : ℝ))
    let J := ⌈D / η⌉₊
    let P := (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
    let P' := (8 * B * L * ((n : ℝ) + 1) + 2) ^ n * u ^ (3 * n)
    let queries := (m : ℝ) * (((N : ℝ) + P) ^ 2 * ((J : ℝ) + 1))
    let bound := B * (4 * B + 2) * ((N : ℝ) + P') ^ 2 * u ^ 5
    queries ≤ bound ∧ (N : ℝ) ^ 2 + queries * P ≤ (N : ℝ) ^ 2 + bound * P' := by
  dsimp only
  have hD := hε.trans hεD
  obtain ⟨hm, hJ, hP⟩ := budget_le_polynomial (C := C) hL hε hεD n
  have hNP := pow_le_pow_left₀ (by positivity) (add_le_add_left hP (N : ℝ)) 2
  have hq := mul_le_mul hm (mul_le_mul hNP hJ (by positivity)
    ((by positivity : 0 ≤ ((N : ℝ) + _) ^ 2))) (by positivity)
    ((by positivity : 0 ≤ ((2 * C) ^ 2 + 2) * (D / ε) ^ 2))
  have he := mul_le_mul hq hP (by positivity) (by positivity)
  constructor
  · convert hq using 1
    ring
  · apply add_le_add_left _ _
    convert he using 1
    ring

/-- Specialization of the checked exact-query algorithm to the normal
chart. The packing constant is uniform when K D² is bounded by κ. -/
theorem normal_chart_oracle_approximation {A : MetricAtlas ι E M} {i : ι}
    (H : NormalAtlasData A i) {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {g : Interpolation M} {K : ℝ}, 0 ≤ K → CatZeroVertexComparison g →
      CbbVertexComparison g K → EndpointSpeed g →
    ∀ (S : List M) (ε : ℝ),
      let G : Set M := {z | z ∈ S}
      let D := Metric.diam G
      (A.chart i).symm 0 ∈ G → SectionalBounds (A.metric i) K D →
      K * D ^ 2 ≤ κ → 0 < ε → ε < D →
      let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
      let η := ε / (4 * (m : ℝ))
      let J := ⌈D / η⌉₊
      let L := model (Real.sqrt κ) 1
      let P := (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
      ∃ hJ : 0 < J, ∀ (near : M → M → Bool),
        (∀ x y, near x y = true ↔ dist x y ≤ η) →
        let R := Oracle.approximate g near hJ S m
        hausdorffDist {z | z ∈ R.1} (closure (hull g.interp G)) ≤ ε ∧
          R.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
          R.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P := by
  obtain ⟨C, hC, h⟩ := Oracle.logFree_oracle_approximation κ hκ
  refine ⟨C, hC, ?_⟩
  intro g K hK hcat hcbb hs S ε
  dsimp only
  intro ho hsec hcurv hε hεD
  let G : Set M := {z | z ∈ S}
  let D := diam G
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let L := model (Real.sqrt κ) 1
  have hD : 0 < D := hε.trans hεD
  have hη : 0 < η := by dsimp [η, m]; positivity
  have hG : G.Finite := List.finite_toSet S
  have hQ (x : M) (hx : x ∈ hull g.interp G) : dist ((A.chart i).symm 0) x ≤ D :=
    closure_hull_dist_le (g := g) (fun a ha b hb => dist_le_diam_of_mem hG.isBounded ha hb)
      _ (subset_closure (subset_iUnion (stage g.interp G) 0 ho)) _ (subset_closure hx)
  have hP := normal_chart_packing H b hη hK hD.le hsec hQ
  have ha : 0 ≤ Real.sqrt K * D := by positivity
  have ha' : Real.sqrt K * D ≤ Real.sqrt κ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg κ)
    rw [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hκ]
    exact hcurv
  have hL : model (Real.sqrt K * D) 1 ≤ L := model_one_mono ha ha'
  have hmesh := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hL (show 0 ≤ (n : ℝ) + 1 by positivity))
      (show 0 ≤ 2 * D by positivity)) hη.le)
  have hp : Oracle.PackingBound (hull g.interp G) η
      ((⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n) := by
    intro T hT hsep
    exact (hP T hT hsep).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hmesh 1) n)
  obtain ⟨hJ, hrun⟩ := h hK hcat hcbb hs S ε hcurv hε hεD
  exact ⟨hJ, fun near hn => hrun near hn _ hp⟩

end DistanceAndPacking

end KKM.InterpolationRauch

#print axioms KKM.InterpolationRauch.jacobi_norm_le_model
#print axioms KKM.InterpolationRauch.normal_metric_rauch
#print axioms KKM.InterpolationRauch.normal_gauss
#print axioms KKM.InterpolationRauch.NormalAtlasData.radialDistance
#print axioms KKM.InterpolationRauch.exp_dist_le
#print axioms KKM.InterpolationRauch.query_counts_le_polynomial
#print axioms KKM.InterpolationRauch.normal_chart_oracle_approximation
