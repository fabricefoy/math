import InterpolationGateSharpness
import OscillatoryCollarSplit

open scoped BigOperators
open Set

namespace KKM.InterpolationTwoValues

/-- Three distinct reference heights with consecutive gap D must incur
a total error at least |D| if only two output slots are available. -/
theorem two_slot_return_error (slot : Fin 3 → Fin 2) (value : Fin 2 → ℝ)
    (base D : ℝ) (e : Fin 3 → ℝ) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, |value (slot i) - (base + (i.val : ℝ)*D)| ≤ e i) :
    |D| ≤ ∑ i, e i := by
  have hp : slot 0 = slot 1 ∨ slot 0 = slot 2 ∨ slot 1 = slot 2 := by
    generalize slot 0 = a
    generalize slot 1 = b
    generalize slot 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have h01 := h 0
  have h02 := h 2
  have h12 := h 1
  norm_num at h01 h02 h12
  simp only [Fin.sum_univ_three]
  rcases hp with hp | hp | hp
  · rw [hp] at h01
    have hh := InterpolationTreeClipping.Oracle.ReplayFlow.shared_edge_error h01 h12
    rw [show base - (base + D) = -D by ring, abs_neg] at hh
    linarith [he (2 : Fin 3)]
  · rw [hp] at h01
    have hh := InterpolationTreeClipping.Oracle.ReplayFlow.shared_edge_error h01 h02
    rw [show base - (base+2*D) = -(2*D) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    linarith [he (1 : Fin 3), abs_nonneg D]
  · rw [hp] at h12
    have hh := InterpolationTreeClipping.Oracle.ReplayFlow.shared_edge_error h12 h02
    rw [show base+D - (base+2*D) = -D by ring, abs_neg] at hh
    linarith [he (0 : Fin 3)]

/-- The walks LRLR, RLLR and RLRL return to one column after four steps. -/
def returns (u c v : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![-c, u, -c, u], ![c, -v, -c, u], ![c, -v, c, -v]]

private theorem returns_sum (u c v : ℝ) (j : Fin 3) :
    (∑ k, returns u c v j k) =
      2*(u-c) + (j.val : ℝ)*(2*c-u-v) := by
  fin_cases j <;> simp [returns, Fin.sum_univ_four] <;> ring

private theorem four_step_error (y : Fin 5 → ℝ) (d e : Fin 4 → ℝ)
    (h : ∀ k, |y k.succ - y k.castSucc - d k| ≤ e k) :
    |y 4 - y 0 - ∑ k, d k| ≤ ∑ k, e k := by
  have h0 := h (0 : Fin 4)
  have h1 := h (1 : Fin 4)
  have h2 := h (2 : Fin 4)
  have h3 := h (3 : Fin 4)
  change |y 1 - y 0 - d 0| ≤ e 0 at h0
  change |y 2 - y 1 - d 1| ≤ e 1 at h1
  change |y 3 - y 2 - d 2| ≤ e 2 at h2
  change |y 4 - y 3 - d 3| ≤ e 3 at h3
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp h1).1,
    (abs_le.mp h2).1, (abs_le.mp h3).1],
    by linarith [(abs_le.mp h0).2, (abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2]⟩

/-- At least one of the returns has a transverse error. The inequality
charges that error with any lower bound on the probabilities of the walks. -/
theorem weighted_four_step_return {base u c v p remainder : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ remainder)
    (slot : Fin 3 → Fin 2) (value : Fin 2 → ℝ)
    (y : Fin 3 → Fin 5 → ℝ) (e : Fin 3 → Fin 4 → ℝ) (weight : Fin 3 → ℝ)
    (hfirst : ∀ j, y j 0 = base) (hlast : ∀ j, y j 4 = value (slot j))
    (he : ∀ j k, 0 ≤ e j k) (hw : ∀ j, p ≤ weight j)
    (h : ∀ j k, |y j k.succ - y j k.castSucc - returns u c v j k| ≤ e j k + remainder) :
    p*(|2*c-u-v| - 12*remainder) ≤ ∑ j, weight j * ∑ k, e j k := by
  have hpath (j : Fin 3) :
      |value (slot j) - (base + 2*(u-c) + (j.val : ℝ)*(2*c-u-v))| ≤
        (∑ k, e j k) + 4*remainder := by
    have hj := four_step_error (y j) (returns u c v j) (fun k => e j k + remainder) (h j)
    rw [hfirst, hlast, returns_sum, Finset.sum_add_distrib] at hj
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hj
    rwa [show value (slot j) - base - (2*(u-c)+(j.val : ℝ)*(2*c-u-v)) =
      value (slot j) - (base+2*(u-c)+(j.val : ℝ)*(2*c-u-v)) by ring] at hj
  have hs := two_slot_return_error slot value (base+2*(u-c)) (2*c-u-v)
    (fun j => (∑ k, e j k) + 4*remainder)
    (fun j => add_nonneg (Finset.sum_nonneg fun k _ => he j k) (by positivity)) hpath
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  calc
    _ ≤ p*(∑ j, ∑ k, e j k) := mul_le_mul_of_nonneg_left (by linarith only [hs]) hp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hw j) (Finset.sum_nonneg fun k _ => he j k)

/-- The gap between consecutive reference return heights for the oscillatory split. -/
theorem phase_return_gap (s ξ η : ℝ) :
    2*(2*s*Real.cos ξ) - 2*s*Real.cos (ξ-η) - 2*s*Real.cos (ξ+η) =
      4*s*Real.cos ξ*(1-Real.cos η) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- One of two successive phases has a uniform lower bound on the cosine. -/
theorem adjacent_phase_cos (ξ η : ℝ) :
    |Real.sin η|/2 ≤ max |Real.cos ξ| |Real.cos (ξ+η)| := by
  have he : Real.sin η = Real.sin (ξ+η)*Real.cos ξ -
      Real.cos (ξ+η)*Real.sin ξ := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination -(Real.sin η) * Real.sin_sq_add_cos_sq ξ
  rw [he]
  calc
    _ ≤ (|Real.sin (ξ+η)*Real.cos ξ| + |Real.cos (ξ+η)*Real.sin ξ|)/2 :=
      div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨Real.neg_one_le_sin (ξ+η), Real.sin_le_one (ξ+η)⟩)
        (abs_nonneg (Real.cos ξ))
      have h2 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨Real.neg_one_le_sin ξ, Real.sin_le_one ξ⟩)
        (abs_nonneg (Real.cos (ξ+η)))
      linarith only [h1,h2,le_max_left |Real.cos ξ| |Real.cos (ξ+η)|,
        le_max_right |Real.cos ξ| |Real.cos (ξ+η)|]


open OscillatoryMetric OscillatoryCollarSplit
open private image_sub_bound coord_deriv abs_coord_sub from OscillatoryCollarSplit

/-- Transverse displacement of the actual affine chart segment, from its
uniform velocity window. This estimate also holds at negative time. -/
theorem transverse_window_error {B T b a δ : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    {q v : ℝ → X} (hd : ∀ s ∈ Icc (-T) T, HasDerivAt q (v s) s)
    (hv : ∀ s ∈ Icc (-T) T, ‖v s - splitVelocity b a δ (q 0)‖ ≤ B*|s|)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    |q t 1 - q 0 1 - t*(2*Real.cos (q 0 0/δ))| ≤ B*T^2 := by
  let c := 2*Real.cos (q 0 0/δ)
  let f (s : ℝ) := q s 1 - s*c
  have hder (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivWithinAt f (v s 1-c) (Icc (-T) T) s := by
    simpa only [f, id_eq, one_mul] using
      ((coord_deriv (hd s hs) 1).sub ((hasDerivAt_id s).mul_const c)).hasDerivWithinAt
        (s := Icc (-T) T)
  have hnorm (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖v s 1-c‖ ≤ B*T := by
    rw [Real.norm_eq_abs]
    have h := abs_coord_sub (v s) (splitVelocity b a δ (q 0)) 1
    change |v s 1 - c| ≤ _ at h
    exact h.trans ((hv s hs).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hB))
  have H := image_sub_bound hT hder hnorm ht
  have hcap : B*T*|t| ≤ B*T^2 := by
    simpa only [pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg hB hT)
  rw [Real.norm_eq_abs] at H
  simp only [f, zero_mul, sub_zero] at H
  convert H.trans hcap using 1
  congr 1
  ring

def returnPhase (ξ η : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![ξ, ξ-η, ξ, ξ-η], ![ξ, ξ+η, ξ, ξ-η], ![ξ, ξ+η, ξ, ξ+η]]

def returnTime (T : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![-T, T, -T, T], ![T, -T, -T, T], ![T, -T, T, -T]]

private theorem returnTime_mem {T : ℝ} (hT : 0 ≤ T) (j : Fin 3) (k : Fin 4) :
    returnTime T j k ∈ Icc (-T) T := by
  fin_cases j <;> fin_cases k <;> simp [returnTime] <;> linarith

private theorem return_increments (T ξ η : ℝ) (j : Fin 3) (k : Fin 4) :
    returnTime T j k * (2*Real.cos (returnPhase ξ η j k)) =
      returns (2*T*Real.cos (ξ-η)) (2*T*Real.cos ξ) (2*T*Real.cos (ξ+η)) j k := by
  fin_cases j <;> fin_cases k <;> simp [returns, returnTime, returnPhase] <;> ring

/-- The four-step obstruction with the actual split's coordinate error.
The curves are the affine representatives in the checked collar window. -/
theorem weighted_oscillatory_returns {B T b a δ ξ η base p : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hp : 0 ≤ p)
    (slot : Fin 3 → Fin 2) (value : Fin 2 → ℝ)
    (y : Fin 3 → Fin 5 → ℝ) (e : Fin 3 → Fin 4 → ℝ) (weight : Fin 3 → ℝ)
    (q v : Fin 3 → Fin 4 → ℝ → X)
    (hfirst : ∀ j, y j 0 = base) (hlast : ∀ j, y j 4 = value (slot j))
    (he : ∀ j k, 0 ≤ e j k) (hw : ∀ j, p ≤ weight j)
    (hy : ∀ j k, q j k 0 1 = y j k.castSucc)
    (hphase : ∀ j k, q j k 0 0/δ = returnPhase ξ η j k)
    (hd : ∀ j k s, s ∈ Icc (-T) T → HasDerivAt (q j k) (v j k s) s)
    (hv : ∀ j k s, s ∈ Icc (-T) T →
      ‖v j k s - splitVelocity b a δ (q j k 0)‖ ≤ B*|s|)
    (hchild : ∀ j k, |y j k.succ - q j k (returnTime T j k) 1| ≤ e j k) :
    p*(|4*T*Real.cos ξ*(1-Real.cos η)| - 12*B*T^2) ≤
      ∑ j, weight j * ∑ k, e j k := by
  rw [← phase_return_gap, show 12*B*T^2 = 12*(B*T^2) by ring]
  apply weighted_four_step_return hp (by positivity) slot value y e weight hfirst hlast he hw
  intro j k
  have H := transverse_window_error hB hT (hd j k) (hv j k) (returnTime_mem hT j k)
  rw [hy, hphase, return_increments] at H
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp H).1,(abs_le.mp (hchild j k)).1],
    by linarith [(abs_le.mp H).2,(abs_le.mp (hchild j k)).2]⟩)

/-- The flat control has no return displacement. -/
theorem constant_profile_returns (c : ℝ) (j : Fin 3) :
    ∑ k, returns c c c j k = 0 := by
  rw [returns_sum]
  ring

/-- Endpoint errors can cancel in an affine midpoint. -/
theorem midpoint_opposite_errors (l r e : ℝ) :
    ((l+e)+(r-e))/2 = (l+r)/2 := by ring

end KKM.InterpolationTwoValues
