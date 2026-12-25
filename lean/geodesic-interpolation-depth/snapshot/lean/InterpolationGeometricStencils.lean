import InterpolationGcdFitting

open scoped BigOperators

namespace InterpolationGeometricStencils

def rightJump (k : ℤ) : ℤ := if k % 2 = 0 then 1 else 2

def destination (k : ℤ) (right : Bool) : ℤ :=
  if right then k + rightJump k else k - 1

def advance (right : Bool) (label : ℤ) : ℤ := if right then 1 else 1 - label

/-- Both actual branch labels are determined by the source residue. -/
theorem parity_advance (k : ℤ) (right : Bool) :
    destination k right % 2 = advance right (k % 2) := by
  cases right <;> by_cases h : k % 2 = 0 <;>
    simp only [destination, rightJump, advance, h, Bool.false_eq_true, if_false, if_true] <;>
    omega

theorem parity_compatible (cut : ℤ × Bool → ℕ) :
    InterpolationCompatibleFitting.Compatible ∅ cut Prod.snd
      (fun e : ℤ × Bool => e.1 % 2) (fun e => destination e.1 e.2 % 2)
      (fun _ => advance) := by
  intro e _
  exact parity_advance e.1 e.2

theorem arclength_split {sₗ s sᵣ T : ℝ} (hT : 0 < T)
    (hl : T ≤ s-sₗ) (hr : T ≤ sᵣ-s) (hspan : sᵣ-sₗ ≤ 4*T) :
    let t := (s-sₗ)/(sᵣ-sₗ)
    (1/4 : ℝ) ≤ t ∧ (1/4 : ℝ) ≤ 1-t ∧
      (1-t)*(sₗ-s)+t*(sᵣ-s) = 0 := by
  have hden : 0 < sᵣ-sₗ := by linarith
  dsimp
  refine ⟨(le_div_iff₀ hden).2 (by linarith), ?_, ?_⟩
  · have h := (div_le_iff₀ hden).2
      (show s-sₗ ≤ (3/4 : ℝ)*(sᵣ-sₗ) by linarith)
    linarith
  · field_simp
    ring

theorem centered_square_step {s sₗ sᵣ t T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hcenter : (1-t)*(sₗ-s)+t*(sᵣ-s) = 0)
    (hl : |sₗ-s| ≤ 3*T) (hr : |sᵣ-s| ≤ 3*T) :
    (1-t)*sₗ^2+t*sᵣ^2 ≤ s^2+9*T^2 := by
  have hT : 0 ≤ 3*T := (abs_nonneg _).trans hl
  have bound (u : ℝ) (hu : |u| ≤ 3*T) : u^2 ≤ 9*T^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hT (abs_nonneg u))
    rw [show (3*T-|u|)*(3*T+|u|) = (3*T)^2-|u|^2 by ring, sq_abs] at h
    nlinarith only [h]
  have h := add_le_add (mul_le_mul_of_nonneg_left (bound _ hl) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (bound _ hr) ht)
  have he : (1-t)*sₗ^2+t*sᵣ^2 =
      s^2 + 2*s*((1-t)*(sₗ-s)+t*(sᵣ-s)) + ((1-t)*(sₗ-s)^2+t*(sᵣ-s)^2) := by ring
  rw [he, hcenter, mul_zero, add_zero]
  linarith only [h]

theorem energy_budget (energy : ℕ → ℝ) (T : ℝ) (n : ℕ)
    (h0 : energy 0 = 0) (h : ∀ j < n, energy (j+1) ≤ energy j + 9*T^2) :
    energy n ≤ 9*(n : ℝ)*T^2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn := ih (fun j hj => h j (by omega))
    have hs := h n (by omega)
    push_cast
    linarith only [hs,hn]

theorem stopped_mass_bound {B variance mass n T : ℝ}
    (hB : 0 < B) (hstop : B^2*mass ≤ variance) (hstep : variance ≤ 9*n*T^2)
    (hn : n*T^2 ≤ B^2/1024) : mass ≤ 1/64 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hB)
  nlinarith only [hstop,hstep,hn,sq_nonneg B]

theorem parity_transport {E O rO stopE stopO nextE nextO : ℝ}
    (hlo : O/4 ≤ rO) (hhi : rO ≤ 3*O/4)
    (hstopE : stopE ≤ 1/64) (hstopO : stopO ≤ 1/64)
    (he : nextE = O-rO-stopE) (ho : nextO = E+rO-stopO) :
    E+O/4-1/64 ≤ nextO ∧ O/4-1/64 ≤ nextE := by
  constructor <;> linarith

/-- From cut two onward, both stencils carry a fixed amount of active mass. -/
theorem live_parities (even odd : ℕ → ℝ) (n : ℕ)
    (he : ∀ j, 0 ≤ even j)
    (hmass : ∀ j < n, 63/64 ≤ even j + odd j)
    (hodd : ∀ j, j+1 < n → even j + odd j/4 - 1/64 ≤ odd (j+1))
    (heven : ∀ j, j+1 < n → odd j/4 - 1/64 ≤ even (j+1))
    {j : ℕ} (hj : 2 ≤ j) (hjn : j < n) : 1/64 ≤ even j ∧ 1/64 ≤ odd j := by
  have odd_floor (i : ℕ) (hi : i+1 < n) : 1/8 ≤ odd (i+1) := by
    linarith only [he i, hmass i (by omega), hodd i hi]
  obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
  exact ⟨by linarith only [odd_floor i (by omega), heven (i+1) hjn],
    by linarith only [odd_floor (i+1) hjn]⟩

/-- Any specified integer right jump misses one of the two active parities. -/
theorem nominal_cut_loss {E O : ℝ} (hE : 1/64 ≤ E) (hO : 1/64 ≤ O) (r : ℤ) :
    (1/64 : ℝ) ≤ (if r = 1 then 0 else E) + (if r = 2 then 0 else O) := by
  by_cases h₁ : r = 1
  · subst r
    norm_num
    exact hO
  · by_cases h₂ : r = 2 <;> simp [h₁,h₂] <;> linarith

theorem nominal_total_loss {n : ℕ} (lost : ℕ → ℝ)
    (h : ∀ j ∈ Finset.range n, (1/64 : ℝ) ≤ lost j) :
    (n : ℝ)/64 ≤ ∑ j ∈ Finset.range n, lost j := by
  simpa [div_eq_mul_inv] using (Finset.sum_le_sum h)

/-- Even a common real right jump incurs an edit on one of the two classes. -/
theorem right_edit_cost {E O T : ℝ} (hE : 1/256 ≤ E) (hO : 1/256 ≤ O)
    (hT : 0 ≤ T) (r : ℝ) :
    T/256 ≤ E*|T-r| + O*|2*T-r| := by
  have hgap : T ≤ |T-r|+|2*T-r| := by
    have h := abs_sub (2*T-r) (T-r)
    rwa [show 2*T-r-(T-r) = T by ring, abs_of_nonneg hT, add_comm] at h
  have h₁ := mul_le_mul_of_nonneg_right hE (abs_nonneg (T-r))
  have h₂ := mul_le_mul_of_nonneg_right hO (abs_nonneg (2*T-r))
  linarith only [hgap,h₁,h₂]

/-- Quantitative secant fit on the semicircle, using its defining equation. -/
theorem semicircle_branch {x y u v T : ℝ}
    (hx : |x| ≤ 1/2) (hu : |u| ≤ 1/2) (hy : 1/2 ≤ y) (hv : 1/2 ≤ v)
    (hxy : x^2+y^2 = 1) (huv : u^2+v^2 = 1)
    (hstep : |u-x| ≤ 2*T) :
    |v-y-(-x/y)*(u-x)| ≤ 8*T^2 := by
  have hT : 0 ≤ 2*T := (abs_nonneg _).trans hstep
  have hy0 : 0 < y := by linarith
  have hsec : (v-y)*(v+y) = -(u-x)*(u+x) := by nlinarith only [huv,hxy]
  have hY : |v-y| ≤ |u-x| := by
    have hsum : 1 ≤ v+y := by linarith
    have hX : |u+x| ≤ 1 := (abs_add_le _ _).trans (by linarith)
    have ha := congrArg abs hsec
    rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v+y)] at ha
    calc
      |v-y| ≤ |v-y| *(v+y) := by nlinarith only [mul_nonneg (abs_nonneg (v-y)) (sub_nonneg.mpr hsum)]
      _ = |u-x| *|u+x| := ha
      _ ≤ |u-x| := by simpa using mul_le_mul_of_nonneg_left hX (abs_nonneg (u-x))
  have sq_bound (z : ℝ) (hz : |z| ≤ 2*T) : z^2 ≤ 4*T^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hT (abs_nonneg z))
    rw [show (2*T-|z|)*(2*T+|z|) = (2*T)^2-|z|^2 by ring, sq_abs] at h
    nlinarith only [h]
  have hquad : 2*y*(v-y-(-x/y)*(u-x)) = -((u-x)^2+(v-y)^2) := by
    field_simp
    linear_combination y*(huv-hxy)
  have ha := congrArg abs hquad
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2*y), abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (u-x)^2+(v-y)^2)] at ha
  have hl := mul_nonneg (sub_nonneg.mpr (show 1 ≤ 2*y by linarith))
    (abs_nonneg (v-y-(-x/y)*(u-x)))
  nlinarith only [ha,hl,sq_bound (u-x) hstep,sq_bound (v-y) (hY.trans hstep)]

theorem all_traversal_fit {E : Type*} (s : Finset E)
    (w residual : E → ℝ) {T n : ℝ} (hw : ∀ e ∈ s, 0 ≤ w e)
    (hm : ∑ e ∈ s, w e ≤ n) (hfit : ∀ e ∈ s, |residual e| ≤ 8*T^2) :
    (∑ e ∈ s, w e * |residual e|) ≤ 8*T^2*n := by
  calc
    _ ≤ ∑ e ∈ s, w e * (8*T^2) := Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (hfit e he) (hw e he)
    _ = (∑ e ∈ s, w e) * (8*T^2) := by rw [Finset.sum_mul]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 8*T^2)

/-- Signed defects only see the endpoint expectations, including passive copies. -/
theorem signed_height_telescope (n : ℕ) (average : ℕ → ℝ) (B : ℝ)
    (h : |average 0-average n| ≤ B) :
    |∑ j ∈ Finset.range n, (average j-average (j+1))| ≤ B := by
  rw [show (∑ j ∈ Finset.range n, (average j-average (j+1))) = average 0-average n by
    rw [Finset.sum_sub_distrib]
    have h := Finset.sum_range_sub average n
    rw [Finset.sum_sub_distrib] at h
    linarith]
  exact h

end InterpolationGeometricStencils
