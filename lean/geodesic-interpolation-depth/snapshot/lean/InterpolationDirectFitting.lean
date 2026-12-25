import InterpolationOverlapObstruction

open scoped BigOperators

namespace InterpolationDirectFitting

theorem reciprocal_expansion {η : ℝ} (hη : 1 + η ≠ 0) :
    1 / (1 + η) = 1 - η + η^2 - η^3 / (1 + η) := by
  field_simp
  ring

/-- A positive time step margin for all admissible normalized variances. -/
theorem barrier_margin {s a α : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α)
    (hlo : 4 * α ≤ a) (hhi : a ≤ 1 / 16) :
    α * (1 + s)^2 ≤ (a - α) + (1 - 2 * α - 3 * a) * s + (1 - α) * s^2 := by
  have h₁ : 0 ≤ a - 2 * α := by linarith
  have h₂ : 0 ≤ 1 - 4 * α - 3 * a := by linarith
  have h₃ : 0 ≤ 1 - 2 * α := by linarith
  nlinarith only [h₁, mul_nonneg h₂ hs, mul_nonneg h₃ (sq_nonneg s)]

theorem barrier_increment_identity {s a α t : ℝ} (ht : t ≠ 0)
    (hs : 1 + s ≠ 0) :
    (1 - α) / t + (a - 1) / (t * (1 + s)) - 4 * a * s / (t * (1 + s)^2) =
      ((a - α) + (1 - 2 * α - 3 * a) * s + (1 - α) * s^2) /
        (t * (1 + s)^2) := by
  field_simp
  ring

theorem time_ratio_lower {u d q : ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hdu : d ≤ u) (hq : q ≤ 1) :
    1 + q * u - d - 2 * u^2 ≤ (1 + q * u - u^2 / 2) / (1 + d) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 + d)).2
  have hm : q * u * d ≤ u ^ 2 := by
    calc
      _ ≤ 1 * u * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hu) hd
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_left hdu hu
  nlinarith only [hm, mul_nonneg (sq_nonneg u) hd, sq_nonneg d, sq_nonneg u]

theorem barrier_step_compare {s a α t Espace Etime space time : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (hα : 0 ≤ α)
    (hlo : 4 * α ≤ a) (hhi : a ≤ 1 / 16)
    (hspace : space ≤ 1 - a / (t * (1 + s)) + 4*a*s / (t * (1 + s)^2) + Espace)
    (htime : 1 + (1 - α) / t - 1 / (t * (1 + s)) - Etime ≤ time)
    (hE : Espace + Etime ≤ α / t) : space ≤ time := by
  have hd : 0 < t * (1 + s)^2 := by positivity
  have hm := div_le_div_of_nonneg_right (barrier_margin hs hα hlo hhi) hd.le
  have he : α * (1 + s)^2 / (t * (1 + s)^2) = α / t := by
    have hs' : 1 + s ≠ 0 := by linarith
    field_simp
    ring
  rw [he, ← barrier_increment_identity ht.ne' (by linarith : 1 + s ≠ 0)] at hm
  have hcollect : (a - 1) / (t * (1 + s)) = a / (t * (1 + s)) -
      1 / (t * (1 + s)) := sub_div _ _ _
  rw [hcollect] at hm
  linarith only [hm,hspace,htime,hE]

noncomputable def runKernel {I : Type*} [Fintype I] (P : ℕ → I → I → ℝ) :
    ℕ → ℕ → (I → ℝ) → I → ℝ
  | 0, _, f, x => f x
  | m + 1, j, f, x => ∑ y, P j x y * runKernel P m (j + 1) f y

/-- Backward comparison with a positive supersolution. -/
theorem runKernel_le {I : Type*} [Fintype I] (P : ℕ → I → I → ℝ)
    (f : I → ℝ) (U : ℕ → I → ℝ) (hp : ∀ j x y, 0 ≤ P j x y)
    (h0 : ∀ x, f x ≤ U 0 x)
    (hstep : ∀ j m x, (∑ y, P j x y * U m y) ≤ U (m + 1) x) :
    ∀ m j x, runKernel P m j f x ≤ U m x := by
  intro m
  induction m with
  | zero => intro j x; exact h0 x
  | succ m ih =>
    intro j x
    exact (Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (ih (j + 1) y) (hp j x y))).trans (hstep j m x)

/-- The fitted slope is a moving average of consecutive secants. -/
noncomputable def box (g : ℤ → ℝ) (h : ℕ) (k : ℤ) : ℝ :=
  (∑ i ∈ Finset.range h, g (k + (i : ℤ))) / (h : ℝ)

theorem box_shift (g : ℤ → ℝ) (h : ℕ) (k : ℤ) :
    box g h (k + 1) - box g h k = (g (k + (h : ℤ)) - g k) / (h : ℝ) := by
  unfold box
  have hh := Finset.sum_range_sub (fun i : ℕ => g (k + (i : ℤ))) h
  rw [← sub_div]
  congr 1
  have he : (∑ i ∈ Finset.range h, g (k + 1 + (i : ℤ))) =
      ∑ i ∈ Finset.range h, g (k + ((i + 1 : ℕ) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    exact congrArg g (by omega)
  rw [he, ← Finset.sum_sub_distrib]
  simpa only [Nat.cast_zero, add_zero] using hh

theorem box_modulus {g : ℤ → ℝ} {B : ℝ} (hg : ∀ k, |g k| ≤ B)
    {h : ℕ} (hh : 0 < h) (k : ℤ) :
    |box g h (k + 1) - box g h k| ≤ (2 * B) / (h : ℝ) := by
  rw [box_shift, abs_div, abs_of_pos (by exact_mod_cast hh : (0 : ℝ) < h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith only [hg (k + (h : ℤ)), hg k])

theorem secant_interval_variation (g : ℤ → ℝ) (n : ℕ) (k : ℤ) :
    |g (k + (n : ℤ)) - g k| ≤
      ∑ i ∈ Finset.range n, |g (k + (i : ℤ) + 1) - g (k + (i : ℤ))| := by
  have ht := Finset.sum_range_sub (fun i : ℕ => g (k + (i : ℤ))) n
  have he : (∑ i ∈ Finset.range n, (g (k + (i : ℤ) + 1) - g (k + (i : ℤ)))) =
      g (k + (n : ℤ)) - g k := by
    simpa [Nat.cast_add, add_assoc] using ht
  rw [← he]
  exact Finset.abs_sum_le_sum_abs _ _

theorem box_fit_cost (g : ℤ → ℝ) {h : ℕ} (hh : 0 < h) (k : ℤ) :
    |box g h k - g k| ≤
      ∑ i ∈ Finset.range h, |g (k + (i : ℤ) + 1) - g (k + (i : ℤ))| := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have he : box g h k - g k =
      (∑ i ∈ Finset.range h, (g (k + (i : ℤ)) - g k)) / (h : ℝ) := by
    rw [box, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range h,
        ∑ j ∈ Finset.range h, |g (k + (j : ℤ) + 1) - g (k + (j : ℤ))| := by
      apply Finset.sum_le_sum
      intro i hi
      exact (secant_interval_variation g i k).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Finset.mem_range.mp hi).le) (fun _ _ _ => abs_nonneg _))
    _ = _ := by simp [mul_comm]

/-- Bound the fitting cost by the transported mass near each variation term. -/
theorem transported_variation {I J : Type*} (s : Finset I) (t : Finset J)
    (w : I → ℝ) (v : J → ℝ) (hits : I → J → ℝ) (η : ℝ)
    (hv : ∀ j ∈ t, 0 ≤ v j)
    (hm : ∀ j ∈ t, ∑ i ∈ s, w i * hits i j ≤ η) :
    (∑ i ∈ s, w i * (∑ j ∈ t, hits i j * v j)) ≤ η * (∑ j ∈ t, v j) := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hm j hj) (hv j hj)

/-- At the true secant the two branch residuals have the same leftover defect. -/
theorem secant_cancellation (C L R l r p σ g : ℝ) (hp : p * (l+r) = l)
    (hg : g * (l+r) = R-L) :
    let d := C - ((1-p)*L+p*R)
    (l+r)*(L-C+σ*l+d) = (l+r)*l*(σ-g) ∧
    (l+r)*(R-C-σ*r+d) = (l+r)*r*(g-σ) := by
  dsimp
  constructor
  · linear_combination -(R-L)*hp + l*hg
  · linear_combination -(R-L)*hp - r*hg

/-- A common offset cancels in the paired comparison of two center secants. -/
theorem paired_secant_cost {b T σ₀ σ₁ ψ e₀ e₁ ω : ℝ}
    (hT : 0 ≤ T) (hσ : |σ₀ - σ₁| ≤ ω)
    (h : e₀ - e₁ = 8 * b * T - 4 * T * (σ₀ - σ₁) - ψ) :
    8 * b * T - 4 * T * ω - ψ ≤ |e₀| + |e₁| := by
  have hdiff : σ₀ - σ₁ ≤ ω := (le_abs_self _).trans hσ
  have hm := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 4 * T by positivity)
  have he := (le_abs_self (e₀ - e₁)).trans (abs_sub e₀ e₁)
  linarith only [hm,he,h]

end InterpolationDirectFitting
