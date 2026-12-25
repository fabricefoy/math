import InterpolationDirectFitting

open scoped BigOperators

namespace InterpolationCompatibleFitting

/-- One source label determines the destination label for a given cut
and branch on every traversal outside the exception set. -/
def Compatible {E S : Type*} (exception : Set E) (cut : E → ℕ)
    (right : E → Bool) (source target : E → S)
    (advance : ℕ → Bool → S → S) : Prop :=
  ∀ e ∉ exception, target e = advance (cut e) (right e) (source e)

theorem branch_coordinate_bound (x L R t A : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hspan : |R - L| ≤ A) :
    let d := x - ((1-t)*L+t*R)
    |L-x| ≤ A + |d| ∧ |R-x| ≤ A + |d| := by
  dsimp
  constructor
  · rw [show L-x = -(t*(R-L)) - (x-((1-t)*L+t*R)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_neg, abs_mul, abs_of_nonneg ht]
    have hA := (abs_nonneg _).trans hspan
    exact add_le_add_right
      ((mul_le_mul_of_nonneg_left hspan ht).trans (by nlinarith only [mul_nonneg hA (sub_nonneg.mpr ht')])) _
  · rw [show R-x = (1-t)*(R-L) - (x-((1-t)*L+t*R)) by ring]
    apply (abs_sub _ _).trans
    have h := sub_nonneg.mpr ht'
    rw [abs_mul, abs_of_nonneg h]
    have hA := (abs_nonneg _).trans hspan
    exact add_le_add_right
      ((mul_le_mul_of_nonneg_left hspan h).trans (by nlinarith only [mul_nonneg hA ht])) _

/-- Charge the actual residual even if the successor label is exceptional. -/
theorem exceptional_edge_bound {dx dy σ offset ψ₀ ψ₁ T X Y B C O ex ey : ℝ}
    (hB : 0 ≤ B)
    (hx : |dx| ≤ X*T + ex) (hy : |dy| ≤ Y*T + ey)
    (hs : |σ| ≤ B) (ho : |offset| ≤ O*T)
    (hψ₀ : |ψ₀| ≤ C*T) (hψ₁ : |ψ₁| ≤ C*T) :
    |dy - σ*dx - offset - (ψ₁-ψ₀)| ≤ (Y+B*X+O+2*C)*T + ey+B*ex := by
  have hprod : |σ*dx| ≤ B*(X*T+ex) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hx hB)
  have hψ := (abs_sub ψ₁ ψ₀).trans (add_le_add hψ₁ hψ₀)
  have h₁ := add_le_add (abs_sub dy (σ*dx)) (le_refl |offset|)
  have h₂ := (abs_sub (dy-σ*dx) offset).trans h₁
  have h₃ := (abs_sub (dy-σ*dx-offset) (ψ₁-ψ₀)).trans (add_le_add h₂ hψ)
  linarith only [h₃,hy,hprod,ho]

theorem exceptional_mass_bound {E : Type*} (s : Finset E)
    (w cost dx dy : E → ℝ) (A T B : ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e)
    (hc : ∀ e ∈ s, cost e ≤ A*T + dy e + B*dx e) :
    (∑ e ∈ s, w e * cost e) ≤ A*T*(∑ e ∈ s, w e) +
      (∑ e ∈ s, w e*dy e) + B*(∑ e ∈ s, w e*dx e) := by
  calc
    _ ≤ ∑ e ∈ s, w e * (A*T + dy e + B*dx e) :=
      Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hc e he) (hw e he))
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => by ring)

def seed (D : ℕ) (i : Fin (2*D)) : ℤ :=
  if i.val = 0 then -1 else if i.val = 2*D-1 then 2*(D : ℤ) else (i.val : ℤ)

/-- The launch supplies one seed for every phase modulo 2D. -/
theorem seed_residue_injective (D : ℕ) (hD : 2 ≤ D) :
    Function.Injective (fun i : Fin (2*D) => seed D i % (2*(D : ℤ))) := by
  have hmod (i : Fin (2*D)) : seed D i % (2*(D : ℤ)) =
      if i.val = 0 then 2*(D : ℤ)-1
      else if i.val = 2*D-1 then 0 else (i.val : ℤ) := by
    unfold seed
    by_cases h : i.val = 0
    · simp only [h, if_true]
      have h₀ : ((-1 : ℤ) + 2*(D : ℤ)) % (2*(D : ℤ)) = 2*(D : ℤ)-1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rwa [Int.add_emod_right] at h₀
    · by_cases h' : i.val = 2*D-1
      · have hn : 2*D-1 ≠ 0 := by omega
        simp [h',hn]
      · simp only [h,h',if_false]
        exact Int.emod_eq_of_lt (by omega) (by have hi := i.isLt; omega)
  intro i k e
  simp only [hmod] at e
  have hi := i.isLt
  have hk := k.isLt
  apply Fin.ext
  split_ifs at e <;> omega

theorem line_branch_difference (b x a : ℝ) :
    b*(x+a) - b*(x-a) = 2*a*b := by ring

/-- Signed residual differences from two lines cancel the shared offsets. -/
theorem paired_lane_bound {d gap ω s₀ s₁ b₀ b₁ r₀l r₀r r₁l r₁r q : ℝ}
    (hd : 0 ≤ d) (hg : gap ≤ b₀-b₁) (hs : |s₀-s₁| ≤ ω)
    (he : (r₀r-r₀l)-(r₁r-r₁l) = 2*d*((b₀-b₁)-(s₀-s₁))-q) :
    2*d*(gap-ω)-q ≤ |r₀r|+|r₀l|+|r₁r|+|r₁l| := by
  have h₁ := mul_le_mul_of_nonneg_left
    (sub_le_sub hg ((le_abs_self _).trans hs)) (show 0 ≤ 2*d by positivity)
  have h₂ := (le_abs_self ((r₀r-r₀l)-(r₁r-r₁l))).trans (abs_sub _ _)
  linarith only [h₁,h₂,he,abs_sub r₀r r₀l,abs_sub r₁r r₁l]

theorem lane_boundary_cost (n : ℕ) (ψ₀ ψ₁ : ℕ → ℝ) (C : ℝ)
    (h₀ : ∀ i, |ψ₀ i| ≤ C) (h₁ : ∀ i, |ψ₁ i| ≤ C) :
    (∑ i ∈ Finset.range n, ((ψ₀ (i+1)-ψ₀ i)-(ψ₁ (i+1)-ψ₁ i))) ≤ 4*C := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
  have H := (le_abs_self _).trans (abs_sub (ψ₀ n-ψ₀ 0) (ψ₁ n-ψ₁ 0))
  linarith only [H, abs_sub (ψ₀ n) (ψ₀ 0), abs_sub (ψ₁ n) (ψ₁ 0), h₀ 0,h₀ n,h₁ 0,h₁ n]

/-- The positive secant discrepancy remains after all endpoint corrections. -/
theorem weighted_lane_block {I : Type*} (s : Finset I) (w r : I → ℝ)
    (minimum price : ℝ) (h : ∀ i ∈ s, minimum ≤ w i)
    (hprice : price ≤ ∑ i ∈ s, |r i|) (hm : 0 ≤ minimum) :
    minimum * price ≤ ∑ i ∈ s, w i * |r i| := by
  apply (mul_le_mul_of_nonneg_left hprice hm).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _))

end InterpolationCompatibleFitting
