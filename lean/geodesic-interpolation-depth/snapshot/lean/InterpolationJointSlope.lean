import InterpolationSlowSlope

open Function Set
open scoped BigOperators

namespace KKM.InterpolationJointSlope

open KKM.InterpolationBoundedCorrection KKM.InterpolationSlowSlope

/-- A common return at the crossing fixes the seed of excursions started
a period apart. Padding away from the crossing gives the same late label. -/
theorem switch_excursion_labels {S : Type*} [Fintype S]
    (left right : S → S) (root : S) {a m : ℕ}
    (ha : Fintype.card S ≤ a) (hm : Fintype.card S ≤ m) (k : ℕ) :
    let loop := left ∘ right
    let period := (Fintype.card S).factorial
    right^[k] (loop^[m+period] (right (loop^[a] root))) =
      right^[k] (loop^[m] (right (loop^[a+period] root))) := by
  dsimp only
  rw [finite_state_iterate_period (left ∘ right) root ha,
    finite_state_iterate_period (left ∘ right) (right ((left ∘ right)^[a] root)) hm]

/-- The even mesh and the odd mesh meet only at the crossing. -/
theorem crossing_mesh_disjoint (i j : ℤ) :
    2*i ≠ (if 0 < j then 2*j-1 else 2*j+1) := by
  by_cases h : 0 < j <;> simp only [h, if_true, if_false] <;> omega

/-- Matching positive indices are one fine mesh step apart. Their
neighbors are separated by two fine mesh steps away from the crossing. -/
theorem crossing_mesh_adjacent {k : ℤ} (hk : 2 ≤ k) :
    let odd j := if 0 < j then 2*j-1 else 2*j+1
    2*k-odd k = 1 ∧ odd (k+1)-odd k = 2 ∧ odd k-odd (k-1) = 2 := by
  dsimp only
  have h₀ : 0 < k := by omega
  have h₁ : 0 < k+1 := by omega
  have h₂ : 0 < k-1 := by omega
  simp only [h₀,h₁,h₂,if_true]
  omega

/-- Comparing the two centered secants eliminates matching state offsets.
The bounded endpoint correction telescopes across each index block. -/
theorem joint_slope_block_price (n : ℕ)
    (D₀ D₁ slope₀ slope₁ template p₀ p₁ : ℕ → ℝ)
    (gap M omega width : ℝ) (hw : 0 ≤ width)
    (hgap : ∀ i ∈ Finset.range n, gap ≤ D₀ i-D₁ i)
    (hslow : ∀ i ∈ Finset.range n, |slope₀ i-slope₁ i| ≤ omega)
    (hp₀ : ∀ i, |p₀ i| ≤ M) (hp₁ : ∀ i, |p₁ i| ≤ M) :
    let r₀ i := D₀ i-width*slope₀ i-template i-(p₀ (i+1)-p₀ i)
    let r₁ i := D₁ i-width*slope₁ i-template i-(p₁ (i+1)-p₁ i)
    (n : ℝ)*(gap-width*omega)-4*M ≤ ∑ i ∈ Finset.range n, (|r₀ i|+|r₁ i|) := by
  apply matched_blocks_error n (fun i => D₀ i-width*slope₀ i)
    (fun i => D₁ i-width*slope₁ i) template p₀ p₁
    (gap-width*omega) M _ hp₀ hp₁
  intro i hi
  change gap-width*omega ≤ D₀ i-width*slope₀ i-(D₁ i-width*slope₁ i)
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (hslow i hi)).2 hw
  linarith only [hgap i hi,h]

/-- A lower bound for each participating branch mass converts centered
secant errors into a lower bound for the weighted edge error. -/
theorem weighted_secant_comparison {w a b c d p q r s : ℝ}
    (hw : 0 ≤ w) (ha : w ≤ p) (hb : w ≤ q) (hc : w ≤ r) (hd : w ≤ s) :
    w*(|b-a|+|d-c|) ≤ p*|a|+q*|b|+r*|c|+s*|d| := by
  have H := mul_le_mul_of_nonneg_left (add_le_add (abs_sub b a) (abs_sub d c)) hw
  have F := add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg a))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg b)))
    (add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg c))
      (mul_le_mul_of_nonneg_right hd (abs_nonneg d)))
  linarith only [H,F,
    show w*(|b|+|a|+(|d|+|c|)) =
      w*|a|+w*|b|+(w*|c|+w*|d|) by ring]

/-- Oppositely sloped lifted arcs give a persistent difference between
their transverse secants. -/
theorem opposite_arc_secants (b a d A B : ℝ) (had : a ≤ d) (hAB : A ≤ B)
    (hb : 0 < b) (hb₀ : ∀ x ∈ Icc a d, x ≤ b/2)
    (hb₁ : ∀ x ∈ Icc A B, -b/2 ≤ x)
    (h₀ : ∀ x ∈ Icc a d, 0 < 1+2*b*x-x^2 ∧ arcY b x ≤ 2)
    (h₁ : ∀ x ∈ Icc A B, 0 < 1+2*(-b)*x-x^2 ∧ arcY (-b) x ≤ 2) :
    (b/4)*((d-a)+(B-A)) ≤
      (arcY b d-arcY b a)-(arcY (-b) B-arcY (-b) A) := by
  have H₀ := (convex_Icc a d).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (arcY_hasDerivAt (h₀ x hx).1).continuousAt.continuousWithinAt)
    (fun x hx => (arcY_hasDerivAt (h₀ x (interior_subset hx)).1).differentiableAt.differentiableWithinAt)
    (C := b/4) (fun x hx => by
      have hx' := interior_subset hx
      rw [(arcY_hasDerivAt (h₀ x hx').1).deriv]
      unfold arcSlope
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (h₀ x hx').1)).2
      have H := mul_le_mul_of_nonneg_left (h₀ x hx').2 (by positivity : 0 ≤ b/4)
      change b/4*arcY b x ≤ b-x
      linarith only [H,hb₀ x hx'])
    a ⟨le_rfl,had⟩ d ⟨had,le_rfl⟩ had
  have H₁ := (convex_Icc A B).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (arcY_hasDerivAt (h₁ x hx).1).continuousAt.continuousWithinAt)
    (fun x hx => (arcY_hasDerivAt (h₁ x (interior_subset hx)).1).differentiableAt.differentiableWithinAt)
    (C := -b/4) (fun x hx => by
      have hx' := interior_subset hx
      rw [(arcY_hasDerivAt (h₁ x hx').1).deriv]
      unfold arcSlope
      apply (div_le_iff₀ (Real.sqrt_pos.mpr (h₁ x hx').1)).2
      have H := mul_le_mul_of_nonpos_left (h₁ x hx').2 (by linarith only [hb] : -b/4 ≤ 0)
      change -b-x ≤ -b/4*arcY (-b) x
      linarith only [H,hb₁ x hx'])
    A ⟨le_rfl,hAB⟩ B ⟨hAB,le_rfl⟩ hAB
  linarith only [H₀,H₁, show (b/4)*((d-a)+(B-A)) = (b/4)*(d-a)-(-b/4)*(B-A) by ring]

/-- If a killed positive excursion has the adjacent binomial ratio,
reflection leaves the indicated positive fraction of the unrestricted mass. -/
theorem reflected_excursion_mass {p q k m : ℝ} (hm : 0 < m+k+1)
    (hr : q*(m+k+1) = p*(m-k+1)) :
    p-q = p*(2*k)/(m+k+1) := by
  apply (eq_div_iff hm.ne').2
  linear_combination -hr

/-- Distance from the crossing during one excursion. On the odd grid
the step at distance index one returns with probability four sixths.
Zero and the outer stopping index are absorbing. -/
def excursionStep (oddGrid : Bool) (limit state coin : ℕ) : ℕ :=
  if state = 0 ∨ state = limit then state
  else if coin < 3 ∨ (oddGrid = true ∧ state = 1 ∧ coin = 3) then state-1
  else state+1

private theorem excursion_coupling_step (limit x y coin : ℕ)
    (h : x = 0 ∨ x = y) :
    excursionStep true limit x coin = 0 ∨
      excursionStep true limit x coin = excursionStep false limit y coin := by
  rcases h with rfl | rfl
  · exact Or.inl (by simp [excursionStep])
  · by_cases hs : x = 0 ∨ x = limit
    · simp [excursionStep, hs]
    by_cases hsml : coin < 3
    · simp [excursionStep, hs, hsml]
    by_cases hspecial : x = 1 ∧ coin = 3
    · have hne : x ≠ limit := fun he => hs (Or.inr he)
      rw [hspecial.1] at hne
      simp [excursionStep, hspecial.1, hspecial.2, hne]
    · simp [excursionStep, hs, hsml, hspecial]

/-- Under a common sequence of coin outcomes, a completed symmetric
excursion implies that the odd-grid excursion has already returned.
The assertion includes killing at the outer boundary. -/
theorem excursion_returns_no_later (limit x : ℕ) (coins : List ℕ)
    (h : coins.foldl (excursionStep false limit) x = 0) :
    coins.foldl (excursionStep true limit) x = 0 := by
  have invariant (l : List ℕ) (a b : ℕ) (h' : a = 0 ∨ a = b) :
      l.foldl (excursionStep true limit) a = 0 ∨
        l.foldl (excursionStep true limit) a = l.foldl (excursionStep false limit) b := by
    induction l generalizing a b with
    | nil => exact h'
    | cons head tail ih =>
      simpa only [List.foldl_cons] using ih _ _ (excursion_coupling_step limit a b head h')
  rcases invariant coins x x (Or.inr rfl) with hzero | he
  · exact hzero
  · exact he.trans h

/-- A convex-position test that gains one mesh step at a crossing
bounds the total crossing mass, independently of the number of cuts. -/
theorem crossing_visit_budget (V mass : ℕ → ℝ) (n : ℕ) {T R : ℝ}
    (hstart : 0 ≤ V 0) (hend : V n ≤ R)
    (hstep : ∀ j ∈ Finset.range n, T*mass j ≤ V (j+1)-V j) :
    T*(∑ j ∈ Finset.range n, mass j) ≤ R := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_range_sub]
  linarith only [hstart, hend]

end KKM.InterpolationJointSlope
