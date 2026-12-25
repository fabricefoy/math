import InterpolationCrossCut

open scoped BigOperators

namespace InterpolationFrontier

/-- Change in distance to an untouched atom after replacing a centered atom by its children. -/
def distanceGain (x l r p y : ℝ) : ℝ :=
  (1-p)*|l-y| + p*|r-y| - |x-y|

theorem distanceGain_nonneg {x l r p y : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hx : x = (1-p)*l+p*r) : 0 ≤ distanceGain x l r p y := by
  have he : x-y = (1-p)*(l-y)+p*(r-y) := by rw [hx]; ring
  have h := abs_add_le ((1-p)*(l-y)) (p*(r-y))
  rw [← he, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp₁), abs_of_nonneg hp] at h
  exact sub_nonneg.mpr h

theorem distanceGain_same {x l r p : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hx : x = (1-p)*l+p*r) : distanceGain x l r p x = 2*p*(1-p)*(r-l) := by
  unfold distanceGain
  rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonneg (sub_nonneg.mpr hr),
    sub_self, abs_zero, sub_zero, hx]
  ring

/-- The two cross terms with the untouched atoms and the split atom's self term. -/
def pairGain {A : Type*} (atoms : Finset A) (v y : A → ℝ) (x l r p w : ℝ) : ℝ :=
  2*w^2*p*(1-p)*(r-l) + 2*w * ∑ i ∈ atoms, v i * distanceGain x l r p (y i)

theorem pairGain_ge_columnMass {A : Type*} (atoms : Finset A) (v y : A → ℝ)
    {x l r p w : ℝ} (hv : ∀ i ∈ atoms, 0 ≤ v i) (hw : 0 ≤ w)
    (hp : 1/3 ≤ p) (hp₁ : p ≤ 2/3) (hl : l ≤ x) (hr : x ≤ r) (hlen : 2 ≤ r-l)
    (hx : x = (1-p)*l+p*r) :
    (8/9) * w * (w + ∑ i ∈ atoms, if y i = x then v i else 0) ≤
      pairGain atoms v y x l r p w := by
  classical
  have hq : 2/9 ≤ p*(1-p) := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp₁)]
  have hb : 4/9 ≤ p*(1-p)*(r-l) := by
    have h := mul_le_mul hq hlen (by norm_num : 0 ≤ (2:ℝ)) (by linarith : 0 ≤ p*(1-p))
    norm_num at h
    exact h
  have hc : 8/9 * (∑ i ∈ atoms, if y i = x then v i else 0) ≤
      ∑ i ∈ atoms, v i * distanceGain x l r p (y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases he : y i = x
    · rw [if_pos he, he, distanceGain_same hl hr hx, mul_comm (8/9 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hv i hi)
    · rw [if_neg he, mul_zero]
      exact mul_nonneg (hv i hi)
        (distanceGain_nonneg (by linarith) (by linarith) hx)
  have hself := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*w^2)
  have hmixed := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*w)
  have hsmall : 0 ≤ ∑ i ∈ atoms, if y i = x then v i else 0 := by
    apply Finset.sum_nonneg
    intro i hi
    split_ifs <;> simp [hv i hi]
  unfold pairGain
  nlinarith [mul_nonneg hw hsmall]

/-- Telescoping in expansion order requires no relation between expansion index and
history depth. -/
theorem frontier_budget (potential w u : ℕ → ℝ) (N : ℕ) (span : ℝ)
    (hstep : ∀ j < N, (8/9)*w j*u j ≤ potential (j+1)-potential j)
    (hspan : potential N-potential 0 ≤ span) :
    ∑ j ∈ Finset.range N, w j*u j ≤ (9/8)*span := by
  have h : (8/9)*(∑ j ∈ Finset.range N, w j*u j) ≤ span := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (f := potential)] at *
    exact (Finset.sum_le_sum (fun j hj => by
      simpa [mul_assoc] using hstep j (Finset.mem_range.mp hj))).trans hspan
  linarith

/-- Small loads cost at most the count times the cutoff. Large loads cost at most the
square budget divided by the cutoff. The inequalities at the two endpoints are inclusive. -/
theorem band_mass {G : Type*} (gates : Finset G) (h : G → ℝ)
    {s a b c C N : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (hcount : (gates.card : ℝ) ≤ N*s^3)
    (hturn : c*s^2 ≤ ∑ g ∈ gates, h g) (hsquare : ∑ g ∈ gates, h g ^ 2 ≤ C*s) :
    (c-a*N-C/b)*s^2 ≤ ∑ g ∈ gates, if a/s ≤ h g ∧ h g ≤ b/s then h g else 0 := by
  classical
  have hsmall : (∑ g ∈ gates, if h g < a/s then h g else 0) ≤
      (gates.card : ℝ)*(a/s) := by
    calc
      _ ≤ ∑ _ ∈ gates, a/s := by
        apply Finset.sum_le_sum
        intro g _
        split_ifs with hlt
        · exact hlt.le
        · positivity
      _ = (gates.card : ℝ)*(a/s) := by simp
  have hp : c*s^2 ≤ (∑ g ∈ gates, if a/s ≤ h g ∧ h g ≤ b/s then h g else 0) +
      (∑ g ∈ gates, if h g < a/s then h g else 0) + (s/b)*(∑ g ∈ gates, h g^2) := by
    refine hturn.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g _
    by_cases hlow : h g < a/s
    · simp [hlow, not_le.mpr hlow, show 0 ≤ s/b * h g^2 by positivity]
    · by_cases hhigh : b/s < h g
      · simp only [hlow, if_false, not_le.mpr hhigh, and_false, zero_add]
        have hg : 0 ≤ h g := (div_pos hb hs).le.trans hhigh.le
        have hbg := (div_lt_iff₀ hs).1 hhigh
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hb).2
        nlinarith [mul_nonneg hg (sub_nonneg.mpr hbg.le)]
      · simp [not_lt.mp hlow, not_lt.mp hhigh, hlow, show 0 ≤ s/b * h g^2 by positivity]
  have hl' := hsmall.trans (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ a/s))
  have hh := mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ s/b)
  have e₁ : N*s^3*(a/s) = (a*N)*s^2 := by field_simp; ring
  have e₂ : s/b*(C*s) = (C/b)*s^2 := by ring
  rw [e₁] at hl'
  rw [e₂] at hh
  linarith

theorem band_frontier_bound {G : Type*} (band : Finset G) (w h u : G → ℝ)
    {s a C : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hlo : ∀ g ∈ band, a/s ≤ h g) (hw : ∀ g ∈ band, h g ≤ w g)
    (hu : ∀ g ∈ band, 0 ≤ u g) (hbudget : ∑ g ∈ band, w g*u g ≤ C*s) :
    ∑ g ∈ band, h g*(u g/h g) ≤ (C/a)*s^2 := by
  calc
    _ = ∑ g ∈ band, u g := by
      apply Finset.sum_congr rfl
      intro g hg
      have hpos := (div_pos ha hs).trans_le (hlo g hg)
      field_simp
    _ ≤ (s/a)*(∑ g ∈ band, w g*u g) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      have h := (div_le_iff₀ hs).mp ((hlo g hg).trans (hw g hg))
      have hh : 1 ≤ s/a*w g := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ ha).2
        simpa [div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using h
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hh (hu g hg)
    _ ≤ (s/a)*(C*s) := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = (C/a)*s^2 := by ring

/-- A topological clock increases along each history, so its total increment
at marked long edges is bounded by its range. -/
theorem clock_long_edges (t : ℕ → ℝ) (n : ℕ) (K : ℝ) (ht : Monotone t) :
    K * (∑ j ∈ Finset.range n, if K < t (j+1)-t j then (1 : ℝ) else 0) ≤ t n-t 0 := by
  rw [Finset.mul_sum, ← Finset.sum_range_sub (f := t)]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · simpa using hj.le
  · simpa using sub_nonneg.mpr (ht (Nat.le_succ j))

/-- Clock, horizontal and vertical coordinates after complete four-step blocks.
Each count gives the number of right steps at its phase. -/
def fourPhaseEndpoint (m a b c d : ℤ) : ℤ × ℤ × ℤ :=
  (4*m+4*a, 2*(a+b+c+d-2*m), 2*(a+c-b-d))

theorem comparable_endpoints (q j : ℤ) (hj : 0 ≤ j) (hjq : j ≤ q) :
    (∀ z ∈ [j, 2*q, 2*q-2*j, j], 0 ≤ z ∧ z ≤ 2*q) ∧
      fourPhaseEndpoint (2*q) j (2*q) (2*q-2*j) j = (8*q+4*j, 0, -4*j) := by
  constructor
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  · simp only [fourPhaseEndpoint, Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring

/-- One left-right-left-right block joins consecutive comparable endpoints. -/
theorem comparable_bridge (q j : ℤ) :
    (8*q+4*j, (0 : ℤ), -4*j) + fourPhaseEndpoint 1 0 1 0 1 =
      (8*q+4*(j+1), 0, -4*(j+1)) := by
  unfold fourPhaseEndpoint
  change (8*q+4*j+4, (0 : ℤ)+0, -4*j+(-4)) = _
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by norm_num, by ring⟩

/-- Matrix entries of the predictable bracket of a pair of alternating fair
diagonal steps. -/
theorem alternating_bracket :
    (1:ℤ)^2 + 1^2 = 2 ∧ 1*1+1*(-1) = (0:ℤ) ∧ 1^2+(-1:ℤ)^2 = 2 := by
  decide

end InterpolationFrontier
