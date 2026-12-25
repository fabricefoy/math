import InterpolationAdaptivePhase

open Set
open scoped BigOperators unitInterval

open private blend from InterpolationGateBudget

namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

/-- A phase divided difference stays controlled when the horizontal endpoints merge. -/
theorem phase_secant_bound (c : ℝ → ℝ) {K t l r : ℝ}
    (hK : 0 ≤ K) (ht : t ∈ Icc 0 1)
    (hlip : ∀ x y, |c x - c y| ≤ K * |x-y|) :
    let x := (1-t)*l+t*r
    |(c x - ((1-t)*c l+t*c r))/(r-l)| ≤ 2*K*(t*(1-t)) := by
  dsimp only
  let x := (1-t)*l+t*r
  have hq : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hτ := mul_nonneg ht.1 hq
  by_cases h : r-l = 0
  · simpa [h] using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) hτ
  rw [abs_div, div_le_iff₀ (abs_pos.mpr h)]
  have hl : x-l = t*(r-l) := by dsimp [x]; ring
  have hr : x-r = -(1-t)*(r-l) := by dsimp [x]; ring
  have hleft := hlip x l
  have hright := hlip x r
  rw [hl, abs_mul, abs_of_nonneg ht.1] at hleft
  rw [hr, abs_mul, abs_neg, abs_of_nonneg hq] at hright
  change |c x - ((1-t)*c l+t*c r)| ≤ _
  rw [show c x - ((1-t)*c l+t*c r) =
    (1-t)*(c x-c l)+t*(c x-c r) by ring]
  calc
    _ ≤ (1-t)*|c x-c l|+t*|c x-c r| := by
      simpa only [abs_mul, abs_of_nonneg hq, abs_of_nonneg ht.1] using
        abs_add_le ((1-t)*(c x-c l)) (t*(c x-c r))
    _ ≤ (1-t)*(K*(t*|r-l|))+t*(K*((1-t)*|r-l|)) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft hq)
        (mul_le_mul_of_nonneg_left hright ht.1)
    _ = _ := by ring

/-- Subtract the defect of slope times phase. This estimate requires no
common walk kernel. -/
theorem phase_slope_step (c : ℝ → ℝ) {K M ω t l r z slope slopeL slopeR g u : ℝ}
    (hK : 0 ≤ K) (ht : t ∈ Icc 0 1) (hc : ∀ x, |c x| ≤ 1)
    (hlip : ∀ x y, |c x-c y| ≤ K*|x-y|)
    (hslope : |slope| ≤ M) (hg : |g-slope| ≤ ω)
    (hsl : |slopeL-slope| ≤ ω) (hsr : |slopeR-slope| ≤ ω) :
    let x := (1-t)*l+t*r
    let A := c x-((1-t)*c l+t*c r)
    |g*A+(A/(r-l))*u - (slope*c z-((1-t)*(slopeL*c l)+t*(slopeR*c r)))|
      ≤ 3*ω+M*K*|x-z|+2*K*(t*(1-t))*|u| := by
  dsimp only
  let x := (1-t)*l+t*r
  let A := c x-((1-t)*c l+t*c r)
  have hq : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hA : |A| ≤ 2 := by
    dsimp [A]
    calc
      _ ≤ |c x| + |(1-t)*c l+t*c r| := abs_sub _ _
      _ ≤ 1 + ((1-t)*|c l|+t*|c r|) := by
        apply add_le_add (hc _)
        simpa only [abs_mul, abs_of_nonneg hq, abs_of_nonneg ht.1] using
          abs_add_le ((1-t)*c l) (t*c r)
      _ ≤ 2 := by
        have H := add_le_add (mul_le_mul_of_nonneg_left (hc l) hq)
          (mul_le_mul_of_nonneg_left (hc r) ht.1)
        linarith only [H]
  have hosc (s v : ℝ) (h : |s-slope| ≤ ω) : |(s-slope)*c v| ≤ ω := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul h (hc v) (abs_nonneg _) ((abs_nonneg _).trans h)
  have hshift : |slope*(c x-c z)| ≤ M*K*|x-z| := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hslope (hlip x z) (abs_nonneg _) ((abs_nonneg _).trans hslope)
  have hoscPair : |(1-t)*((slopeL-slope)*c l)+t*((slopeR-slope)*c r)| ≤ ω := by
    calc
      _ ≤ (1-t)*|(slopeL-slope)*c l|+t*|(slopeR-slope)*c r| := by
        simpa only [abs_mul, abs_of_nonneg hq, abs_of_nonneg ht.1] using
          abs_add_le ((1-t)*((slopeL-slope)*c l)) (t*((slopeR-slope)*c r))
      _ ≤ (1-t)*ω+t*ω := add_le_add
        (mul_le_mul_of_nonneg_left (hosc slopeL l hsl) hq)
        (mul_le_mul_of_nonneg_left (hosc slopeR r hsr) ht.1)
      _ = ω := by ring
  have hmain : |(g-slope)*A| ≤ ω*2 := by
    rw [abs_mul]
    exact mul_le_mul hg hA (abs_nonneg _) ((abs_nonneg _).trans hg)
  have hu : |(A/(r-l))*u| ≤ 2*K*(t*(1-t))*|u| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (phase_secant_bound c hK ht hlip) (abs_nonneg _)
  change |g*A+(A/(r-l))*u - (slope*c z-((1-t)*(slopeL*c l)+t*(slopeR*c r)))| ≤ _
  rw [show g*A+(A/(r-l))*u - (slope*c z-((1-t)*(slopeL*c l)+t*(slopeR*c r))) =
      ((g-slope)*A+slope*(c x-c z)) + ((1-t)*((slopeL-slope)*c l)+t*((slopeR-slope)*c r)) +
      (A/(r-l))*u by dsimp [A]; ring]
  have H := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hmain hshift)) hoscPair)) hu)
  linarith only [H]

/-- A balanced split has zero mean transverse defect and nonnegative signed
reward with the indicated choice of transverse increments. -/
theorem adaptive_reward (θ s T v : ℝ) :
    let yL := v - T*Real.cos θ
    let yR := v + T*Real.cos θ
    (yL+yR)/2 = v ∧
    (Real.cos θ-(Real.cos (θ-s)+Real.cos (θ+s))/2)*(yR-yL)
      = 2*T*(1-Real.cos s)*(Real.cos θ)^2 := by
  dsimp only
  rw [Real.cos_add, Real.cos_sub]
  constructor <;> ring

/-- The next mean cosine square has a uniform positive lower bound when
both the sine and the cosine of the chosen step stay away from zero. -/
theorem next_cos_square_lower (θ s : ℝ) {b : ℝ}
    (h₁ : b ≤ (Real.sin s)^2) (h₂ : b ≤ (Real.cos s)^2) :
    b ≤ ((Real.cos (θ-s))^2+(Real.cos (θ+s))^2)/2 := by
  have H := add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Real.sin θ)))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (Real.cos θ)))
  have h := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_sub, Real.cos_add]
  nlinarith only [H, congrArg (b * ·) h]

/-- Three return paths already require three transverse values in a column. -/
theorem adaptive_control_needs_three_values {v T η : ℝ} (hT : 0 < T) (hη : Real.cos η < 1) :
    let left w := w - T*Real.cos (0 : ℝ) + T*Real.cos (-η)
    let right w := w + T*Real.cos (0 : ℝ) - T*Real.cos η
    left (left v) < right (left v) ∧ right (left v) < right (right v) := by
  dsimp only
  rw [Real.cos_zero, Real.cos_neg]
  have H := mul_pos hT (sub_pos.mpr hη)
  constructor <;> nlinarith only [H]

/-- Finite backward mass transfer sums the charge against a bounded
potential without charging shared gates more than their collected mass. -/
theorem phase_replay_upper {A : Type} [Fintype A] [DecidableEq A]
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    (potential charge error : ℕ → A → ℝ) (M : ℝ)
    (hcap : ∀ j i, |potential j i| ≤ M)
    (hlocal : ∀ j i, charge j i - scalarDefect step potential j i ≤ error j i) :
    gateSum step n (targetWeight out) (fun j i w => w*charge j i) ≤
      2*M+gateSum step n (targetWeight out) (fun j i w => w*error j i) := by
  have h := scalar_replay_budget step n out (fun j i => -potential j i)
    (fun j i => charge j i-error j i) M
    (fun i => (neg_le_abs _).trans (hcap 0 i)) ?_
  · simp only [mul_sub, gateSum, Finset.sum_sub_distrib] at h ⊢
    linarith only [h, le_abs_self (potential n out), hcap n out]
  · intro j i
    have H := hlocal j i
    simp only [scalarDefect, blend] at H ⊢
    linarith only [H]

/-- Transporting a lower bound on the conditional cosine square allows
arbitrary choices of phase steps and subtracts only newly stopped mass. -/
theorem adaptive_moment_after_split {A : Type} [Fintype A] [DecidableEq A]
    (step : A → JoinInstruction A) (mass next lost phase : A → ℝ) {b : ℝ}
    (hm : ∀ i, 0 ≤ mass i) (hl : ∀ i, 0 ≤ lost i)
    (hpull : ∀ i, next i+lost i = JoinInstruction.pull step mass i)
    (hlocal : ∀ i, b ≤ blend (step i).fraction
      ((Real.cos (phase (step i).left))^2) ((Real.cos (phase (step i).right))^2)) :
    b*(∑ i, mass i)-(∑ i, lost i) ≤ ∑ i, next i*(Real.cos (phase i))^2 := by
  let U i := (Real.cos (phase i))^2
  have htransport : (∑ i, next i*U i)+(∑ i, lost i*U i) =
      ∑ i, mass i*blend (step i).fraction (U (step i).left) (U (step i).right) := by
    simp only [← Finset.sum_add_distrib, ← add_mul, hpull, JoinInstruction.sum_pull_mul, blend]
  have hmass : b*(∑ i, mass i) ≤
      ∑ i, mass i*blend (step i).fraction (U (step i).left) (U (step i).right) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hlocal i) (hm i)
  have hstop : (∑ i, lost i*U i) ≤ ∑ i, lost i := by
    apply Finset.sum_le_sum
    intro i _
    have H : U i ≤ 1 := by
      dsimp [U]
      nlinarith only [Real.sin_sq_add_cos_sq (phase i), sq_nonneg (Real.sin (phase i))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (hl i)
  change _ ≤ ∑ i, next i*U i
  linarith only [htransport,hmass,hstop]

/-- A double step at the negative phase regenerates the cosine mean. -/
theorem adaptive_cos_mean (theta eta : ℝ) (double : Bool)
    (h : double = true → Real.cos theta = -1) :
    let jump := if double then 2*eta else eta
    (Real.cos (theta-jump)+Real.cos (theta+jump))/2 =
      Real.cos eta*Real.cos theta + (if double then Real.cos eta-Real.cos (2*eta) else 0) := by
  cases double
  · simp only [Bool.false_eq_true, if_false]
    rw [Real.cos_add, Real.cos_sub]
    ring
  · simp only [if_true]
    rw [Real.cos_add, Real.cos_sub, h rfl]
    ring

/-- Sum the regenerated phase mean even when a stopped mass is discarded
at each step. The signed discarded moment stays in the identity. -/
theorem adaptive_cos_mean_total (moment visits discarded : ℕ → ℝ) (n : ℕ)
    (rho c : ℝ)
    (h : ∀ j, moment (j+1) = rho*moment j+c*visits j-discarded j) :
    (1-rho)*(∑ j ∈ Finset.range n, moment j) =
      moment 0-moment n+c*(∑ j ∈ Finset.range n, visits j)-
      (∑ j ∈ Finset.range n, discarded j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, ih, h n]
    ring

/-- Summed positive reward after the first split. The loss term is the
total mass discarded, regardless of the depth or choice of phase steps. -/
theorem adaptive_reward_total (moment active lost reward : ℕ → ℝ)
    (n : ℕ) {b p c loss : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmoment : ∀ j, b*active j-lost j ≤ moment (j+1))
    (hactive : ∀ j, p ≤ active j)
    (hreward : ∀ j, c*moment (j+1) ≤ reward j)
    (hlost : ∑ j ∈ Finset.range n, lost j ≤ loss) :
    c*(b*p*(n : ℝ)-loss) ≤ ∑ j ∈ Finset.range n, reward j := by
  have H (j : ℕ) : c*(b*p-lost j) ≤ reward j := by
    apply le_trans _ (hreward j)
    apply mul_le_mul_of_nonneg_left _ hc
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hactive j) hb) _).trans (hmoment j)
  calc
    _ ≤ c*(b*p*(n : ℝ)-(∑ j ∈ Finset.range n, lost j)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hlost _) hc
    _ = ∑ j ∈ Finset.range n, c*(b*p-lost j) := by
      simp [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => H j

theorem adaptive_displacement_second_moment (x y dx dy : ℝ) :
    (((x-dx)^2+(y-dy)^2)+((x+dx)^2+(y+dy)^2))/2 =
      x^2+y^2+dx^2+dy^2 := by ring

end KKM.InterpolationTreeClipping.Oracle.ReplayFlow
