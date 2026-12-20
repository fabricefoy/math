import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar estimates for the cubic height barriers of a radial triangle.
The chart and chord estimates enter as hypotheses. -/

namespace KKM.CubicHullEdgeBarrier

def polynomial (u v x y ξ η : ℝ) : ℝ :=
  -2 * (x * η - y * ξ) * (u * ξ + v * η) - 2 * (v - u) * ξ * η

theorem factor_x (u v x y ξ η : ℝ) :
    polynomial u v x y ξ η =
      x * (-2 * η * (u * ξ + v * η)) + ξ * (2 * (y * (u * ξ + v * η) - (v - u) * η)) := by
  unfold polynomial
  ring

theorem factor_y (u v x y ξ η : ℝ) :
    polynomial u v x y ξ η =
      y * (2 * ξ * (u * ξ + v * η)) + η * (-2 * (x * (u * ξ + v * η) + (v - u) * ξ)) := by
  unfold polynomial
  ring

theorem factor_diagonal (u v x y ξ η : ℝ) :
    polynomial u v x y ξ η =
      (1 - x - y) * (2 * (v - u) * ξ ^ 2) +
        (ξ + η) * (2 * ((x * (v - u) + (x + y) * v - (v - u)) * ξ - x * v * (ξ + η))) := by
  unfold polynomial
  ring

inductive Edge where
  | x | y | diagonal

def slack (edge : Edge) (x y : ℝ) : ℝ :=
  match edge with
  | .x => x
  | .y => y
  | .diagonal => 1 - x - y

def slackRate (edge : Edge) (ξ η : ℝ) : ℝ :=
  match edge with
  | .x => ξ
  | .y => η
  | .diagonal => -(ξ + η)

private theorem bound_factor {s d a b C q : ℝ}
    (ha : |a| ≤ C * q ^ 2) (hb : |b| ≤ C * q) :
    |s * a + d * b| ≤ C * (|s| * q ^ 2 + |d| * q) := by
  calc
    _ ≤ |s| * |a| + |d| * |b| := by simpa only [abs_mul] using abs_add_le (s * a) (d * b)
    _ ≤ |s| * (C * q ^ 2) + |d| * (C * q) :=
      add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg s))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg d))
    _ = _ := by ring

/-- B bounds the positions and curvature coefficients on the fixed chart ball.
The velocity-coordinate bounds use the same B, with no orthogonality assumption. -/
theorem polynomial_bound (edge : Edge) {u v x y ξ η B q : ℝ}
    (hB : 1 ≤ B) (hq : 0 ≤ q)
    (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (hγ : |v - u| ≤ B)
    (hξ : |ξ| ≤ B * q) (hη : |η| ≤ B * q) :
    |polynomial u v x y ξ η| ≤ 12 * B ^ 3 *
      (|slack edge x y| * q ^ 2 + |slackRate edge ξ η| * q) := by
  have hB0 : 0 ≤ B := by linarith
  have hB2 : B ≤ B ^ 2 := by nlinarith [mul_nonneg hB0 (sub_nonneg.mpr hB)]
  let t := u * ξ + v * η
  have ht : |t| ≤ 2 * B ^ 2 * q := calc
    _ ≤ |u| * |ξ| + |v| * |η| := by
      simpa only [t, abs_mul] using abs_add_le (u * ξ) (v * η)
    _ ≤ B * (B * q) + B * (B * q) := by gcongr
    _ = _ := by ring
  have htvel (z : ℝ) (hz : |z| ≤ B * q) :
      2 * |z| * |t| ≤ (12 * B ^ 3) * q ^ 2 := calc
    _ ≤ 2 * (B * q) * (2 * B ^ 2 * q) := by gcongr
    _ ≤ _ := by
      nlinarith only [show 0 ≤ B ^ 3 * q ^ 2 by positivity]
  have htpos (z : ℝ) (hz : |z| ≤ B) : |z * t| ≤ 2 * B ^ 3 * q := calc
    _ = |z| * |t| := abs_mul _ _
    _ ≤ B * (2 * B ^ 2 * q) := by gcongr
    _ = _ := by ring
  have hgvel (z : ℝ) (hz : |z| ≤ B * q) : |(v - u) * z| ≤ B ^ 3 * q := calc
    _ = |v - u| * |z| := abs_mul _ _
    _ ≤ B ^ 2 * (B * q) := by gcongr; exact hγ.trans hB2
    _ = _ := by ring
  have h6 : 2 * (2 * B ^ 3 * q + B ^ 3 * q) ≤ (12 * B ^ 3) * q := by
    nlinarith only [show 0 ≤ B ^ 3 * q by positivity]
  cases edge with
  | x =>
    rw [factor_x]
    apply bound_factor
    · rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      exact htvel η hη
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (|y * t| + |(v - u) * η|) := by
          gcongr
          simpa only [abs_zero, sub_zero, zero_sub, abs_neg] using
            abs_sub_le (y * t) 0 ((v - u) * η)
        _ ≤ 2 * (2 * B ^ 3 * q + B ^ 3 * q) := by
          gcongr
          · exact htpos y hy
          · exact hgvel η hη
        _ ≤ _ := h6
  | y =>
    rw [factor_y]
    apply bound_factor
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact htvel ξ hξ
    · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      calc
        _ ≤ 2 * (|x * t| + |(v - u) * ξ|) := by
          gcongr
          exact abs_add_le _ _
        _ ≤ 2 * (2 * B ^ 3 * q + B ^ 3 * q) := by
          gcongr
          · exact htpos x hx
          · exact hgvel ξ hξ
        _ ≤ _ := h6
  | diagonal =>
    rw [slack, slackRate, abs_neg, factor_diagonal]
    apply bound_factor
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      calc
        _ ≤ 2 * B * (B * q) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith only [show 0 ≤ B ^ 3 * q ^ 2 by positivity]
    · let a := x * (v - u) + (x + y) * v - (v - u)
      have hxy : |x + y| ≤ B + B := (abs_add_le x y).trans (add_le_add hx hy)
      have hd : |ξ + η| ≤ B * q + B * q := (abs_add_le ξ η).trans (add_le_add hξ hη)
      have ha : |a| ≤ 4 * B ^ 2 := calc
        _ ≤ |x * (v - u)| + |(x + y) * v| + |v - u| := by
          unfold a
          have h : |x * (v - u) + (x + y) * v - (v - u)| ≤
              |x * (v - u) + (x + y) * v| + |v - u| := by
            simpa only [abs_zero, sub_zero, zero_sub, abs_neg] using
              abs_sub_le (x * (v - u) + (x + y) * v) 0 (v - u)
          exact h.trans
              (add_le_add_right (abs_add_le _ _) _)
        _ ≤ B * B + (B + B) * B + B ^ 2 := by
          simp only [abs_mul]
          gcongr
          exact hγ.trans hB2
        _ = _ := by ring
      have hsub : |a * ξ - x * v * (ξ + η)| ≤ |a| * |ξ| + |x| * |v| * |ξ + η| := by
        simpa only [abs_mul, abs_zero, sub_zero, zero_sub, abs_neg] using
          abs_sub_le (a * ξ) 0 (x * v * (ξ + η))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (|a| * |ξ| + |x| * |v| * |ξ + η|) := by gcongr
        _ ≤ 2 * (4 * B ^ 2 * (B * q) + B * B * (B * q + B * q)) := by gcongr
        _ = _ := by ring

private theorem mul_ge_neg {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    -(A * B) ≤ a * b := by
  have h : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)
  linarith only [h, neg_abs_le (a * b)]

private theorem square_loss {M : ℝ} (hM : 0 < M) (a z q : ℝ) :
    -(a ^ 2 / (8 * M) * q ^ 2) ≤ 2 * M * z ^ 2 - a * z * q := by
  have identity :
      2 * M * z ^ 2 - a * z * q + a ^ 2 / (8 * M) * q ^ 2 =
        (4 * M * z - a * q) ^ 2 / (8 * M) := by
    field_simp [ne_of_gt hM]
    ring
  have h : 0 ≤ (4 * M * z - a * q) ^ 2 / (8 * M) := by positivity
  nlinarith only [identity, h]

private theorem slack_lower_bound {s K C C₀ r : ℝ}
    (hC : 0 ≤ C) (hK : C ≤ 2 * K) (hs : -(C₀ * r ^ 2) ≤ s)
    (hC₀ : 0 ≤ C₀) :
    -((2 * K + C) * C₀ * r ^ 2) ≤ 2 * K * s - C * |s| := by
  have hK' : 0 ≤ 2 * K + C := by linarith
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) h,
      mul_nonneg (mul_nonneg hK' hC₀) (sq_nonneg r)]
  · rw [abs_of_nonpos (le_of_not_ge h)]
    nlinarith only [mul_le_mul_of_nonneg_left hs hK']

/-- Choose K, then M, then the radius. The estimate is uniform in the slack,
its rate, and the speed q and normal speed w. -/
theorem choose_barrier_constants {C C₀ δ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ K > 0, C < K ∧ ∃ M > 0, ∃ r₀ > 0,
      ∀ {r s d q w : ℝ}, 0 ≤ r → r < r₀ → -(C₀ * r ^ 2) ≤ s →
        δ * q ^ 2 ≤
          (2 * δ + 2 * K * s - C * |s| - C * r - C * (δ + K + M) * r ^ 2) * q ^ 2 +
            2 * M * (d ^ 2 + w ^ 2) - C * ((1 + K) * |d| + |w|) * q := by
  let K := C + 1
  have hK : 0 < K := by dsimp [K]; linarith
  have hKC : C < K := by dsimp [K]; linarith
  let S := (C * (1 + K)) ^ 2 + C ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let M := (S + 1) / δ
  have hM : 0 < M := by dsimp [M]; positivity
  have hMδ : M * δ = S + 1 := div_mul_cancel₀ _ (ne_of_gt hδ)
  have hLoss : S / (8 * M) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * M)).2
    calc
      S ≤ 4 * (S + 1) := by linarith only [hS]
      _ = δ / 2 * (8 * M) := by rw [← hMδ]; ring
  let A := C * (δ + K + M) + (2 * K + C) * C₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let r₀ := min 1 (δ / (2 * (C + A + 1)))
  have hr₀ : 0 < r₀ := by dsimp [r₀]; exact lt_min (by norm_num) (by positivity)
  refine ⟨K, hK, hKC, M, hM, r₀, hr₀, ?_⟩
  intro r s d q w hr hrlt hs
  have hr1 : r ≤ 1 := hrlt.le.trans (min_le_left _ _)
  have hrSmall : r * (2 * (C + A + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (hrlt.le.trans (min_le_right _ _))
  have hRad : C * r + A * r ^ 2 ≤ δ / 2 := by
    have hAr : A * r ^ 2 ≤ A * r := by
      nlinarith only [mul_nonneg (mul_nonneg hA hr) (sub_nonneg.mpr hr1)]
    have hExpand : r * (2 * (C + A + 1)) = 2 * (C * r + A * r) + 2 * r := by ring
    rw [hExpand] at hrSmall
    calc
      C * r + A * r ^ 2 ≤ C * r + A * r := add_le_add_left hAr _
      _ ≤ δ / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        calc
          _ = 2 * (C * r + A * r) := by ring
          _ ≤ 2 * (C * r + A * r) + 2 * r := le_add_of_nonneg_right (by positivity)
          _ ≤ δ := hrSmall
  have hSlack := slack_lower_bound hC (by linarith : C ≤ 2 * K) hs hC₀
  have hMain : δ * q ^ 2 + (δ / 2) * q ^ 2 ≤
      (2 * δ + 2 * K * s - C * |s| - C * r - C * (δ + K + M) * r ^ 2) * q ^ 2 := by
    have hCoeff : δ + δ / 2 ≤
        2 * δ + 2 * K * s - C * |s| - C * r - C * (δ + K + M) * r ^ 2 := by
      calc
        _ ≤ 2 * δ - (C * r + A * r ^ 2) := by linarith only [hRad]
        _ = 2 * δ - C * r - C * (δ + K + M) * r ^ 2 +
            (-((2 * K + C) * C₀ * r ^ 2)) := by dsimp only [A]; ring
        _ ≤ _ := by linarith only [hSlack]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right hCoeff (sq_nonneg q)
  have hd := square_loss hM (C * (1 + K)) |d| q
  have hw := square_loss hM C |w| q
  rw [sq_abs] at hd hw
  have hDebt : (C * (1 + K)) ^ 2 / (8 * M) * q ^ 2 + C ^ 2 / (8 * M) * q ^ 2 ≤
      (δ / 2) * q ^ 2 := by
    simpa only [S, add_div, add_mul] using mul_le_mul_of_nonneg_right hLoss (sq_nonneg q)
  have hSquares : -(δ / 2 * q ^ 2) ≤
      2 * M * (d ^ 2 + w ^ 2) - C * ((1 + K) * |d| + |w|) * q := calc
    _ ≤ -((C * (1 + K)) ^ 2 / (8 * M) * q ^ 2 + C ^ 2 / (8 * M) * q ^ 2) :=
      neg_le_neg hDebt
    _ = -((C * (1 + K)) ^ 2 / (8 * M) * q ^ 2) + -(C ^ 2 / (8 * M) * q ^ 2) := by ring
    _ ≤ (2 * M * d ^ 2 - C * (1 + K) * |d| * q) + (2 * M * w ^ 2 - C * |w| * q) :=
      add_le_add hd hw
    _ = _ := by ring
  calc
    δ * q ^ 2 = (δ * q ^ 2 + δ / 2 * q ^ 2) + -(δ / 2 * q ^ 2) := by ring
    _ ≤ _ := by simpa only [add_sub_assoc] using add_le_add hMain hSquares

/-- Scalar product-rule expression for the second derivative of either barrier.
A, A₁, 2*q²+eA are the value and derivatives of the squared-position correction.
The second derivatives of the slack and squared normal height are s₂ and 2*w²+eZ. -/
def barrierSecond (sign f₂ δ K M s d q w A A₁ eA s₂ eZ : ℝ) : ℝ :=
  sign * f₂ + (δ + K * s) * (2 * q ^ 2 + eA) + 2 * K * d * A₁ + K * s₂ * A +
    M * (2 * d ^ 2 + (2 * s - 1) * s₂ + 2 * w ^ 2 + eZ)

/-- The product-rule expression has the lower bound in the manuscript.
The scalar chart bounds are hypotheses, so the estimate can be used at any chord point. -/
theorem barrier_second_lower_bound {B C sign f₂ p δ K M r s d q w A A₁ eA s₂ eZ : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hSign : |sign| ≤ 1)
    (hP : |p| ≤ C * (|s| * q ^ 2 + |d| * q))
    (hf : |f₂ - p| ≤ C * (r * q ^ 2 + |w| * q))
    (hs : |s| ≤ B) (hs' : |2 * s - 1| ≤ B) (hA : |A| ≤ B) (hA₁ : |A₁| ≤ B * q)
    (heA : |eA| ≤ C * r ^ 2 * q ^ 2) (hs₂ : |s₂| ≤ C * r ^ 2 * q ^ 2)
    (heZ : |eZ| ≤ C * r ^ 2 * q ^ 2) :
    let D := C * (2 * B + 1) + 2 * B
    (2 * δ + 2 * K * s - D * |s| - D * r - D * (δ + K + M) * r ^ 2) * q ^ 2 +
          2 * M * (d ^ 2 + w ^ 2) - D * ((1 + K) * |d| + |w|) * q ≤
      barrierSecond sign f₂ δ K M s d q w A A₁ eA s₂ eZ := by
  intro D
  have hB0 : 0 ≤ B := by linarith
  have hCD : C ≤ D := by
    dsimp only [D]
    nlinarith only [hB0, mul_nonneg hC hB0]
  have hBC : 2 * B ≤ D := by
    dsimp [D]
    nlinarith only [mul_nonneg hC (show 0 ≤ 2 * B + 1 by positivity)]
  have hPos : |δ + K * s| ≤ δ + K * B := calc
    _ ≤ |δ| + |K * s| := abs_add_le _ _
    _ = δ + K * |s| := by rw [abs_mul, abs_of_nonneg hδ, abs_of_nonneg hK]
    _ ≤ _ := by gcongr
  have hfAbs : |f₂| ≤ C * ((|s| + r) * q ^ 2 + (|d| + |w|) * q) := calc
    _ = |(f₂ - p) + p| := by rw [sub_add_cancel]
    _ ≤ |f₂ - p| + |p| := abs_add_le _ _
    _ ≤ _ := by nlinarith only [hf, hP]
  have hfLower := mul_ge_neg hSign hfAbs
  have hErrA := mul_ge_neg hPos heA
  have hCross := mul_ge_neg (le_refl |d|) hA₁
  have hErrS := mul_ge_neg hs₂ hA
  have hErrSZ := mul_ge_neg hs' hs₂
  have hErrZ := neg_abs_le eZ
  have hDerErr :
      -(D * (δ + K + M) * r ^ 2 * q ^ 2) ≤
        (δ + K * s) * eA + K * (s₂ * A) + M * ((2 * s - 1) * s₂ + eZ) := by
    have hC₁ : (δ + K * B) * C + K * C * B + M * (B * C + C) ≤
        D * (δ + K + M) := by
      have hK' : K * (2 * B * C) ≤ K * D := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        dsimp [D]
        nlinarith only [hB0, hC]
      have hM' : M * (B * C + C) ≤ M * D := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        dsimp [D]
        nlinarith only [hB0, mul_nonneg hB0 hC]
      nlinarith only [mul_le_mul_of_nonneg_left hCD hδ, hK', hM']
    have hLoss := mul_le_mul_of_nonneg_right hC₁
      (show 0 ≤ r ^ 2 * q ^ 2 by positivity)
    have hErrZ' : -(C * r ^ 2 * q ^ 2) ≤ eZ := by linarith only [heZ, hErrZ]
    nlinarith only [hLoss, hErrA, mul_le_mul_of_nonneg_left hErrS hK,
      mul_le_mul_of_nonneg_left (add_le_add hErrSZ hErrZ') hM]
  have hRate : -(D * (K * |d| * q)) ≤ 2 * K * (d * A₁) := by
    have hD := mul_le_mul_of_nonneg_right hBC (show 0 ≤ K * |d| * q by positivity)
    nlinarith only [hD, mul_le_mul_of_nonneg_left hCross (show 0 ≤ 2 * K by positivity)]
  have hHeight := mul_le_mul_of_nonneg_right hCD
    (show 0 ≤ (|s| + r) * q ^ 2 + (|d| + |w|) * q by positivity)
  unfold barrierSecond
  nlinarith only [hfLower, hDerErr, hRate, hHeight]

/-- A single choice of K, M and radius works on all three edges, for both
signs, and for every pointwise tuple satisfying the chart estimates. -/
theorem uniform_edge_barrier {B C C₀ δ : ℝ}
    (hB : 1 ≤ B) (hC : 12 * B ^ 3 ≤ C) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ K > 0, ∃ M > 0, ∃ r₀ > 0,
      ∀ (edge : Edge) {r u v x y ξ η q w sign f₂ A A₁ eA s₂ eZ : ℝ},
        let s := slack edge x y
        let d := slackRate edge ξ η
        0 ≤ r → r < r₀ → -(C₀ * r ^ 2) ≤ s → 0 ≤ q → |sign| ≤ 1 →
        |x| ≤ B → |y| ≤ B → |u| ≤ B → |v| ≤ B → |v - u| ≤ B →
        |ξ| ≤ B * q → |η| ≤ B * q →
        |f₂ - polynomial u v x y ξ η| ≤ C * (r * q ^ 2 + |w| * q) →
        |s| ≤ B → |2 * s - 1| ≤ B → |A| ≤ B → |A₁| ≤ B * q →
        |eA| ≤ C * r ^ 2 * q ^ 2 → |s₂| ≤ C * r ^ 2 * q ^ 2 →
        |eZ| ≤ C * r ^ 2 * q ^ 2 →
        δ * q ^ 2 ≤ barrierSecond sign f₂ δ K M s d q w A A₁ eA s₂ eZ := by
  have hB0 : 0 ≤ B := by linarith
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ 12 * B ^ 3).trans hC
  let D := C * (2 * B + 1) + 2 * B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨K, hK, _, M, hM, r₀, hr₀, hRadius⟩ := choose_barrier_constants hD hC₀ hδ
  refine ⟨K, hK, M, hM, r₀, hr₀, ?_⟩
  intro edge r u v x y ξ η q w sign f₂ A A₁ eA s₂ eZ s d
    hr hRadius' hsLower hq hSign hx hy hu hv hγ hξ hη hf hs hs' hA hA₁ heA hs₂ heZ
  have hP : |polynomial u v x y ξ η| ≤ C * (|s| * q ^ 2 + |d| * q) :=
    (polynomial_bound edge hB hq hx hy hu hv hγ hξ hη).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))
  exact (hRadius hr hRadius' hsLower).trans
    (barrier_second_lower_bound hB hC0 hδ.le hK.le hM.le hr hq hSign
      hP hf hs hs' hA hA₁ heA hs₂ heZ)

#print axioms KKM.CubicHullEdgeBarrier.polynomial_bound
#print axioms KKM.CubicHullEdgeBarrier.uniform_edge_barrier

end KKM.CubicHullEdgeBarrier

