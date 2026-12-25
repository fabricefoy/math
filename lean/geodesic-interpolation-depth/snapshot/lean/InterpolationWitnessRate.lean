import InterpolationReverseFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace InterpolationWitnessRate

/-- The shifted Jensen gain for an ordered pair of projected parents, with
offset measured from the affine centre. -/
noncomputable def shiftedGain (t d x : ℝ) :=
  (1 - t) * |x - t * d| + t * |x + (1 - t) * d| - |x|

theorem shifted_gain_core {t d g x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hg : g ≤ t * (1 - t) * d) (hx : |x| ≤ g / 2) :
    g ≤ shiftedGain t d x := by
  unfold shiftedGain
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (x - t*d)) (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (x + (1-t)*d)) ht
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (sub_nonneg.mpr hu)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht
  linarith only [hg, hx, h₁, h₂, h₃, h₄]

/-- The plateau of width g already buys g² at each untouched partner. -/
theorem integrated_shifted_gain {t d g : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hg : g ≤ t * (1 - t) * d) (hg0 : 0 ≤ g) :
    g ^ 2 ≤ ∫ x in (-(g / 2))..(g / 2), shiftedGain t d x := by
  have hcont : Continuous (shiftedGain t d) := by unfold shiftedGain; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ => g) (g := shiftedGain t d) (show -(g/2) ≤ g/2 by linarith)
    (intervalIntegrable_const) (hcont.intervalIntegrable _ _)
    (fun _ hx => shifted_gain_core ht hu hg (abs_le.mpr hx))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- A large good gate has a definite integrated gain in at least one
projection, after the coordinate-gap bound has been supplied. -/
theorem good_gate_gain {t d c β m : ℝ} (hc : 0 < c) (hm : 0 < m) (hb : 0 < β)
    (ht : β ≤ t) (hu : β ≤ 1 - t) (hd : m * c ≤ d) :
    (β * m * c / 2)^2 ≤ ∫ x in (-(β*m*c/2 / 2))..(β*m*c/2 / 2), shiftedGain t d x := by
  have hτ : β / 2 ≤ t * (1 - t) := by
    rcases le_total t (1 / 2) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-t by linarith) (hb.le.trans ht)]
    · nlinarith [mul_le_mul_of_nonneg_right h (hb.le.trans hu)]
  apply integrated_shifted_gain (hb.le.trans ht) (by linarith) _ (by positivity)
  calc
    _ = (β / 2) * (m * c) := by ring
    _ ≤ _ := mul_le_mul hτ hd (by positivity) (by linarith)

/-- Integrated flow budget plus inverse gain and the diagonal contribution. -/
theorem fourth_power_capacity {A B D gain k W off diag s : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hD : 0 < D) (hk : 0 < k) (hs : 0 < s)
    (hW : k * s ^ 2 ≤ W) (hoff : 0 ≤ off)
    (hgain : k ≤ gain * A ^ 4)
    (hstrip : gain * off ≤ D * (B + 1) * s)
    (hself : k * diag ≤ D * A ^ 2 * s) :
    s / W * (off + diag) ≤ (2 * D / k ^ 2) * A ^ 4 * (B + 1) := by
  have hWp : 0 < W := lt_of_lt_of_le (by positivity) hW
  have h1 : k * off ≤ D * (B + 1) * s * A ^ 4 := by
    calc
      _ ≤ gain * A ^ 4 * off := mul_le_mul_of_nonneg_right hgain hoff
      _ = gain * off * A ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hstrip (by positivity)
  have h2 : k * diag ≤ D * (B + 1) * s * A ^ 4 := by
    apply hself.trans
    have hpow := pow_le_pow_right₀ hA (show 2 ≤ 4 by decide)
    calc
      _ = D * 1 * s * A ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hWp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hW (by positivity))
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add h1 h2)
    (show 0 ≤ k * s by positivity)]

/-- If the factors in (7) and the scale count have double exponential
bounds, the geometric list of candidate horizons costs one more exponential. -/
theorem scale_list_tower {x F n B S : ℝ} {P : ℕ}
    (hx : 1 ≤ x) (hF : 0 ≤ F) (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hf : F ≤ Real.exp (Real.exp x)) (hbase : n ≤ Real.exp (Real.exp x))
    (hratio : B ≤ Real.exp (Real.exp x)) (hcount : (P : ℝ) ≤ Real.exp (Real.exp x))
    (hs : S ≤ F * (n * B ^ P)) :
    S ≤ Real.exp (Real.exp (Real.exp (x+2))) := by
  let y := Real.exp x
  let z := Real.exp y
  have hy : 1 ≤ y := by dsimp [y]; linarith [Real.add_one_le_exp x]
  have hz : 1 ≤ z := by dsimp [z]; linarith [Real.add_one_le_exp y]
  have hyz : y ≤ z := by dsimp [z]; linarith [Real.add_one_le_exp y]
  have hp : (P : ℝ) ≤ z := hcount
  have hb : B ≤ z := hratio
  have hn' : n ≤ z := hbase
  have hf' : F ≤ z := hf
  apply hs.trans
  calc
    _ ≤ z * (z * z ^ P) := by gcongr
    _ = Real.exp (((P : ℝ) + 2) * y) := by
      rw [add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
      dsimp [z]
      ring
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      calc
        _ ≤ (z+2) * z := by gcongr
        _ ≤ Real.exp (3*y) := by
          rw [show (3:ℝ)*y = y+y+y by ring, Real.exp_add, Real.exp_add]
          change (z+2)*z ≤ z*z*z
          have hz2 : 2 ≤ z := by dsimp [z]; linarith [Real.add_one_le_exp y]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
        _ ≤ _ := by
          rw [Real.exp_le_exp, Real.exp_add]
          change 3 * Real.exp x ≤ _
          linarith only [mul_le_mul_of_nonneg_left (show 3 ≤ Real.exp 2 by
            linarith [Real.add_one_le_exp 2]) (Real.exp_pos x).le]

/-- Invert the uniform exclusion with a real rather than an integer A. -/
theorem inverse_triple_log {K s N : ℝ} (hK : 0 < K) (hs : 0 < s)
    (hlarge : Real.exp (Real.exp (Real.exp K)) ≤ s)
    (hexcl : ∀ A : ℝ, 1 ≤ A → Real.exp (Real.exp (Real.exp (K * A ^ 10))) ≤ s →
      A * s ^ 3 < N) :
    (Real.log (Real.log (Real.log s)) / K) ^ ((10 : ℝ)⁻¹) * s ^ 3 < N := by
  let u := Real.log (Real.log (Real.log s)) / K
  have hl := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at hl
  have hl' := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at hl'
  have hl'' := Real.log_le_log (Real.exp_pos _) hl'
  rw [Real.log_exp] at hl''
  have hu : 1 ≤ u := (one_le_div hK).mpr hl''
  have hA : 1 ≤ u ^ ((10 : ℝ)⁻¹) := Real.one_le_rpow hu (by norm_num)
  have hls := lt_of_lt_of_le (Real.exp_pos _) hl
  have hlls := lt_of_lt_of_le (Real.exp_pos _) hl'
  apply hexcl _ hA
  have hpow : (u ^ ((10 : ℝ)⁻¹)) ^ 10 = u := by
    simpa using (Real.rpow_inv_natCast_pow (by linarith : 0 ≤ u) (by decide : (10 : ℕ) ≠ 0))
  rw [hpow]
  dsimp [u]
  rw [mul_div_cancel₀ _ hK.ne', Real.exp_log hlls, Real.exp_log hls, Real.exp_log hs]


/-- Charge one short-chord class by its squared-load potential and its gate count. -/
theorem short_charge {P A c u s mass : ℝ} (hu : 0 ≤ u)
    (hcut : P * (A * c) ≤ u ^ 2)
    (hcs : mass ^ 2 ≤ (P*s) * (A*s^3*c/4)) :
    mass ≤ u * s ^ 2 / 2 := by
  have h : mass ^ 2 ≤ (u * s ^ 2 / 2) ^ 2 := by
    nlinarith only [hcs, mul_le_mul_of_nonneg_right hcut (show 0 ≤ s ^ 4 by positivity)]
  exact le_of_sq_le_sq h (by positivity)

/-- Retained mass from a linear lower budget and a quadratic upper budget. -/
theorem retained_weight {W charge H η E s C₀ β c : ℝ}
    (hl : (H-η)*s^2 ≤ charge) (hu : charge ≤ C₀/4*W)
    (heng : β*(1-β)*c^2*W ≤ E*s^2)
    (hC : 0 < C₀) (hb : 0 < β) (hb' : β < 1) (hc : 0 < c) :
    4*(H-η)/C₀*s^2 ≤ W ∧ W ≤ E/(β*(1-β)*c^2)*s^2 := by
  have ht : 0 < 1-β := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith only [hl,hu]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [heng]

/-- The last maximum in the finite recipe is bounded by a common
factor times the largest tested horizon. -/
theorem threshold_majorant {F n C t g z L h : ℝ}
    (hn : 1 ≤ n) (hf : 0 ≤ F) (ht : 0 < t)
    (hz : 0 < z) (hh : 0 < h)
    (hg : g ≤ F) (hm : C ≤ F^2 * z * n)
    (hd : 2*C ≤ F*t) (hphase : 32*L*C ≤ F*h) :
    max g (max (Real.sqrt (C*n/z)) (max (2*C*Real.sqrt n/t) (32*L*C/h))) ≤ F*n := by
  have hFn := le_mul_of_one_le_right hf hn
  have hn0 : 0 ≤ n := by linarith
  refine max_le (hg.trans hFn) (max_le ?_ (max_le ?_ ?_))
  · refine (Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hz).mpr ?_⟩)
    calc
      C*n ≤ F^2*z*n*n := mul_le_mul_of_nonneg_right hm hn0
      _ = _ := by ring
  · rw [div_le_iff₀ ht]
    have hn' : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn0, by nlinarith⟩
    calc
      _ ≤ F*t*n := by gcongr
      _ = _ := by ring
  · exact (div_le_iff₀ hh).mpr (hphase.trans (mul_le_mul_of_nonneg_right hFn hh.le))


/-- Lower fraction and length cutoffs supply the scale-free plateau
parameter k/A² before integrating. -/
theorem plateau_scale {β m c A b d : ℝ} (hA : 1 ≤ A)
    (hm : 0 < m) (hb : 0 < b) (hd : 0 < d)
    (hβ : b ≤ A*β) (hc : d ≤ A*c) :
    (b*m*d/2)^2 ≤ (β*m*c/2)^2 * A^4 := by
  have ha : 0 < A := by linarith
  have hβ' : 0 < β := pos_of_mul_pos_right (hb.trans_le hβ) ha.le
  have h : b*m*d/2 ≤ β*m*c/2*A^2 := by
    calc
      _ ≤ A*β*m*(A*c)/2 := by gcongr
      _ = _ := by ring
  rw [show (β*m*c/2)^2*A^4 = (β*m*c/2*A^2)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- For the annulus recipe, an inverse loss of degree nine and
a logarithmic radius ratio bounded by X cost at most degree ten. -/
theorem annulus_exponent {X q R r₀ : ℝ} (hx : 1 ≤ X) (hq : 0 < q)
    (hq' : 1 ≤ q*X^9) (hr : Real.log (R/r₀) ≤ X) :
    64 / q * Real.log (R/r₀) ≤ 64 * X^10 := by
  calc
    _ ≤ 64 * X^9 * X := by
      have hp : 0 < X := by linarith
      have h : 64 / q ≤ 64 * X^9 := by
        rw [div_le_iff₀ hq]
        linarith only [hq']
      exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 64 / q)).trans
        (mul_le_mul_of_nonneg_right h hp.le)
    _ = _ := by ring

/-- Keep the moving jump cutoff in the denominator of the last maximum. -/
theorem moving_denominator {n r d z z' : ℝ} (hn : 1 ≤ n) (hr : r^2 ≤ n)
    (hd : 0 ≤ d) (hz0 : 0 ≤ z) (hz : z' ≤ z) (hd' : z' ≤ d / 16) :
    z' ≤ min z (d / (8 * (1+r^2))) * n := by
  rw [min_mul_of_nonneg _ _ (show 0 ≤ n by linarith)]
  refine le_min ?_ (hd'.trans ?_)
  · exact hz.trans (le_mul_of_one_le_right hz0 hn)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 + r^2 ≤ 2*n by linarith) hd]

/-- The chosen capacity constant grows at most quartically in A. -/
theorem capacity_constant {g k m D A : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hA : 1 ≤ A) (hg : m ≤ g^2 * A^4) :
    10^4 * D^2 / (k*g^2) ≤ (10^4 * D^2 / (k*m)) * A^4 := by
  have hg' : 0 < g^2 := pos_of_mul_pos_left (hm.trans_le hg) (by positivity)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 10^4 * D^2 * (k * (g^2 * A^4)) := by gcongr
    _ = _ := by ring


/-- Formula (7), with the moving denominator, from bounds on four factors.
Here z is the minimum of the three terms independent of the last jump. -/
theorem formula_seven {x F base B C t geo z L h d r : ℝ} {P : ℕ}
    (hx : 1 ≤ x) (hf : 0 ≤ F) (hbase : 0 ≤ base) (hB : 0 ≤ B)
    (hn : 1 ≤ base * B^P) (hr : r^2 ≤ base * B^P)
    (ht : 0 < t) (hz : 0 < z) (hh : 0 < h) (hd : 0 < d)
    (hgeo : geo ≤ F) (hm : C ≤ F^2 * min z (d/16))
    (htest : 2*C ≤ F*t) (hphase : 32*L*C ≤ F*h)
    (hF : F ≤ Real.exp (Real.exp x)) (hfirst : base ≤ Real.exp (Real.exp x))
    (hratio : B ≤ Real.exp (Real.exp x)) (hcount : (P : ℝ) ≤ Real.exp (Real.exp x)) :
    let n := base * B^P
    let den := min z (d / (8*(1+r^2)))
    max geo (max (Real.sqrt (C*n/den)) (max (2*C*Real.sqrt n/t) (32*L*C/h))) ≤
      Real.exp (Real.exp (Real.exp (x+2))) := by
  have hm' := moving_denominator hn hr hd.le hz.le (min_le_left z (d/16))
    (min_le_right z (d/16))
  apply scale_list_tower hx hf hbase hB hF hfirst hratio hcount
  apply threshold_majorant hn hf ht (by positivity) hh hgeo _ htest hphase
  rw [mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left hm' (sq_nonneg F))

/-- A uniform estimate for all multipliers and the finite exclusion suffice
at a given witness. The coefficient is independent of the multiplier. -/
theorem witness_rate {K s N : ℝ} (hK : 1 ≤ K) (hs : 0 < s)
    (hlarge : Real.exp (Real.exp (Real.exp (K+2))) ≤ s)
    (S : ℝ → ℝ)
    (hscale : ∀ A : ℝ, 1 ≤ A → S A ≤ Real.exp (Real.exp (Real.exp (K*A^10+2))))
    (hexclude : ∀ A : ℝ, 1 ≤ A → S A ≤ s → A * s^3 < N) :
    (Real.log (Real.log (Real.log s)) / (K+2)) ^ ((10 : ℝ)⁻¹) * s^3 < N := by
  apply inverse_triple_log (by linarith : 0 < K + 2) hs hlarge
  intro A hA h
  apply hexclude A hA
  refine (hscale A hA).trans (le_trans ?_ h)
  have hpow : 1 ≤ A ^ 10 := one_le_pow₀ hA
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith)))

end InterpolationWitnessRate

