import InterpolationForkClock
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real Set
open scoped BigOperators
open scoped Classical
noncomputable section
namespace InterpolationHeat

/-- Planar heat potential in variance coordinates. The second argument is |x|². -/
def potential (t y start r : ℝ) : ℝ :=
  ∫ a in (max t start - t + r^2)..(3-t+r^2), exp (-y/(2*a))/a

theorem potential_nonneg {t y start r : ℝ} (ht : t ≤ 2) (hs : start ≤ 2) (hr : 0 < r) :
    0 ≤ potential t y start r := by
  apply intervalIntegral.integral_nonneg (by linarith [max_le ht hs])
  intro a ha
  have h : 0 < a := by linarith [ha.1, le_max_left t start, sq_pos_of_pos hr]
  positivity

theorem initial {start r ε : ℝ} (hs : ε ≤ start) (hu : start ≤ 2)
    (he : 0 < ε) (hr : r ≤ 1) (hp : 0 < r) :
    potential 0 0 start r ≤ log (4/ε) := by
  have h : 0 < start := he.trans_le hs
  simp only [potential, max_eq_right h.le, sub_zero, neg_zero, zero_div, exp_zero, one_div]
  have hd : ∀ x ∈ uIcc (start+r^2) (3+r^2), HasDerivAt log x⁻¹ x := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    exact Real.hasDerivAt_log (by linarith [hx.1, sq_nonneg r])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
        exact continuousOn_id.inv₀ fun x hx => by
          change x ≠ 0
          linarith [hx.1,sq_nonneg r]), Real.log_div (by norm_num) he.ne']
  exact sub_le_sub (Real.log_le_log (by positivity) (by nlinarith))
    (Real.log_le_log he (by nlinarith))

theorem contact {start t y r : ℝ} (hs : start ≤ t) (ht : t ≤ 2)
    (hr : 0 < r) (hy : y ≤ r^2) :
    log (1/r^2) - 1/2 ≤ potential t y start r := by
  simp only [potential, max_eq_left hs, sub_self, zero_add]
  have hab : r^2 ≤ 3-t+r^2 := by linarith
  have hp : ∀ x ∈ Icc (r^2) (3-t+r^2), 0 < x :=
    fun x hx => (sq_pos_of_pos hr).trans_le hx.1
  let f := fun a : ℝ => log a + (r^2/2)/a
  let g := fun a : ℝ => a⁻¹ - (r^2/2)/a^2
  have hd : ∀ x ∈ uIcc (r^2) (3-t+r^2), HasDerivAt f (g x) x := by
    rw [uIcc_of_le hab]
    intro x hx
    have h := (hp x hx).ne'
    convert (Real.hasDerivAt_log h).add ((hasDerivAt_const x (r^2/2)).div (hasDerivAt_id' x) h) using 1
    dsimp [g]
    ring
  have hi : IntervalIntegrable g MeasureTheory.volume (r^2) (3-t+r^2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_id.inv₀ fun x hx => (hp x hx).ne').sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun x hx => pow_ne_zero _ (hp x hx).ne')
  have hj : IntervalIntegrable (fun a : ℝ => exp (-y/(2*a))/a)
      MeasureTheory.volume (r^2) (3-t+r^2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun x hx => mul_ne_zero two_ne_zero (hp x hx).ne'))).div continuousOn_id
        (fun x hx => (hp x hx).ne')
  apply le_trans _ (intervalIntegral.integral_mono_on hab hi hj ?_)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, Real.log_div one_ne_zero
      (by positivity), Real.log_one]
    have ha : 1 ≤ 3-t+r^2 := by nlinarith
    unfold f
    have ht' : r^2 / 2 / r^2 = 1/2 := by field_simp; ring
    rw [ht']
    linarith [Real.log_nonneg ha, show 0 ≤ r^2/2/(3-t+r^2) by
      have : 0 < 3-t+r^2 := by linarith
      positivity]
  · intro a ha
    have h := hp a ha
    calc
      g a = (-r^2/(2*a)+1)/a := by unfold g; field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ h.le
        exact (add_le_add_right (div_le_div_of_nonneg_right (neg_le_neg hy)
          (by positivity : 0 ≤ 2*a)) (1:ℝ)).trans (Real.add_one_le_exp _)


/-- A second-order upper Taylor bound on a normalized segment. -/
theorem segment {f g h : ℝ → ℝ} {B : ℝ}
    (df : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (h x) x)
    (bound : ∀ x ∈ Ioo (0:ℝ) 1, h x ≤ B) :
    f 1 - f 0 ≤ g 0 + B/2 := by
  have mono : ∀ x ∈ Ioo (0:ℝ) 1, g x ≤ g 0 + B*x := by
    intro x hx
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g h hx.1
      (fun u hu => (dg u ⟨hu.1,hu.2.trans hx.2.le⟩).continuousAt.continuousWithinAt)
      (fun u hu => dg u ⟨hu.1.le, (hu.2.trans hx.2).le⟩)
    rw [sub_zero, eq_div_iff hx.1.ne'] at he
    linarith [mul_le_mul_of_nonneg_right (bound z ⟨hz.1,hz.2.trans hx.2⟩) hx.1.le]
  let F := fun x => f x - B/2*x^2
  have derivF : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt F (g x - B*x) x := by
    intro x hx
    convert (df x hx).sub (((hasDerivAt_id' x).pow 2).const_mul (B/2)) using 1
    norm_num
    ring
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F (fun x => g x - B*x) zero_lt_one
    (fun x hx => (derivF x hx).continuousAt.continuousWithinAt)
    (fun x hx => derivF x (Ioo_subset_Icc_self hx))
  simp only [F,sub_zero, div_one, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  linarith [mono z hz]

/-- This is one component of the contraction. The discrepancy at the right endpoint
is available before sampling the jump. -/
theorem shifted_abel (old new prev next : ℝ) :
    (new*next-old*prev) = old*(next-prev)+(new-old)*next := by ring

/-- Spatial Taylor expansion of V - H:E_next at the new clock time.
The time increment is tested at the old position. -/
theorem discrete_taylor {f g h : ℝ → ℝ} {old new corr₀ corr₁ shift noise cost
    quad timeErr spaceErr : ℝ}
    (df : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (h x) x)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, h x ≤ quad + 2*spaceErr)
    (left : f 0 - (old-shift) ≤ timeErr)
    (right : f 1 = new-corr₁)
    (mean : g 0 + quad/2 + corr₀ - shift = noise)
    (budget : timeErr + spaceErr ≤ cost) :
    (new-corr₁)-(old-corr₀) ≤ noise + cost := by
  linarith [segment df dg hb]

variable {Ω : Type}

/-- At tick i check the current disk and the NEXT predictable error. -/
def blocked (k : ℕ) (Y err : ℕ → Ω → ℝ) (r b : ℝ) (i : ℕ) (ω : Ω) : Prop :=
  (k ≤ i ∧ Y i ω ≤ r^2) ∨ b < err (i+1) ω

def live (stop : ℕ → Ω → Prop) (j : ℕ) (ω : Ω) : Prop :=
  ∀ i < j, ¬stop i ω

theorem predictable {stop : ℕ → Ω → Prop} {j : ℕ} {x y : Ω}
    (h : ∀ i ≤ j, stop i x ↔ stop i y) :
    live stop (j+1) x ↔ live stop (j+1) y := by
  unfold live
  exact forall_congr' fun i => forall_congr' fun hi => not_congr (h i (Nat.le_of_lt_succ hi))

def halt (stop : ℕ → Ω → Prop) (ω : Ω) : ℕ → ℕ
  | 0 => 0
  | i+1 => if live stop (i+1) ω then i+1 else halt stop ω i

theorem halt_le (stop : ℕ → Ω → Prop) (ω : Ω) (j : ℕ) : halt stop ω j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ i ih => rw [halt]; split <;> omega

theorem at_halt (stop : ℕ → Ω → Prop) (ω : Ω) (j : ℕ) :
    live stop (halt stop ω j) ω ∧ (halt stop ω j = j ∨ stop (halt stop ω j) ω) := by
  induction j with
  | zero => rw [halt]; exact ⟨fun _ h => by omega,Or.inl rfl⟩
  | succ i ih =>
    rw [halt]
    split
    · exact ⟨by assumption, Or.inl rfl⟩
    · rename_i h
      refine ⟨ih.1, Or.inr ?_⟩
      rcases ih.2 with he | he
      · rw [he] at ih ⊢
        by_contra hn
        apply h
        intro l hl
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h'|h'
        · exact ih.1 l h'
        · exact h' ▸ hn
      · exact he

theorem stopped_sum (stop : ℕ → Ω → Prop) (ω : Ω) (f : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, (if live stop (i+1) ω then f (i+1)-f i else 0) =
      f (halt stop ω j) - f 0 := by
  induction j with
  | zero => simp [halt]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, halt]
    split
    · rename_i h
      have h' : halt stop ω i = i := by
        rcases (at_halt stop ω i).2 with he|he
        · exact he
        · exact (h _ (Nat.lt_succ_of_le (halt_le stop ω i)) he).elim
      rw [h']
      ring
    · ring

theorem stop_contact {Y err : ℕ → Ω → ℝ} {r b : ℝ} {k N : ℕ} {ω : Ω}
    (good : ∀ i ≤ N, err i ω ≤ b)
    (hit : ∃ i ≤ N, k ≤ i ∧ Y i ω ≤ r^2) :
    let τ := halt (blocked k Y err r b) ω N
    k ≤ τ ∧ Y τ ω ≤ r^2 := by
  dsimp only
  obtain ⟨i,hi,hk,hy⟩ := hit
  obtain ⟨hl,he⟩ := at_halt (blocked k Y err r b) ω N
  rcases he with h|h
  · rw [h] at hl ⊢
    have : i = N := by
      by_contra hh
      exact hl i (by omega) (Or.inl ⟨hk,hy⟩)
    exact this ▸ And.intro hk hy
  · rcases h with hh|hh
    · exact hh
    · by_cases he : halt (blocked k Y err r b) ω N = N
      · rw [he] at hl ⊢
        have : i = N := by
          by_contra hh'
          exact hl i (by omega) (Or.inl ⟨hk,hy⟩)
        rw [this] at hk hy
        exact ⟨hk,hy⟩
      · exact (not_lt_of_ge (good _ (Nat.lt_of_le_of_ne (halt_le _ _ _) he)) hh).elim

/-- The noise includes the centered fluctuations of the trace cost as well as
those of the linear and quadratic terms.
Past tests may inspect both histories up to the current tick. -/
def Centered [Fintype Ω] (p : Ω → ℝ) (past : ℕ → Ω → Ω → Prop)
    (noise : ℕ → Ω → ℝ) (N : ℕ) : Prop :=
  ∀ j < N, ∀ test : Ω → ℝ, (∀ x y, past j x y → test x = test y) →
    ∑ x, p x * (test x * noise j x) = 0

variable {ι : Type} [Fintype ι]

/-- Time Taylor on either closed mesh cell, allowing one-sided data at
the ends. Only the interior derivative is needed. -/
theorem time_segment {f g : ℝ → ℝ} {B : ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (hu : ∀ x ∈ Ioo (0:ℝ) 1, g x ≤ B) :
    f 1 - f 0 ≤ B := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc hd
  have h := hu x hx
  rw [he] at h
  simpa using h

/-- Use the shifted predictable error in both segments. The spatial
quadratic test is the OLD half-Hessian applied to the raw square. -/
theorem heat_step {f g h time slope : ℝ → ℝ} {V₀ V₁ lin cost₁ cost₂ : ℝ}
    {H₀ H₁ E₀ E₁ raw quad : ι → ℝ}
    (df : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (h x) x)
    (space : ∀ x ∈ Ioo (0:ℝ) 1, h x ≤ 2*(H₀ ⬝ᵥ raw) + 2*cost₁)
    (hc : ContinuousOn time (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt time (slope x) x)
    (pde : ∀ x ∈ Ioo (0:ℝ) 1, slope x ≤ cost₂ - H₀ ⬝ᵥ quad + H₀ ⬝ᵥ (E₁-E₀))
    (start : time 0 = V₀-H₀ ⬝ᵥ E₁) (join : time 1 = f 0)
    (finish : f 1 = V₁-H₁ ⬝ᵥ E₁) (linear : g 0 = lin) :
    V₁ - V₀ ≤ (lin + H₀ ⬝ᵥ (raw-quad)) + (cost₁+cost₂) +
      H₀ ⬝ᵥ (E₁-E₀) + (H₁-H₀) ⬝ᵥ E₁ := by
  have hh := time_segment hc hd pde
  rw [join,start,dotProduct_sub] at hh
  have hs := segment df dg space
  rw [finish,linear] at hs
  rw [dotProduct_sub,dotProduct_sub,sub_dotProduct]
  linarith

theorem stopped_expectation [Fintype Ω] (p : Ω → ℝ) (past : ℕ → Ω → Ω → Prop)
    (stop : ℕ → Ω → Prop) (V cost noise : ℕ → Ω → ℝ) (H E : ℕ → Ω → ι → ℝ) (N : ℕ)
    (hp : ∀ x, 0 ≤ p x)
    (pre : ∀ j < N, ∀ x y, past j x y → ∀ i ≤ j, stop i x ↔ stop i y)
    (cent : Centered p past noise N)
    (step : ∀ j < N, ∀ x, live stop (j+1) x →
      V (j+1) x - V j x ≤ noise j x + cost j x +
        H j x ⬝ᵥ (E (j+1) x - E j x) +
        (H (j+1) x - H j x) ⬝ᵥ E (j+1) x)
    (zero : ∀ x, E 0 x = 0) :
    ∑ x, p x * (V (halt stop x N) x - H (halt stop x N) x ⬝ᵥ E (halt stop x N) x -
      V 0 x - ∑ j ∈ Finset.range N, (if live stop (j+1) x then cost j x else 0)) ≤ 0 := by
  let f := fun (j : ℕ) x => V j x - H j x ⬝ᵥ E j x
  let test := fun j x => if live stop (j+1) x then (1:ℝ) else 0
  calc
    _ ≤ ∑ x, p x * ∑ j ∈ Finset.range N, test j x * noise j x := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      have he := stopped_sum stop x (fun i => f i x) N
      have h0 : f 0 x = V 0 x := by simp [f, zero]
      rw [h0] at he
      change f (halt stop x N) x - V 0 x - _ ≤ _
      rw [← he, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j hj
      simp only [test]
      split
      · rename_i hl
        have hh := step j (Finset.mem_range.mp hj) x hl
        unfold f
        rw [dotProduct_sub,sub_dotProduct] at hh
        linarith
      · simp
    _ = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j hj
      have h := Finset.mem_range.mp hj
      apply cent j h (test j)
      intro x y hxy
      simp only [test, predictable (pre j h x y hxy)]

def flag (P : Prop) : ℝ := if P then 1 else 0

/-- There is no conditioning on successful bracket control. The budget covers
the endpoint correction and every paid tick on every stopped path. -/
theorem disk_test [Fintype Ω] (p : Ω → ℝ) (past : ℕ → Ω → Ω → Prop)
    (Y err cost noise : ℕ → Ω → ℝ) (H E : ℕ → Ω → ι → ℝ) (t : ℕ → ℝ) (N k : ℕ)
    (start ε r b : ℝ)
    (hp : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1)
    (he : 0 < ε) (hs : ε ≤ start) (hu : start ≤ 2)
    (hr : 0 < r) (hr' : r ≤ 1)
    (ht : ∀ i ≤ N, t i ≤ 2) (tk : ∀ i ≤ N, k ≤ i → start ≤ t i)
    (t0 : t 0 = 0) (y0 : ∀ x, Y 0 x = 0) (zero : ∀ x, E 0 x = 0)
    (pre : ∀ j < N, ∀ x y, past j x y → ∀ i ≤ j,
      Y i x = Y i y ∧ err (i+1) x = err (i+1) y)
    (cent : Centered p past noise N)
    (step : ∀ j < N, ∀ x, live (blocked k Y err r b) (j+1) x →
      potential (t (j+1)) (Y (j+1) x) start r - potential (t j) (Y j x) start r ≤
      noise j x + cost j x + H j x ⬝ᵥ (E (j+1) x - E j x) +
        (H (j+1) x - H j x) ⬝ᵥ E (j+1) x)
    (budget : ∀ x, let τ := halt (blocked k Y err r b) x N
      H τ x ⬝ᵥ E τ x + ∑ j ∈ Finset.range N,
        (if live (blocked k Y err r b) (j+1) x then cost j x else 0) ≤ 1)
    (bad : ∑ x, p x * flag (¬ ∀ i ≤ N, err i x ≤ b) ≤ 1/64)
    (gap : 0 < log (1/r^2)-1/2)
    (ratio : log (4/ε)+1 ≤ (1/8-1/64)*(log (1/r^2)-1/2)) :
    ∑ x, p x * flag (∃ i ≤ N, k ≤ i ∧ Y i x ≤ r^2) ≤ 1/8 := by
  let stop := blocked k Y err r b
  let V := fun j x => potential (t j) (Y j x) start r
  let D := log (1/r^2)-1/2
  have hh := stopped_expectation p past stop V cost noise H E N hp
    (fun j hj x y hxy i hi => by
      obtain ⟨h₁,h₂⟩ := pre j hj x y hxy i hi
      simp only [stop, blocked, h₁,h₂]) cent step zero
  let hit := fun x => ∃ i ≤ N, k ≤ i ∧ Y i x ≤ r^2
  let fail := fun x => ¬ ∀ i ≤ N, err i x ≤ b
  have lower : ∀ x, (flag (hit x) - flag (fail x))*D ≤ V (halt stop x N) x := by
    intro x
    have hl := halt_le stop x N
    have hn := potential_nonneg (y := Y (halt stop x N) x) (ht _ hl) hu hr
    by_cases hf : fail x
    · simp only [flag, if_pos hf]
      split <;> linarith [show 0 < D from gap]
    · have good : ∀ i ≤ N, err i x ≤ b := not_not.mp hf
      simp only [flag, if_neg hf, sub_zero]
      split
      · rename_i hi
        have hc := stop_contact good hi
        rw [one_mul]
        exact contact (tk _ hl hc.1) (ht _ hl) hr hc.2
      · simpa using hn
  have main : (∑ x, p x * flag (hit x) - ∑ x, p x * flag (fail x)) * D ≤ log (4/ε)+1 := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    apply le_trans _ (show _ ≤ log (4/ε)+1 from add_le_of_nonpos_of_le hh
      (show ∑ x, p x * (log (4/ε)+1) ≤ log (4/ε)+1 by rw [← Finset.sum_mul, mass, one_mul]))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_sub, mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    have hx : V 0 x ≤ log (4/ε) := by
      simp only [V,t0,y0]
      exact initial hs hu he hr' hr
    have hx' := budget x
    dsimp only at hx'
    have hlow := lower x
    unfold stop at hlow ⊢
    apply hlow.trans
    have alg : ∀ a b c d e : ℝ, c ≤ e → b+d ≤ 1 → a ≤ a-b-c-d+(e+1) := by
      intros; linarith
    exact alg _ _ _ _ _ hx hx'
  change ∑ x, p x * flag (hit x) ≤ _
  have hd := le_of_mul_le_mul_right (main.trans ratio) gap
  unfold fail at hd
  linarith

theorem radius_choice {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    let r := exp (-24)*ε^5
    0 < r ∧ r ≤ 1 ∧ 0 < log (1/r^2)-1/2 ∧
    log (4/ε)+1 ≤ (1/8-1/64)*(log (1/r^2)-1/2) := by
  dsimp only
  have hr : 0 < exp (-24)*ε^5 := by positivity
  have hub := mul_le_one₀ (Real.exp_le_one_iff.mpr (by norm_num : (-24:ℝ) ≤ 0))
    (by positivity) (pow_le_one₀ he.le hu (n := 5))
  refine ⟨hr,hub,?_⟩
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow, Real.log_mul
    (Real.exp_pos _).ne' (by positivity), Real.log_pow, Real.log_exp,
    Real.log_div (by norm_num) he.ne']
  norm_num
  constructor <;> linarith [Real.log_nonpos he.le hu, Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<4)]

/-- The trace budget, the two time units and the endpoint correction. -/
theorem loss_budget {r h b dt V T : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hh : h ≤ r^3/10^8)
    (hb' : b ≤ r^4/10^8) (hd : dt ≤ r^4/10^8)
    (hv : 0 ≤ V) (hv' : V ≤ 5) (ht : 0 ≤ T) (ht' : T ≤ 2) :
    10^5 * (h/r^3*V + (b+dt)/r^4*(V+T) + b/r^2) ≤ 1 := by
  have h₁ : h/r^3 ≤ 1/10^8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₂ : (b+dt)/r^4 ≤ 2/10^8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₃ : b/r^2 ≤ 1/10^8 := (div_le_iff₀ (by positivity)).mpr (by
    linarith [pow_le_pow_of_le_one hr.le hu (by decide : 2 ≤ 4)])
  linarith [mul_le_mul_of_nonneg_right h₁ hv, mul_le_mul_of_nonneg_right h₂
    (add_nonneg hv ht)]


/-- A paid step cannot overshoot the discrepancy test. In particular no
realized jump is needed to test the next bracket. -/
theorem stopped_error {k N : ℕ} {Y err : ℕ → Ω → ℝ} {r b : ℝ} (x : Ω)
    (h₀ : err 0 x ≤ b) :
    err (halt (blocked k Y err r b) x N) x ≤ b := by
  have h := (at_halt (blocked k Y err r b) x N).1
  generalize halt (blocked k Y err r b) x N = i at h ⊢
  cases i with
  | zero => exact h₀
  | succ i => exact le_of_not_gt (fun he => h i (by omega) (Or.inr he))

/-- Deterministic trace and endpoint accounting, valid on failed paths too. -/
theorem paid_ticks {N k : ℕ} {Y err : ℕ → Ω → ℝ} (x : Ω)
    {r b h dt endpoint : ℝ} (T V : ℕ → ℝ)
    (hr : 0 < r) (hu : r ≤ 1) (hh : h ≤ r^3/10^8)
    (hb' : b ≤ r^4/10^8) (hd : dt ≤ r^4/10^8)
    (h₀ : err 0 x ≤ b) (t₀ : T 0 = 0) (v₀ : V 0 = 0)
    (ht : ∀ i ≤ N, 0 ≤ T i ∧ T i ≤ 2)
    (hv : ∀ i ≤ N, 0 ≤ V i ∧ V i ≤ 2*T i + 2*err i x)
    (last : endpoint ≤ 10^5*(b/r^2)) :
    let stop := blocked k Y err r b
    endpoint + ∑ j ∈ Finset.range N, (if live stop (j+1) x then
      10^5*(h/r^3*(V (j+1)-V j) + (b+dt)/r^4*((V (j+1)-V j)+(T (j+1)-T j))) else 0) ≤ 1 := by
  intro stop
  let f := fun j => 10^5*(h/r^3*V j + (b+dt)/r^4*(V j+T j))
  have he := stopped_sum stop x f N
  simp only [f, v₀, t₀, add_zero, mul_zero, sub_zero] at he
  let m := halt stop x N
  have hm : m ≤ N := halt_le _ _ _
  have h₁ := stopped_error (N:=N) (k:=k) (Y:=Y) (r:=r) x h₀
  have h₂ := ht m hm
  have h₃ := hv m hm
  have h₄ : b ≤ 1/2 := by linarith [pow_le_one₀ hr.le hu (n:=4)]
  have h₅ : V m ≤ 5 := by
    change err m x ≤ b at h₁
    linarith
  have h₆ := loss_budget hr hu hh hb' hd h₃.1 h₅ h₂.1 h₂.2
  apply le_trans _ h₆
  rw [mul_add, add_comm endpoint]
  apply add_le_add _ last
  apply le_of_eq
  apply Eq.trans _ he
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring


/-- The whole finite disk comparison from a corrected jet on each live
step and tested martingale moments. No derivative of a stopped path is taken. -/
theorem heat_test [Fintype Ω] (p : Ω → ℝ) (past : ℕ → Ω → Ω → Prop)
    (Y err V lin sqJump : ℕ → Ω → ℝ) (H E raw Q : ℕ → Ω → ι → ℝ)
    (t : ℕ → ℝ) (N k : ℕ) (start ε r b jump dt : ℝ)
    (hp : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : ε ≤ start) (hu : start ≤ 2)
    (radius : r = exp (-24)*ε^5)
    (hj : jump ≤ r^3/10^8) (hb : b ≤ r^4/10^8) (hd : dt ≤ r^4/10^8)
    (ht : ∀ i ≤ N, 0 ≤ t i ∧ t i ≤ 2) (tk : ∀ i ≤ N, k ≤ i → start ≤ t i)
    (t0 : t 0 = 0) (y0 : ∀ x, Y 0 x = 0) (zero : ∀ x, E 0 x = 0)
    (startErr : ∀ x, err 0 x ≤ b) (v₀ : ∀ x, V 0 x = 0)
    (traceBound : ∀ x i, i ≤ N → 0 ≤ V i x ∧ V i x ≤ 2*t i + 2*err i x)
    (corr : ∀ x i, i ≤ N → err i x ≤ b → H i x ⬝ᵥ E i x ≤ 10^5*(b/r^2))
    (pre : ∀ j < N, ∀ x y, past j x y → ∀ i ≤ j,
      Y i x = Y i y ∧ err (i+1) x = err (i+1) y)
    (cent : Centered p past (fun j x => lin j x + H j x ⬝ᵥ (raw j x-Q j x) +
      10^5*(jump/r^3+(b+dt)/r^4)*(sqJump j x - (V (j+1) x - V j x))) N)
    (jets : ∀ j < N, ∀ x, live (blocked k Y err r b) (j+1) x →
      let a := 10^5*(jump/r^3+(b+dt)/r^4)*sqJump j x
      let c := 10^5*((b+dt)/r^4)*(t (j+1)-t j)
      ∃ f g h time slope : ℝ → ℝ,
      (∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (g u) u) ∧
      (∀ u ∈ Icc (0:ℝ) 1, HasDerivAt g (h u) u) ∧
      (∀ u ∈ Ioo (0:ℝ) 1, h u ≤ 2*(H j x ⬝ᵥ raw j x) + 2*a) ∧
      ContinuousOn time (Icc 0 1) ∧
      (∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt time (slope u) u) ∧
      (∀ u ∈ Ioo (0:ℝ) 1, slope u ≤ c - H j x ⬝ᵥ Q j x +
        H j x ⬝ᵥ (E (j+1) x-E j x)) ∧
      time 0 = potential (t j) (Y j x) start r-H j x ⬝ᵥ E (j+1) x ∧
      time 1 = f 0 ∧
      f 1 = potential (t (j+1)) (Y (j+1) x) start r-H (j+1) x ⬝ᵥ E (j+1) x ∧
      g 0 = lin j x)
    (bad : ∑ x, p x * flag (¬ ∀ i ≤ N, err i x ≤ b) ≤ 1/64) :
    ∑ x, p x * flag (∃ i ≤ N, k ≤ i ∧ Y i x ≤ r^2) ≤ 1/8 := by
  have hrad := radius_choice he he'
  rw [← radius] at hrad
  obtain ⟨hr,hr',gap,ratio⟩ := hrad
  let cost := fun j x => 10^5*(jump/r^3*(V (j+1) x-V j x) +
    (b+dt)/r^4*((V (j+1) x-V j x)+(t (j+1)-t j)))
  refine disk_test p past Y err cost _ H E t N k start ε r b hp mass he hs hu hr hr'
    (fun i hi => (ht i hi).2) tk t0 y0 zero pre cent ?_ ?_ bad gap ratio
  · intro j hj x hx
    obtain ⟨f,g,h,time,slope,df,dg,space,hc,hder,pde,h₁,h₂,h₃,h₄⟩ := jets j hj x hx
    have hstep := heat_step df dg space hc hder pde h₁ h₂ h₃ h₄
    dsimp only [cost]
    linarith only [hstep]
  · intro x
    exact paid_ticks (N:=N) (k:=k) (Y:=Y) (err:=err) x (r:=r) (b:=b) (h:=jump)
      (dt:=dt) t (fun i => V i x) hr hr' hj hb hd (startErr x) t0 (v₀ x) ht
      (traceBound x) (corr x _ (halt_le _ _ _) (stopped_error x (startErr x)))

/-- log-costs, each with the same additive allowance for fixed coefficients.
p is the failure tolerance. count is log P₀, not P₀. -/
theorem recipe {L G box α eps rad jump br e p ρ t d J base F count : ℝ}
    (hl : 0 ≤ L) (hg : 0 ≤ G)
    (hb : box ≤ 13/2*L+G) (ha : α ≤ 14*L+box+G)
    (heps : eps ≤ 2*(α+13*L)+G) (hr : rad ≤ 5*eps+G)
    (hj : jump ≤ 3*rad+G) (hbr : br ≤ 4*rad+G)
    (he : e ≤ max (4*L) (4*L+br)+G)
    (hp : p ≤ 9*L+G)
    (hρ : ρ ≤ 2*L+max 0 (max jump (max rad (br/2)))+G)
    (ht : t ≤ max (8*L) (max (11*L+rad) (max (13*L+br) (α+9*L)))+G)
    (hd : d ≤ max 0 (max (2*(p+e+36*L)) (max (p+e+36*L) (max t (9*L))))+G)
    (hJ : J ≤ 12*L+e+G)
    (hn : base ≤ J+max 0 (max br (max eps (max (2*α) (4*L))))+G)
    (hf : F ≤ max 0 (max ((4*L+max p (max (8*L) (max (9*L) d)))/2)
      (max (4*L+t) (4*L)))+G)
    (hc : count ≤ max 0 d + 4*L + 2*max 0 ρ + G) :
    count ≤ 4796*L + 500*G ∧ F ≤ 1391*L+500*G ∧
    base ≤ 2696*L+500*G ∧ J ≤ 1356*L+500*G := by
  have h₁ : eps ≤ 67*L+5*G := by linarith
  have h₂ : rad ≤ 335*L+26*G := by linarith
  have h₃ : br ≤ 1340*L+105*G := by linarith
  have h₄ : e ≤ 1344*L+106*G := by
    apply he.trans; rw [← le_sub_iff_add_le]; apply max_le <;> linarith
  have h₅ : ρ ≤ 1007*L+80*G := by
    apply hρ.trans; rw [← le_sub_iff_add_le, ← le_sub_iff_add_le']
    repeat' first | apply max_le | linarith
  have h₆ : t ≤ 1353*L+106*G := by
    apply ht.trans; rw [← le_sub_iff_add_le]
    repeat' first | apply max_le | linarith
  have h₇ : d ≤ 2778*L+215*G := by
    apply hd.trans; rw [← le_sub_iff_add_le]
    repeat' first | apply max_le | linarith
  have h₈ : J ≤ 1356*L+107*G := by linarith
  refine ⟨hc.trans ?_,hf.trans ?_,hn.trans ?_,by linarith⟩
  · linarith [max_le (by positivity : 0 ≤ 2778*L+215*G) h₇,
      max_le (by positivity : 0 ≤ 1007*L+80*G) h₅]
  · have hz : max p (max (8*L) (max (9*L) d)) ≤ 2778*L+215*G := by
      repeat' first | apply max_le | linarith
    rw [← le_sub_iff_add_le]
    repeat' first | apply max_le | linarith
  · rw [← le_sub_iff_add_le, ← le_sub_iff_add_le']
    repeat' first | apply max_le | linarith

def power : ℕ := 5000

/-- Collapse the scale list, allowing the geometric loss at the last jump cutoff. -/
theorem scale {A C F base ratio S : ℝ} {P : ℕ}
    (ha : 1 ≤ A) (hc : 1 ≤ C)
    (hf : 0 < F) (hn : 0 < base) (hb : 0 < ratio) (hs : 0 < S)
    (hf' : log F ≤ C*A^204) (hn' : log base ≤ C*A^204)
    (hb' : log ratio ≤ C*A^204) (hp : (P:ℝ) ≤ C*A^4796)
    (major : S ≤ F*(base*ratio^P)) :
    S ≤ exp (3*C^2*A^power) := by
  have hp' := one_le_pow₀ ha (n := 4796)
  have c : 0 < C := by linarith
  have a : 0 < A := by linarith
  have hx : 1 ≤ C*A^4796 := one_le_mul_of_one_le_of_one_le hc hp'
  rw [← Real.log_le_iff_le_exp hs]
  apply (Real.log_le_log hs major).trans
  rw [Real.log_mul hf.ne' (by positivity), Real.log_mul hn.ne' (by positivity), Real.log_pow]
  calc
    _ ≤ C*A^204+(C*A^204+C*A^4796*(C*A^204)) := by
      exact add_le_add hf' (add_le_add hn' ((mul_le_mul_of_nonneg_left hb'
        (Nat.cast_nonneg P)).trans (mul_le_mul_of_nonneg_right hp (by positivity))))
    _ ≤ 3*(C*A^4796)*(C*A^204) := by
      linarith [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ C*A^204)]
    _ = _ := by
      rw [show power = 4796+204 from rfl, pow_add]
      ring

theorem invert {K s N : ℝ} (hk : 1 ≤ K) (hs : 0 < s)
    (hlarge : exp K ≤ s)
    (exclude : ∀ A : ℝ, 1 ≤ A → exp (K * A ^ power) ≤ s → A*s^3 < N) :
    (log s / K) ^ ((power : ℝ)⁻¹) * s^3 < N := by
  let u := log s / K
  have hp : 0 < K := by linarith
  have hl := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at hl
  have hu : 1 ≤ u := (one_le_div hp).mpr hl
  have hpow : power ≠ 0 := by decide
  have hA := Real.one_le_rpow hu (show 0 ≤ (power : ℝ)⁻¹ by positivity)
  apply exclude _ hA
  rw [Real.rpow_inv_natCast_pow (by linarith : 0 ≤ u) hpow]
  unfold u
  rw [mul_div_cancel₀ _ hp.ne', Real.exp_log hs]


theorem envelope {A G : ℝ} (ha : 1 ≤ A) (hg : 0 ≤ G) :
    let C := 10000+1000*G+exp (500*G)
    (∀ x, x ≤ 4796*log A+500*G → exp x ≤ C*A^4796) ∧
    (∀ x, x ≤ 2696*log A+500*G → x ≤ C*A^204) := by
  dsimp only
  have h : 0 < A := by linarith
  constructor
  · intro x hx
    rw [show (4796:ℝ) = ((4796:ℕ):ℝ) by norm_num] at hx
    apply (Real.exp_le_exp.mpr hx).trans
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log h,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro x hx
    have h₁ : A ≤ A^204 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 204)
    have he := mul_nonneg (Real.exp_pos (500*G)).le (by positivity : 0 ≤ A^204)
    linarith [Real.log_le_sub_one_of_pos h, mul_le_mul_of_nonneg_left
       (one_le_pow₀ ha (n:=204)) hg]


/-- Remove the moving denominator in (F7) before counting powers.
z is the fixed minimum, y the minimum before freezing the last jump. -/
theorem cutoff {n z c d x : ℝ} (hn : 1 ≤ n) (hz : 0 < z) (hzc : z ≤ c)
    (hzd : z ≤ d/16) (hx : 1+x^2 ≤ 2*n) :
    z/n ≤ min c (d/(8*(1+x^2))) := by
  have hp : 0 < n := by linarith
  apply le_min
  · exact (div_le_self hz.le hn).trans hzc
  · rw [div_le_div_iff₀ hp (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hx hz.le
    have h₂ := mul_le_mul_of_nonneg_right (show 16*z ≤ d by linarith) hp.le
    linarith

theorem formula_seven {geo n C z y t bd F : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ C)
    (hz : 0 < z) (hy : z/n ≤ y) (_ht : 0 < t) (hf : 0 ≤ F)
    (hg : geo ≤ F) (hr : √(C/z) ≤ F) (hx : 2*C/t ≤ F) (hd : bd ≤ F) :
    max geo (max (√(C*n/y)) (max (2*C*√n/t) bd)) ≤ F*n := by
  have hp : 0 < n := by linarith
  have hfy : F ≤ F*n := le_mul_of_one_le_right hf hn
  refine max_le (hg.trans hfy) (max_le ?_ (max_le ?_ (hd.trans hfy)))
  · have hy' : 0 < y := (by positivity : 0 < z/n).trans_le hy
    apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
      (mul_nonneg hc hp.le) (by positivity) hy)).trans
    rw [show C*n/(z/n) = C/z*n^2 by field_simp; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hp.le]
    exact mul_le_mul_of_nonneg_right hr hp.le
  · rw [mul_div_right_comm]
    exact mul_le_mul hx ((Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩)) (Real.sqrt_nonneg _) hf

/-- Exclusion at a finite threshold and the four factor bounds are hypotheses. -/
theorem rate {C s N : ℝ} (hc : 1 ≤ C) (hs : 0 < s)
    (large : exp (3*C^2) ≤ s)
    (witness : ∀ A : ℝ, 1 ≤ A → ∃ (F base ratio S : ℝ) (P : ℕ),
      0 < F ∧ 0 < base ∧ 0 < ratio ∧ 0 < S ∧
      log F ≤ C*A^204 ∧ log base ≤ C*A^204 ∧ log ratio ≤ C*A^204 ∧
      (P:ℝ) ≤ C*A^4796 ∧ S ≤ F*(base*ratio^P) ∧ (S ≤ s → A*s^3 < N)) :
    (log s / (3*C^2)) ^ ((power : ℝ)⁻¹) * s^3 < N := by
  apply invert (by nlinarith) hs large
  intro A ha h
  obtain ⟨F,base,ratio,S,P,hf,hn,hb,hS,hf',hn',hb',hp,maj,excl⟩ := witness A ha
  exact excl ((scale ha hc hf hn hb hS hf' hn' hb' hp maj).trans h)


/-- The numerical last step from the output of recipe with a shared allowance G. -/
def fixedK (G : ℝ) := 3*(10000+1000*G+exp (500*G))^2

lemma fixedK_ge {G : ℝ} (hg : 0 ≤ G) : 1 ≤ fixedK G := by
  have h : 1 ≤ 10000+1000*G+exp (500*G) := by linarith [exp_pos (500*G)]
  unfold fixedK; nlinarith

/-- The four logarithmic estimates have to hold for the same G. -/
theorem single_log_fixed {G s N : ℝ} (hg : 0 ≤ G) (hs : 0 < s)
    (inputs : ∀ A : ℝ, 1 ≤ A → ∃ (F base ratio S : ℝ) (P : ℕ),
      0 < F ∧ 0 < base ∧ 0 < ratio ∧ 0 < S ∧ 0 < P ∧
      log (P:ℝ) ≤ 4796*log A+500*G ∧ log F ≤ 1391*log A+500*G ∧
      log base ≤ 2696*log A+500*G ∧ log ratio ≤ 1356*log A+500*G ∧
      S ≤ F*(base*ratio^P) ∧ (S ≤ s → A*s^3 < N)) :
    exp (fixedK G) ≤ s →
      (log s / fixedK G) ^ ((power : ℝ)⁻¹) * s^3 < N := by
  let C := 10000+1000*G+exp (500*G)
  have hc : 1 ≤ C := by unfold C; linarith [Real.exp_pos (500*G)]
  intro large
  apply rate hc hs large
  intro A ha
  obtain ⟨F,base,ratio,S,P,hf,hn,hb,hS,hp,hp',hf',hn',hb',maj,excl⟩ := inputs A ha
  obtain ⟨count,factors⟩ := envelope ha hg
  have h := Real.log_nonneg ha
  have he := count _ hp'
  rw [Real.exp_log (by positivity : 0 < (P:ℝ))] at he
  exact ⟨F,base,ratio,S,P,hf,hn,hb,hS,factors _ (by linarith only [hf',h]),
    factors _ hn',factors _ (by linarith only [hb',h]),he,maj,excl⟩

theorem single_log {G s N : ℝ} (hg : 0 ≤ G) (hs : 0 < s)
    (inputs : ∀ A : ℝ, 1 ≤ A → ∃ (F base ratio S : ℝ) (P : ℕ),
      0 < F ∧ 0 < base ∧ 0 < ratio ∧ 0 < S ∧ 0 < P ∧
      log (P:ℝ) ≤ 4796*log A+500*G ∧ log F ≤ 1391*log A+500*G ∧
      log base ≤ 2696*log A+500*G ∧ log ratio ≤ 1356*log A+500*G ∧
      S ≤ F*(base*ratio^P) ∧ (S ≤ s → A*s^3 < N)) :
    ∃ K : ℝ, 1 ≤ K ∧ (exp K ≤ s →
      (log s / K) ^ ((power : ℝ)⁻¹) * s^3 < N) := by
  exact ⟨fixedK G,fixedK_ge hg,single_log_fixed hg hs inputs⟩

/-- Input costs for tolerances are upper bounds on logs of reciprocals.
The tolerance values in the moving minimum are kept in the original units.
The witness contradiction and parameter selection are written inputs. -/
def Seven (G A : ℝ) (exclude : ℝ → Prop) : Prop :=
  ∃ (box α eps rad jump br e p ρ t d F base ratio geo C c x bd tol tolD : ℝ) (P : ℕ),
      0 < F ∧ 0 < base ∧ 0 < ratio ∧ 0 < P ∧
      1 ≤ base*ratio^P ∧ 0 < geo ∧ 0 ≤ C ∧ 0 < min c (tolD/16) ∧
      1+x^2 ≤ 2*(base*ratio^P) ∧ 0 < tol ∧
      log (1/tol) = t ∧ log (1/tolD) = d ∧
      geo ≤ F ∧ √(C/min c (tolD/16)) ≤ F ∧ 2*C/tol ≤ F ∧ bd ≤ F ∧
      box ≤ 13/2*log A+G ∧
      α ≤ 14*log A+box+G ∧
      eps ≤ 2*(α+13*log A)+G ∧
      rad ≤ 5*eps+G ∧
      jump ≤ 3*rad+G ∧
      br ≤ 4*rad+G ∧
      e ≤ max (4*log A) (4*log A+br)+G ∧
      p ≤ 9*log A+G ∧
      ρ ≤ 2*log A+max 0 (max jump (max rad (br/2)))+G ∧
      t ≤ max (8*log A) (max (11*log A+rad) (max (13*log A+br) (α+9*log A)))+G ∧
      d ≤ max 0 (max (2*(p+e+36*log A)) (max (p+e+36*log A) (max t (9*log A))))+G ∧
      log ratio ≤ 12*log A+e+G ∧
      log base ≤ log ratio+max 0 (max br (max eps (max (2*α) (4*log A))))+G ∧
      log F ≤ max 0 (max ((4*log A+max p (max (8*log A) (max (9*log A) d)))/2)
      (max (4*log A+t) (4*log A)))+G ∧
      log (P:ℝ) ≤ max 0 d + 4*log A + 2*max 0 ρ + G ∧
      exclude (max geo (max (√(C*(base*ratio^P)/min c (tolD/(8*(1+x^2)))))
        (max (2*C*√(base*ratio^P)/tol) bd)))

/-- The allowance precedes both the horizon and the gate count. -/
theorem through_seven_fixed {G s N : ℝ} (hg : 0 ≤ G) (hs : 0 < s)
    (inputs : ∀ A : ℝ, 1 ≤ A → Seven G A (fun S => S ≤ s → A*s^3 < N)) :
    exp (fixedK G) ≤ s → (log s / fixedK G) ^ ((power : ℝ)⁻¹) * s^3 < N := by
  apply single_log_fixed hg hs
  intro A ha
  obtain ⟨box,α,eps,rad,jump,br,e,p,ρ,t,d,F,base,ratio,geo,C,c,x,bd,tol,tolD,P,
    hf,hn,hr,hp,hbase,hgeo,hc,hz,hx,ht,_htCost,_hdCost,hfg,hfr,hft,hfd,
    box',α',eps',rad',jump',br',e',p',ρ',t',d',J',base',F',count',exclude⟩ :=
    inputs A ha
  have bounds := recipe (Real.log_nonneg ha) hg box' α' eps' rad' jump' br' e' p'
    ρ' t' d' J' base' F' count'
  have hy := cutoff hbase hz (min_le_left _ _) (min_le_right _ _) hx
  have major := formula_seven hbase hc hz hy ht hf.le hfg hfr hft hfd
  exact ⟨F,base,ratio,_,P,hf,hn,hr,hgeo.trans_le (le_max_left _ _),hp,
    bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,major,exclude⟩

theorem through_seven {G s N : ℝ} (hg : 0 ≤ G) (hs : 0 < s)
    (inputs : ∀ A : ℝ, 1 ≤ A → Seven G A (fun S => S ≤ s → A*s^3 < N)) :
    ∃ K : ℝ, 1 ≤ K ∧ (exp K ≤ s →
      (log s / K) ^ ((power : ℝ)⁻¹) * s^3 < N) := by
  exact ⟨fixedK G,fixedK_ge hg,through_seven_fixed hg hs inputs⟩

end InterpolationHeat
