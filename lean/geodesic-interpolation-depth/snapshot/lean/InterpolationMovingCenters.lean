
import InterpolationSignedMidpoints

open scoped BigOperators unitInterval

open private blend targetWeight_nonneg from InterpolationGateBudget

namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

/-- A uniform damped estimate may be tested with a different observable at
every cut. Only the total loss of active mass enters the bound. -/
theorem changing_test_sum {G : Type*} (B : ℕ → G → ℝ) (test : ℕ → G)
    (loss : ℕ → ℝ) (n : ℕ) {q M E : ℝ}
    (hq : |q| < 1) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hloss : ∀ j, 0 ≤ loss j) (htotal : ∑ j ∈ Finset.range n, loss j ≤ 1)
    (hstart : ∀ g, |B 0 g| ≤ M)
    (hstep : ∀ j g, |B (j+1) g - q*B j g| ≤ E+M*loss j) :
    (1-|q|) * ∑ j ∈ Finset.range n, |B j (test j)| ≤ 2*M+(n : ℝ)*E := by
  let b : ℕ → ℝ := Nat.rec M (fun j z => |q| * z + E + M*loss j)
  have hbs (j : ℕ) : b (j+1) = |q| *  b j + E + M*loss j := rfl
  have hb (j) : 0 ≤ b j := by
    induction j with
    | zero => exact hM
    | succ j ih =>
      rw [hbs]
      exact add_nonneg (add_nonneg (mul_nonneg (abs_nonneg q) ih) hE) (mul_nonneg hM (hloss j))
  have hmajor (j) (g) : |B j g| ≤ b j := by
    induction j with
    | zero => exact hstart g
    | succ j ih =>
      calc
        _ = |(B (j+1) g - q*B j g) + q*B j g| := by ring_nf
        _ ≤ |B (j+1) g - q*B j g| + |q| * |B j g| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ b (j+1) := by
          have H := mul_le_mul_of_nonneg_left ih (abs_nonneg q)
          rw [hbs]
          linarith only [H,hstep j g]
  have ht (k : ℕ) : (1-|q|)*(∑ j ∈ Finset.range k, b j) =
      M-b k+(k : ℝ)*E+M*(∑ j ∈ Finset.range k, loss j) := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      rw [hbs]
      ring
  calc
    _ ≤ (1-|q|)*(∑ j ∈ Finset.range n, b j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hmajor j (test j)) (by linarith)
    _ ≤ _ := by
      rw [ht]
      linarith only [hb n, mul_le_mul_of_nonneg_left htotal hM]

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem phase_step_error (step : A → JoinInstruction A)
    (w w' lost : A → ℝ) (x x' ξ ξ' : A → ℝ) (g : ℝ → ℝ) {η T M L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i)
    (hlost : ∀ i, 0 ≤ lost i) (hmass : ∑ i, w i ≤ 1)
    (hsplit : ∀ i, w i ≠ 0 → (step i).fraction.val = 1/2 ∧
      x' (step i).left = x i - T ∧ x' (step i).right = x i + T ∧
      ξ' (step i).left = ξ i - η ∧ ξ' (step i).right = ξ i + η)
    (hpull : ∀ i, w' i + lost i = JoinInstruction.pull step w i)
    (hg : ∀ z, |g z| ≤ M) (hLip : ∀ z z', |g z-g z'| ≤ L*|z-z'|) :
    |(∑ i, w' i*(Real.cos (ξ' i)*g (x' i))) -
        Real.cos η*(∑ i, w i*(Real.cos (ξ i)*g (x i)))| ≤ L*T+M*(∑ i, lost i) := by
  let U i := Real.cos (ξ' i)*g (x' i)
  let P i := (1-(step i).fraction.val)*U (step i).left+(step i).fraction.val*U (step i).right
  have hcos (t : ℝ) : |Real.cos t| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩
  have hU (i) : |U i| ≤ M := by
    dsimp [U]
    rw [abs_mul]
    exact (mul_le_mul (hcos _) (hg _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hshift (z t : ℝ) (ht : |t| = T) (φ : ℝ) : |Real.cos φ*(g (z+t)-g z)| ≤ L*T := by
    rw [abs_mul]
    have H := hLip (z+t) z
    rw [add_sub_cancel_left, ht] at H
    exact (mul_le_mul (hcos _) H (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have he (i) : |w i*(P i-Real.cos η*(Real.cos (ξ i)*g (x i)))| ≤ w i*(L*T) := by
    by_cases hn : w i = 0
    · simp [hn]
    obtain ⟨hf,hxl,hxr,hξl,hξr⟩ := hsplit i hn
    have hadd : (Real.cos (ξ i-η)+Real.cos (ξ i+η))/2 = Real.cos η*Real.cos (ξ i) := by
      rw [Real.cos_add,Real.cos_sub]
      ring
    have hlocal : |P i-Real.cos η*(Real.cos (ξ i)*g (x i))| ≤ L*T := by
      dsimp [P,U]
      rw [hf,hxl,hxr,hξl,hξr]
      rw [show (1-(1:ℝ)/2)* (Real.cos (ξ i-η)*g (x i-T)) + (1:ℝ)/2*
          (Real.cos (ξ i+η)*g (x i+T)) - Real.cos η*(Real.cos (ξ i)*g (x i)) =
        (Real.cos (ξ i-η)*(g (x i-T)-g (x i)) +
          Real.cos (ξ i+η)*(g (x i+T)-g (x i)))/2 by
        linear_combination g (x i) * hadd]
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
      have H := abs_add_le (Real.cos (ξ i-η)*(g (x i-T)-g (x i)))
        (Real.cos (ξ i+η)*(g (x i+T)-g (x i)))
      have H₁ := hshift (x i) (-T) (by simp [abs_of_nonneg hT]) (ξ i-η)
      have H₂ := hshift (x i) T (abs_of_nonneg hT) (ξ i+η)
      simp only [← sub_eq_add_neg] at H₁
      linarith only [H,H₁,H₂]
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left hlocal (hw i)
  have htransport : (∑ i, w' i*U i)+(∑ i, lost i*U i) = ∑ i, w i*P i := by
    simp only [← Finset.sum_add_distrib, ← add_mul, hpull]
    exact JoinInstruction.sum_pull_mul step w U
  have hdiff : (∑ i, w' i*U i) - Real.cos η*(∑ i, w i*(Real.cos (ξ i)*g (x i))) =
    (∑ i, w i*(P i-Real.cos η*(Real.cos (ξ i)*g (x i)))) - (∑ i, lost i*U i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm, ← Finset.mul_sum]
    rw [show (∑ i, w i * (Real.cos η * (Real.cos (ξ i) * g (x i)))) =
      Real.cos η * (∑ i, w i * (Real.cos (ξ i) * g (x i))) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    linarith only [htransport]
  change |(∑ i, w' i*U i) - _| ≤ _
  rw [hdiff]
  calc
    _ ≤ |(∑ i, w i*(P i-Real.cos η*(Real.cos (ξ i)*g (x i))))| + |(∑ i, lost i*U i)| := abs_sub _ _
    _ ≤ L*T+M*(∑ i, lost i) := by
      apply add_le_add
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass (mul_nonneg hL hT)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_comm, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hlost i)]
          exact mul_le_mul_of_nonneg_left (hU i) (hlost i)


/-- Moving Lipschitz tests of the active phase distribution. A discarded
portion is charged only once, including when the stopping rule depends on a slot. -/
theorem moving_phase_sum_bound (step : ℕ → A → JoinInstruction A)
    (mass discard x phase : ℕ → A → ℝ) (g : ℕ → ℝ → ℝ) (n : ℕ)
    {η T M L : ℝ} (hη : |Real.cos η| < 1) (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hm : ∀ j i, 0 ≤ mass j i) (hd : ∀ j i, 0 ≤ discard j i)
    (hstart : ∑ i, mass 0 i ≤ 1)
    (hsplit : ∀ j i, mass j i ≠ 0 →
      (step j i).fraction.val = 1/2 ∧
      x (j+1) (step j i).left = x j i - T ∧ x (j+1) (step j i).right = x j i + T ∧
      phase (j+1) (step j i).left = phase j i - η ∧
      phase (j+1) (step j i).right = phase j i + η)
    (hpull : ∀ j i, mass (j+1) i + discard j i = JoinInstruction.pull (step j) (mass j) i)
    (hg : ∀ j z, |g j z| ≤ M) (hLip : ∀ j z z', |g j z-g j z'| ≤ L*|z-z'|) :
    (1-|Real.cos η|)*(∑ j ∈ Finset.range n, |∑ i, mass j i*(Real.cos (phase j i)*g j (x j i))|)
      ≤ 2*M+(n : ℝ)*L*T := by
  let loss j := ∑ i, discard j i
  have hgood (j) : 0 ≤ loss j := Finset.sum_nonneg fun i _ => hd j i
  have hcons (j) : (∑ i, mass (j+1) i)+loss j = ∑ i, mass j i := by
    dsimp [loss]
    rw [← Finset.sum_add_distrib]
    simp only [hpull, JoinInstruction.pull_total]
  have hmass (j) : ∑ i, mass j i ≤ 1 := by
    induction j with
    | zero => exact hstart
    | succ j ih => linarith only [hcons j,hgood j,ih]
  have hloss (k) : (∑ j ∈ Finset.range k, loss j) + ∑ i, mass k i = ∑ i, mass 0 i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [hcons k,ih]
  let G := {f : ℝ → ℝ // (∀ z, |f z| ≤ M) ∧ (∀ z z', |f z-f z'| ≤ L*|z-z'|)}
  let test j : G := ⟨g j, hg j, hLip j⟩
  let B (j : ℕ) (f : G) := ∑ i, mass j i*(Real.cos (phase j i)*f.1 (x j i))
  have hn : 0 ≤ ∑ i, mass n i := Finset.sum_nonneg fun i _ => hm n i
  have hl : ∑ j ∈ Finset.range n, loss j ≤ 1 := by linarith only [hloss n,hstart,hn]
  have hzero (f : G) : |B 0 f| ≤ M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, mass 0 i*M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (hm 0 i),abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
            (f.2.1 _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)) (hm 0 i)
      _ ≤ M := by rw [← Finset.sum_mul]; simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hstart hM
  have hone (j) (f : G) : |B (j+1) f-Real.cos η*B j f| ≤ L*T+M*loss j := by
    exact phase_step_error (step j) (mass j) (mass (j+1)) (discard j) (x j) (x (j+1))
      (phase j) (phase (j+1)) f.1 hT hL (hm j) (hd j) (hmass j) (hsplit j) (hpull j) f.2.1 f.2.2
  simpa only [B,test,mul_assoc] using
    changing_test_sum B test loss n hη hM (mul_nonneg hL hT) hgood hl hzero hone


/-- The residual mean square increment can be paid from the original scalar
defects when center defects are orthogonal to the within-column residuals. -/
theorem variance_about_orthogonal_center (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (out : A) (y c : ℕ → A → ℝ) {M r : ℝ}
    (hcap : ∀ j i, |y j i-c j i| ≤ M) (hin : ∀ i, |y 0 i-c 0 i| ≤ r)
    (horth : gateSum step n (targetWeight out) (fun j i w =>
      w*((y (j+1) i-c (j+1) i)*scalarDefect step c j i)) = 0) :
    let u j i := y j i-c j i
    gateSum step n (targetWeight out) (fun j i w =>
      w*(gateFraction step j i*scalarDifference step u j i ^ 2 + scalarDefect step u j i ^ 2)) +
        u n out ^ 2 ≤
        r^2 + 2*M*gateSum step n (targetWeight out) (fun j i w =>
          w*|scalarDefect step y j i|) := by
  let u j i := y j i-c j i
  let v j i := gateFraction step j i*scalarDifference step u j i ^ 2 + scalarDefect step u j i ^ 2
  let W j i := cutWeight step (j+1) (n-(j+1)) (targetWeight out) i
  change gateSum step n (targetWeight out) (fun j i w => w*v j i) + u n out ^ 2 ≤ _
  have hlocal (j i) :
      v j i - 2*u (j+1) i*scalarDefect step u j i + u (j+1) i ^ 2 ≤
        blend (step j i).fraction (u j (step j i).left ^ 2) (u j (step j i).right ^ 2) := by
    dsimp only [v,gateFraction,scalarDifference,scalarDefect,blend]
    ring_nf
    exact le_rfl
  have H := scalar_replay_budget step n out (fun j i => u j i ^ 2)
    (fun j i => v j i - 2*u (j+1) i*scalarDefect step u j i) (r^2)
    (fun i => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hin i) 2) hlocal
  have hdef (j i) : scalarDefect step u j i = scalarDefect step y j i - scalarDefect step c j i := by
    dsimp only [scalarDefect,u]
    ring
  have hf (j i w) : w*(v j i-2*u (j+1) i*scalarDefect step u j i) =
      w*v j i-2*(w*(u (j+1) i*scalarDefect step y j i))+
      2*(w*(u (j+1) i*scalarDefect step c j i)) := by rw [hdef]; ring
  dsimp only [gateSum] at horth H ⊢
  simp only [hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at H
  change (∑ j ∈ Finset.range n, ∑ i, W j i*(u (j+1) i*scalarDefect step c j i)) = 0 at horth
  have hb : (∑ j ∈ Finset.range n, ∑ i, W j i*(u (j+1) i*scalarDefect step y j i)) ≤
      M*(∑ j ∈ Finset.range n, ∑ i, W j i*|scalarDefect step y j i|) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    have hu : u (j+1) i*scalarDefect step y j i ≤ M*|scalarDefect step y j i| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hcap (j+1) i) (abs_nonneg _)))
    have hw := cutWeight_nonneg step (j+1) (n-(j+1)) (targetWeight_nonneg out) i
    calc
      _ ≤ W j i*(M*|scalarDefect step y j i|) := mul_le_mul_of_nonneg_left hu hw
      _ = _ := by ring
  rw [horth, mul_zero,add_zero] at H
  linarith only [H,hb]


omit [DecidableEq A] in
/-- A coefficient that depends only on the column pairs to zero with
residuals centered using the collected mass in that column. -/
theorem column_residual_orthogonality {K : Type} [Fintype K] [DecidableEq K]
    (col : A → K) (w u : A → ℝ) (d : K → ℝ)
    (hmean : ∀ k, d k ≠ 0 → (∑ i ∈ Finset.univ.filter (fun i => col i = k), w i*u i) = 0) :
    (∑ i, w i*(u i*d (col i))) = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ col]
  apply Finset.sum_eq_zero
  intro k _
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => col i = k), (w i*u i)*d k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2,mul_assoc]
    _ = 0 := by
      rw [← Finset.sum_mul]
      by_cases hk : d k = 0
      · rw [hk,mul_zero]
      · rw [hmean k hk,zero_mul]

/-- A phase-scale center profile is a control with slope `cos ξ`.
It produces a large signed term but has a nonzero midpoint defect. -/
theorem sinusoidal_center_control {η : ℝ} (hη : Real.sin η ≠ 0) (ξ : ℝ) :
    let profile t := Real.sin t/Real.sin η
    (profile (ξ+η)-profile (ξ-η))/2 = Real.cos ξ ∧
    profile ξ-(profile (ξ-η)+profile (ξ+η))/2 =
      (1-Real.cos η)*profile ξ := by
  dsimp only
  rw [Real.sin_add,Real.sin_sub]
  constructor <;> field_simp [hη] <;> ring

end KKM.InterpolationTreeClipping.Oracle.ReplayFlow
