import Mathlib

open Set

namespace KKM.SprayContentShearBounds

noncomputable section

def largeValue (a : ℝ) (p : ℝ → ℝ) (t : ℝ) := t^2 * p (a + 1/t)
def largeFirst (a : ℝ) (p p₁ : ℝ → ℝ) (t : ℝ) :=
  2*t*p (a+1/t) - p₁ (a+1/t)
def largeSecond (a : ℝ) (p p₁ p₂ : ℝ → ℝ) (t : ℝ) :=
  2*p (a+1/t) - (2/t)*p₁ (a+1/t) + (1/t^2)*p₂ (a+1/t)

def smallValue (a : ℝ) (q : ℝ → ℝ) (t : ℝ) := (1+a*t)^2 * q (t/(1+a*t))
def smallFirst (a : ℝ) (q q₁ : ℝ → ℝ) (t : ℝ) :=
  2*a*(1+a*t)*q (t/(1+a*t)) + q₁ (t/(1+a*t))
def smallSecond (a : ℝ) (q q₁ q₂ : ℝ → ℝ) (t : ℝ) :=
  2*a^2*q (t/(1+a*t)) + (2*a/(1+a*t))*q₁ (t/(1+a*t)) +
    (1/(1+a*t)^2)*q₂ (t/(1+a*t))

theorem large_derivatives {a t : ℝ} (ht : t ≠ 0) {p p₁ p₂ : ℝ → ℝ}
    (hp : ∀ x, HasDerivAt p (p₁ x) x) (hp₁ : ∀ x, HasDerivAt p₁ (p₂ x) x) :
    HasDerivAt (largeValue a p) (largeFirst a p p₁ t) t ∧
    HasDerivAt (largeFirst a p p₁) (largeSecond a p p₁ p₂ t) t := by
  have h : HasDerivAt (fun x : ℝ => a+1/x) (-1/t^2) t := by
    simpa [neg_div] using ((hasDerivAt_const t a).add
      ((hasDerivAt_const t 1).div (hasDerivAt_id t) ht))
  constructor
  · have H := ((hasDerivAt_id t).pow 2).mul ((hp _).comp t h)
    convert H using 1 <;> dsimp [largeValue, largeFirst] at *
    field_simp
    <;> ring
  · have H := ((((hasDerivAt_id t).const_mul 2).mul ((hp _).comp t h)).sub
      ((hp₁ _).comp t h))
    convert H using 1 <;> dsimp [largeFirst, largeSecond] at *
    field_simp
    <;> ring

theorem small_derivatives {a t : ℝ} (ht : 1+a*t ≠ 0) {q q₁ q₂ : ℝ → ℝ}
    (hq : ∀ x, HasDerivAt q (q₁ x) x) (hq₁ : ∀ x, HasDerivAt q₁ (q₂ x) x) :
    HasDerivAt (smallValue a q) (smallFirst a q q₁ t) t ∧
    HasDerivAt (smallFirst a q q₁) (smallSecond a q q₁ q₂ t) t := by
  have hd : HasDerivAt (fun x : ℝ => 1+a*x) a t := by
    simpa using (hasDerivAt_const t 1).add ((hasDerivAt_id t).const_mul a)
  have h : HasDerivAt (fun x : ℝ => x/(1+a*x)) (1/(1+a*t)^2) t := by
    convert (hasDerivAt_id t).div hd ht using 1 <;> dsimp
    field_simp
    <;> ring
  constructor
  · have H := (hd.pow 2).mul ((hq _).comp t h)
    convert H using 1 <;> dsimp [smallValue, smallFirst] at *
    field_simp [ht]
    <;> ring
    <;> exact Or.inl True.intro

  · have H := (((hd.const_mul (2*a)).mul ((hq _).comp t h)).add
      ((hq₁ _).comp t h))
    convert H using 1 <;> dsimp [smallFirst, smallSecond] at *
    field_simp [ht]
    <;> ring

/-- A common estimate for a three-term jet formula. -/
private theorem lin3 {x y z a b c L δ : ℝ} (hL : 0 ≤ L)
    (hx : |x| ≤ δ) (hy : |y| ≤ δ) (hz : |z| ≤ δ)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) :
    |a*x+b*y+c*z| ≤ 3*L*δ := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans hx
  have h₁ : |a*x| ≤ L*δ := by rw [abs_mul]; exact mul_le_mul ha hx (abs_nonneg _) hL
  have h₂ : |b*y| ≤ L*δ := by rw [abs_mul]; exact mul_le_mul hb hy (abs_nonneg _) hL
  have h₃ : |c*z| ≤ L*δ := by rw [abs_mul]; exact mul_le_mul hc hz (abs_nonneg _) hL
  calc
    _ ≤ |a*x| + |b*y| + |c*z| := (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := by linarith

/-- Uniform jet estimate in the nonzero-slope piece. D bounds the slope
and its reciprocal. -/
theorem large_bounds {a t D δ : ℝ} (hD : 1 ≤ D) (ht : |t| ≤ D)
    (hti : |1/t| ≤ D) {p p₁ p₂ : ℝ → ℝ}
    (hp : |p (a+1/t)| ≤ δ) (hp₁ : |p₁ (a+1/t)| ≤ δ)
    (hp₂ : |p₂ (a+1/t)| ≤ δ) :
    |largeValue a p t| ≤ 12*D^2*δ ∧ |largeFirst a p p₁ t| ≤ 12*D^2*δ ∧
    |largeSecond a p p₁ p₂ t| ≤ 12*D^2*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hp
  have hL : 0 ≤ 4*D^2 := by positivity
  have h2 : |(2:ℝ)| ≤ 4*D^2 := by norm_num; nlinarith
  have ht2 : |t^2| ≤ 4*D^2 := by rw [abs_pow]; nlinarith [abs_nonneg t]
  have ht' : |2*t| ≤ 4*D^2 := by rw [abs_mul]; norm_num; nlinarith [abs_nonneg t]
  have hi' : |2/t| ≤ 4*D^2 := by
    rw [show (2:ℝ)/t = 2*(1/t) by ring, abs_mul]
    norm_num
    simp only [one_div] at *
    nlinarith [abs_nonneg (t⁻¹)]
  have hi2 : |1/t^2| ≤ 4*D^2 := by
    rw [show (1:ℝ)/t^2 = (1/t)^2 by ring, abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg (1/t)) hti 2]
  have hneg : |(-1:ℝ)| ≤ 4*D^2 := by norm_num; nlinarith
  have hzero : |(0:ℝ)| ≤ 4*D^2 := by simpa using hL
  have hOne : |(1:ℝ)| ≤ 4*D^2 := by norm_num; nlinarith
  have hbound {x y z b c d : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) (hz : |z| ≤ δ)
      (hb : |b| ≤ 4*D^2) (hc : |c| ≤ 4*D^2) (hd : |d| ≤ 4*D^2) :
      |b*x+c*y+d*z| ≤ 12*D^2*δ := by
    convert lin3 hL hx hy hz hb hc hd using 1 <;> ring
  have hneg' : |-(2/t)| ≤ 4*D^2 := by simpa only [abs_neg] using hi'
  exact ⟨by simpa [largeValue] using hbound hp hp₁ hp₂ ht2 hzero hzero,
    by simpa [largeFirst, sub_eq_add_neg] using
      hbound hp hp₁ hp₂ ht' hneg hzero,
    by simpa [largeSecond] using hbound hp hp₁ hp₂ h2 hneg' hi2⟩
    <;> simp_all

/-- The reciprocal piece is controlled by bounds for the shear and the
denominator and its inverse. -/
theorem small_bounds {a t D δ : ℝ} (hD : 1 ≤ D) (ha : |a| ≤ D)
    (hd : |1+a*t| ≤ D) (hdi : |1/(1+a*t)| ≤ D)
    {q q₁ q₂ : ℝ → ℝ}
    (hq : |q (t/(1+a*t))| ≤ δ) (hq₁ : |q₁ (t/(1+a*t))| ≤ δ)
    (hq₂ : |q₂ (t/(1+a*t))| ≤ δ) :
    |smallValue a q t| ≤ 12*D^2*δ ∧ |smallFirst a q q₁ t| ≤ 12*D^2*δ ∧
      |smallSecond a q q₁ q₂ t| ≤ 12*D^2*δ := by
  have hL : 0 ≤ 4*D^2 := by positivity
  have hbound {x y z b c d : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) (hz : |z| ≤ δ)
      (hb : |b| ≤ 4*D^2) (hc : |c| ≤ 4*D^2) (hd : |d| ≤ 4*D^2) :
      |b*x+c*y+d*z| ≤ 12*D^2*δ := by
    convert lin3 hL hx hy hz hb hc hd using 1 <;> ring
  have hzero : |(0:ℝ)| ≤ 4*D^2 := by simpa using hL
  have hone : |(1:ℝ)| ≤ 4*D^2 := by norm_num; nlinarith
  have hsq : |(1+a*t)^2| ≤ 4*D^2 := by rw [abs_pow]; nlinarith [abs_nonneg (1+a*t)]
  have ha2 : |2*a^2| ≤ 4*D^2 := by
    rw [abs_mul, abs_pow]
    norm_num
    nlinarith [sq_abs a, abs_nonneg a]
  have hprod {x y : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D) : |2*x*y| ≤ 4*D^2 := by
    rw [abs_mul, abs_mul]
    norm_num
    have := mul_le_mul hx hy (abs_nonneg _) (by linarith : 0 ≤ D)
    nlinarith
  have hi2 : |1/(1+a*t)^2| ≤ 4*D^2 := by
    rw [show (1:ℝ)/(1+a*t)^2 = (1/(1+a*t))^2 by rw [div_pow, one_pow], abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg (1/(1+a*t))) hdi 2]
  have hp : |2*a/(1+a*t)| ≤ 4*D^2 := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hprod ha hdi
  exact ⟨by simpa [smallValue] using hbound hq hq₁ hq₂ hsq hzero hzero,
    by simpa [smallFirst] using
      hbound hq hq₁ hq₂ (hprod ha hd) hone hzero,
    by simpa [smallSecond] using hbound hq hq₁ hq₂ ha2 hp hi2⟩

/-- The two formulas agree with the same sheared homogeneous profile on
their respective domains. -/
theorem shear_value_large {P : ℝ × ℝ → ℝ}
    (hh : ∀ (s : ℝ) (v : ℝ × ℝ), P (s • v) = s^2 * P v)
    (a t : ℝ) (ht : t ≠ 0) :
    P (t,1+a*t) = largeValue a (fun x => P (1,x)) t := by
  have h : (t,1+a*t) = t • ((1,a+1/t) : ℝ × ℝ) := by
    ext <;> dsimp <;> field_simp <;> ring
  rw [h, hh]
  rfl

theorem shear_value_small {P : ℝ × ℝ → ℝ}
    (hh : ∀ (s : ℝ) (v : ℝ × ℝ), P (s • v) = s^2 * P v)
    (a t : ℝ) (ht : 1+a*t ≠ 0) :
    P (t,1+a*t) = smallValue a (fun x => P (x,1)) t := by
  have h : (t,1+a*t) = (1+a*t) • ((t/(1+a*t),1) : ℝ × ℝ) := by
    ext <;> dsimp <;> field_simp <;> ring
  rw [h, hh]
  rfl

/-- Fixed compact pieces with bounded reciprocal denominators. -/
theorem shear_pieces (a M : ℝ) (hM : 0 ≤ M) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ |a| ≤ D ∧
      ∀ t : ℝ, |t| ≤ M → |t| ≤ D ∧
        ((c ≤ |t| ∧ t ≠ 0 ∧ |1/t| ≤ D) ∨
         (|t| ≤ 2*c ∧ 1+a*t ≠ 0 ∧ |1+a*t| ≤ D ∧ |1/(1+a*t)| ≤ D)) := by
  let c := 1/(4*(1+|a|))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : 2 * |a| * c ≤ 1/2 := by
    calc
      _ = (2*|a|)/(4*(1+|a|)) := by dsimp [c]; ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0 < 4*(1+|a|))).2
        linarith [abs_nonneg a]
  let D := 2+M+|a|+1/c+|a| *M
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [abs_nonneg a, div_pos (by norm_num : (0:ℝ)<1) hc, mul_nonneg (abs_nonneg a) hM]
  have hDc : 1/c ≤ D := by dsimp [D]; nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) hM]
  have hDa : |a| ≤ D := by dsimp [D]; nlinarith [div_pos (by norm_num : (0:ℝ)<1) hc, mul_nonneg (abs_nonneg a) hM]
  have hDm : 1+|a| *M ≤ D := by dsimp [D]; nlinarith [abs_nonneg a, div_pos (by norm_num : (0:ℝ)<1) hc]
  have hDM : M ≤ D := by dsimp [D]; nlinarith [abs_nonneg a, div_pos (by norm_num : (0:ℝ)<1) hc, mul_nonneg (abs_nonneg a) hM]
  have hD2 : 2 ≤ D := by dsimp [D]; nlinarith [abs_nonneg a, div_pos (by norm_num : (0:ℝ)<1) hc, mul_nonneg (abs_nonneg a) hM]
  refine ⟨c,D,hc,hD,hDa,?_⟩
  intro t ht
  refine ⟨ht.trans hDM,?_⟩
  by_cases hct : c ≤ |t|
  · have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at hct; linarith
    left
    refine ⟨hct,ht0,?_⟩
    rw [abs_div, abs_one]
    exact (one_div_le_one_div_of_le hc hct).trans hDc
  · right
    have ht' : |t| ≤ 2*c := by linarith
    have hat : |a*t| ≤ 1/2 := by
      rw [abs_mul]
      calc
        _ ≤ |a| * (2*c) := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
        _ ≤ _ := by linarith
    have hd : 1/2 ≤ |1+a*t| := by
      have := (abs_le.mp hat).1
      exact (by linarith : 1/2 ≤ 1+a*t) |>.trans (le_abs_self _)
    have hd0 : 1+a*t ≠ 0 := by intro h; rw [h,abs_zero] at hd; linarith
    refine ⟨ht',hd0,?_,?_⟩
    · calc
        _ ≤ 1 + |a| *|t| := by simpa [abs_mul] using abs_add_le (1:ℝ) (a*t)
        _ ≤ D := (by nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg a)] : 1+|a| *|t| ≤ D)
    · rw [abs_div, abs_one]
      apply le_trans _ hD2
      apply (div_le_iff₀ (by positivity : 0 < |1+a*t|)).2
      linarith

/-- Uniform control of the sheared reciprocal profile, using the large
  and small formulas on overlapping pieces. The raw jet radius is fixed
  before the error size is chosen. -/
theorem shear_jet_bounds (a M : ℝ) (hM : 0 ≤ M) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ (p p₁ p₂ q q₁ q₂ : ℝ → ℝ) (δ : ℝ),
      (∀ z, |z| ≤ 2*D^2 → |p z| ≤ δ ∧ |p₁ z| ≤ δ ∧ |p₂ z| ≤ δ ∧
        |q z| ≤ δ ∧ |q₁ z| ≤ δ ∧ |q₂ z| ≤ δ) →
      ∀ t, |t| ≤ M →
        |p (t+a)| ≤ 12*D^2*δ ∧ |p₁ (t+a)| ≤ 12*D^2*δ ∧ |p₂ (t+a)| ≤ 12*D^2*δ ∧
        ((c ≤ |t| ∧ t ≠ 0 ∧
          |largeValue a p t| ≤ 12*D^2*δ ∧ |largeFirst a p p₁ t| ≤ 12*D^2*δ ∧
          |largeSecond a p p₁ p₂ t| ≤ 12*D^2*δ) ∨
         (|t| ≤ 2*c ∧ 1+a*t ≠ 0 ∧
          |smallValue a q t| ≤ 12*D^2*δ ∧ |smallFirst a q q₁ t| ≤ 12*D^2*δ ∧
          |smallSecond a q q₁ q₂ t| ≤ 12*D^2*δ)) := by
  obtain ⟨c,D,hc,hD,ha,ht⟩ := shear_pieces a M hM
  refine ⟨c,D,hc,hD,?_⟩
  intro p p₁ p₂ q q₁ q₂ δ hraw t htM
  obtain ⟨htD,hpieces⟩ := ht t htM
  have hD0 : 0 ≤ D := by linarith
  have hlarge : 2*D ≤ 2*D^2 := by nlinarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hraw 0 (by simp; positivity)).1
  have hfac : δ ≤ 12*D^2*δ := by
    have : 1 ≤ 12*D^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hδ]
  have hpa := hraw (t+a) ((abs_add_le _ _).trans ((add_le_add htD ha).trans
    (by linarith : D+D ≤ 2*D^2)))
  refine ⟨hpa.1.trans hfac,hpa.2.1.trans hfac,hpa.2.2.1.trans hfac,?_⟩
  rcases hpieces with ⟨hct,ht0,hti⟩ | ⟨htc,hd0,hd,hdi⟩
  · left
    have hp := hraw (a+1/t) ((abs_add_le _ _).trans
      ((add_le_add ha hti).trans (by linarith : D+D ≤ 2*D^2)))
    exact ⟨hct,ht0,large_bounds hD htD hti hp.1 hp.2.1 hp.2.2.1⟩
  · right
    have hq : |t/(1+a*t)| ≤ 2*D^2 := by
      rw [div_eq_mul_one_div, abs_mul]
      have := mul_le_mul htD hdi (abs_nonneg _) hD0
      nlinarith
    have hq' := hraw _ hq
    exact ⟨htc,hd0,small_bounds hD ha hd hdi hq'.2.2.2.1
      hq'.2.2.2.2.1 hq'.2.2.2.2.2⟩

#print axioms shear_jet_bounds

#print axioms shear_pieces
#print axioms shear_value_large
#print axioms shear_value_small
#print axioms small_bounds
#print axioms large_bounds
#print axioms large_derivatives
#print axioms large_bounds
#print axioms large_derivatives
#print axioms small_derivatives

end
end KKM.SprayContentShearBounds
