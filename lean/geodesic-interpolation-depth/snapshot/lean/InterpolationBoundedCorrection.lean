import InterpolationReturnNonadditivity
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Factorial.Basic

open Function Set
open scoped BigOperators

namespace KKM.InterpolationBoundedCorrection

/-- Every map on a finite state space has a common period after at most
as many iterations as there are states. -/
theorem finite_state_iterate_period {S : Type*} [Fintype S] (f : S → S)
    (x : S) {n : ℕ} (hn : Fintype.card S ≤ n) :
    f^[n+(Fintype.card S).factorial] x = f^[n] x := by
  let m := Fintype.card S
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (m+1) => f^[i.val] x) (by simp [m])
  suffices haux : ∀ i j : Fin (m+1), i < j →
      f^[i.val] x = f^[j.val] x → f^[n+m.factorial] x = f^[n] x by
    rcases lt_or_gt_of_ne hab with h | h
    · exact haux a b h heq
    · exact haux b a h heq.symm
  intro i j hij heqij
  have hij' : i.val < j.val := hij
  have hj : j.val < m+1 := j.isLt
  have hm : m ≤ n := hn
  have hperiod : IsPeriodicPt f (j.val-i.val) (f^[i.val] x) := by
    change f^[j.val-i.val] (f^[i.val] x) = f^[i.val] x
    rw [← iterate_add_apply, show j.val-i.val+i.val = j.val by omega]
    exact heqij.symm
  have hfactor : IsPeriodicPt f m.factorial (f^[i.val] x) :=
    hperiod.trans_dvd (Nat.dvd_factorial (by omega) (by omega))
  change f^[m.factorial] (f^[i.val] x) = f^[i.val] x at hfactor
  calc
    _ = f^[n-i.val] (f^[m.factorial] (f^[i.val] x)) := by
      rw [← iterate_add_apply, ← iterate_add_apply]
      congr 1; omega
    _ = f^[n] x := by
      rw [hfactor, ← iterate_add_apply, show n-i.val+i.val = n by omega]

/-- On an uninterrupted cone with unique labels at stored values, the
state recorded along the left-then-right word is periodic in the bulk. -/
theorem cone_state_period {S : Type*} [Fintype S] (left right : S → S)
    (x : S) (n i : ℕ) (hi : Fintype.card S ≤ i)
    (hn : Fintype.card S + (i+(Fintype.card S).factorial) ≤ n) :
    right^[i+(Fintype.card S).factorial] (left^[n-(i+(Fintype.card S).factorial)] x) =
      right^[i] (left^[n-i] x) := by
  let Q := (Fintype.card S).factorial
  have hl : Fintype.card S ≤ n-(i+Q) := by dsimp [Q] at hn ⊢; omega
  have H := finite_state_iterate_period left x hl
  change left^[n-(i+Q)+Q] x = left^[n-(i+Q)] x at H
  rw [show n-(i+Q)+Q = n-i by omega] at H
  rw [← H]
  exact finite_state_iterate_period right _ hi

/-- A derivative whose slope is bounded above by `-k` yields a definite
difference between the transverse two-parent jumps of shifted columns. -/
theorem transverse_secant_gap (f df : ℝ → ℝ) {a b shift k : ℝ}
    (hab : a ≤ b)
    (hder : ∀ x ∈ Icc a b, HasDerivAt f (df x) x ∧
      HasDerivAt f (df (x+shift)) (x+shift))
    (hdec : ∀ x ∈ Icc a b, df (x+shift)-df x ≤ -k*shift) :
    (f b-f a)-(f (b+shift)-f (a+shift)) ≥ k*shift*(b-a) := by
  let g x := f (x+shift)-f x
  have hg (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt g (df (x+shift)-df x) x := by
    have H := (hder x hx).2.comp x ((hasDerivAt_id x).add_const shift)
    simpa [g, Function.comp_def] using H.sub (hder x hx).1
  have H := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := -k*shift) (fun x hx => by
      rw [(hg x (interior_subset hx)).deriv]
      exact hdec x (interior_subset hx))
    a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab
  dsimp [g] at H
  linarith only [H]

/-- Test two equal-length blocks carrying the same prescribed edge values.
The correction contributes only the four boundary values; a block of
phase-matched discrepancies cannot be removed by bounded corrections. -/
theorem matched_blocks_error (n : ℕ) (d₁ d₂ template p₁ p₂ : ℕ → ℝ)
    (gap M : ℝ) (hgap : ∀ i ∈ Finset.range n, gap ≤ d₁ i-d₂ i)
    (hp₁ : ∀ i, |p₁ i| ≤ M) (hp₂ : ∀ i, |p₂ i| ≤ M) :
    let r₁ i := d₁ i-template i-(p₁ (i+1)-p₁ i)
    let r₂ i := d₂ i-template i-(p₂ (i+1)-p₂ i)
    (n : ℝ)*gap-4*M ≤ ∑ i ∈ Finset.range n, (|r₁ i|+|r₂ i|) := by
  dsimp only
  let r₁ i := d₁ i-template i-(p₁ (i+1)-p₁ i)
  let r₂ i := d₂ i-template i-(p₂ (i+1)-p₂ i)
  have hpoint (i : ℕ) :
      d₁ i-d₂ i ≤ (|r₁ i|+|r₂ i|)+(p₁ (i+1)-p₁ i)-(p₂ (i+1)-p₂ i) := by
    dsimp [r₁,r₂]
    linarith only [le_abs_self (d₁ i-template i-(p₁ (i+1)-p₁ i)),
      neg_abs_le (d₂ i-template i-(p₂ (i+1)-p₂ i))]
  have H := Finset.sum_le_sum (s := Finset.range n) (fun i hi => (hgap i hi).trans (hpoint i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_range_sub,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at H
  have h₁ := Finset.sum_range_sub p₁ n
  have h₂ := Finset.sum_range_sub p₂ n
  rw [Finset.sum_sub_distrib] at h₁ h₂
  change _ ≤ ∑ i ∈ Finset.range n, (|r₁ i|+|r₂ i|)
  rw [Finset.sum_add_distrib]
  linarith only [H, h₁, h₂, (abs_le.mp (hp₁ n)).2, (abs_le.mp (hp₁ 0)).1,
    (abs_le.mp (hp₂ n)).1, (abs_le.mp (hp₂ 0)).2]

/-- A uniform lower bound on the two transported branch masses converts
the unweighted two-block price to an actual weighted error. -/
theorem weight_paired_error {w p t u v : ℝ} (hp : 0 ≤ p)
    (hL : p ≤ w*(1-t)) (hR : p ≤ w*t) :
    p*|v-u| ≤ w*((1-t)*|u|+t*|v|) := by
  calc
    _ ≤ p*(|v|+|u|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hp
    _ ≤ _ := by
      have H := add_le_add (mul_le_mul_of_nonneg_right hL (abs_nonneg u))
        (mul_le_mul_of_nonneg_right hR (abs_nonneg v))
      linarith only [H, show w*((1-t)*|u|+t*|v|) =
        w*(1-t)*|u|+w*t*|v| by ring,
        show p*(|v|+|u|) = p*|u|+p*|v| by ring]

/-- A one-step lower likelihood ratio with a bounded endpoint factor
telescopes along a whole word. -/
theorem word_likelihood_lower (p q : ℕ → ℝ) {c : ℝ} (n : ℕ)
    (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, c*q (i+1) ≤ p i*q i) :
    c^n*q n ≤ (∏ i ∈ Finset.range n, p i)*q 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Finset.prod_range_succ]
    calc
      _ = c^n*(c*q (n+1)) := by ring
      _ ≤ c^n*(p n*q n) := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hc _)
      _ = p n*(c^n*q n) := by ring
      _ ≤ p n*((∏ i ∈ Finset.range n, p i)*q 0) := mul_le_mul_of_nonneg_left ih (hp n)
      _ = _ := by ring

noncomputable def circleY (x : ℝ) : ℝ := Real.sqrt (1-x^2)

noncomputable def circleSlope (x : ℝ) : ℝ := -x/circleY x

private theorem circle_radical_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < 1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr hx.2) (by linarith only [hx.1] : 0 < 1+x)]

theorem circleY_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt circleY (circleSlope x) x := by
  have h : HasDerivAt (fun z : ℝ => 1-z^2) (-2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_sub (1 : ℝ) using 1
    simp [id]
  have hs := Real.sqrt_pos.mpr (circle_radical_pos hx)
  convert h.sqrt (circle_radical_pos hx).ne' using 1
  dsimp [circleSlope, circleY]
  field_simp
  ring

theorem circleSlope_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt circleSlope (-1/(circleY x)^3) x := by
  have hs : 0 < circleY x := Real.sqrt_pos.mpr (circle_radical_pos hx)
  have hsq : circleY x ^ 2 = 1-x^2 := Real.sq_sqrt (circle_radical_pos hx).le
  have H := (hasDerivAt_id x).neg.div (circleY_hasDerivAt hx) hs.ne'
  convert H using 1
  simp only [id_eq, circleSlope]
  field_simp
  linear_combination (circleY x)^3 * hsq

theorem circleSlope_decreases {l r : ℝ}
    (hl : l ∈ Ioo (-1 : ℝ) 1) (hr : r ∈ Ioo (-1 : ℝ) 1) (hlr : l ≤ r) :
    circleSlope r-circleSlope l ≤ -(r-l) := by
  have hIn (x : ℝ) (hx : x ∈ Icc l r) : x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨hl.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
  have h := (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (circleSlope_hasDerivAt (hIn x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (circleSlope_hasDerivAt (hIn x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (C := -1) ?_ l ⟨le_rfl,hlr⟩ r ⟨hlr,le_rfl⟩ hlr
  · simpa using h
  intro x hx
  have hx' := hIn x (interior_subset hx)
  rw [(circleSlope_hasDerivAt hx').deriv]
  have hpos : 0 < circleY x := Real.sqrt_pos.mpr (circle_radical_pos hx')
  have hle : circleY x ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have H := pow_le_pow_left₀ hpos.le hle 3
  apply (div_le_iff₀ (pow_pos hpos 3)).2
  simpa only [one_pow, neg_one_mul, neg_le_neg_iff] using H

/-- The lifted semicircle has the secant contrast used in the
phase-matched block test. -/
theorem circle_secant_gap {a b shift : ℝ} (hab : a ≤ b)
    (hs : 0 ≤ shift) (ha : -1 < a) (hb : b+shift < 1) :
    (circleY b-circleY a)-(circleY (b+shift)-circleY (a+shift)) ≥ shift*(b-a) := by
  have hi (x : ℝ) (hx : x ∈ Icc a b) :
      x ∈ Ioo (-1 : ℝ) 1 ∧ x+shift ∈ Ioo (-1 : ℝ) 1 := by
    exact ⟨⟨by linarith only [ha, hx.1], by linarith only [hb, hx.2, hs]⟩,
      ⟨by linarith only [ha, hx.1, hs], by linarith only [hb, hx.2]⟩⟩
  have H := transverse_secant_gap circleY circleSlope (k := 1) (shift := shift)
    hab (fun x hx => ⟨circleY_hasDerivAt (hi x hx).1, circleY_hasDerivAt (hi x hx).2⟩)
    (fun x hx => by
      have h := circleSlope_decreases (hi x hx).1 (hi x hx).2 (le_add_of_nonneg_right hs)
      linarith only [h])
  simpa only [one_mul] using H

end KKM.InterpolationBoundedCorrection
