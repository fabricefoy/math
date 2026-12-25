import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import InterpolationGainFlow

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

def mix (t l r : ℝ) := (1-t)*l + t*r
def arc (t : ℝ) (J : ℝ → ℝ) := mix t (J 0) (J 1) - J t

lemma lip_unit (f d : ℝ → ℝ) (h : ∀ z, HasDerivAt f (d z) z)
    (hd : ∀ z, |d z| ≤ 1) (x y : ℝ) : |f x-f y| ≤ |x-y| := by
  have one (a b : ℝ) (hab : a < b) : |f b-f a| ≤ |b-a| := by
    obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope f d hab
      (fun z _ => (h z).continuousAt.continuousWithinAt) (fun z _ => h z)
    rw [← div_le_one₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne')), ← abs_div, ← hc]
    exact hd _
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm, abs_sub_comm x]; exact one _ _ h
  · simp [h]
  exact one _ _ h

lemma sin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| :=
  lip_unit Real.sin Real.cos Real.hasDerivAt_sin Real.abs_cos_le_one x y

lemma arc_bound {t C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (J d : ℝ → ℝ)
    (hd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt J (d x) x)
    (hl : ∀ x ∈ Set.Icc (0:ℝ) 1, |d x-d t| ≤ C*|x-t|) :
    |arc t J| ≤ (1-t)*t*C/2 := by
  have cap (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
      |J a-J t-(a-t)*d t| ≤ C*(a-t)^2/2 := by
    apply abs_le.mpr
    have aux (e : ℝ) (he : |e| ≤ 1) :
        e*(J a-J t-(a-t)*d t) ≤ C*(a-t)^2/2 := by
      let f := fun x => C*(x-t)^2/2-e*(J x-J t-(x-t)*d t)
      have hder (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
          HasDerivAt f (C*(x-t)-e*(d x-d t)) x := by
        have hw := (hasDerivAt_id' x).sub_const t
        convert (((hw.pow 2).const_mul C).div_const 2).sub
          (((hd x hx).sub_const (J t) |>.sub (hw.mul_const (d t))).const_mul e) using 1
        ring
      have diff (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
          |e*(d x-d t)| ≤ C*|x-t| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hl x hx)
      have H : f t ≤ f a := by
        rcases le_total t a with h|h
        · have sub : Set.Icc t a ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc ht ha.2
          apply monotoneOn_of_deriv_nonneg (convex_Icc t a)
            (fun x hx => (hder x (sub hx)).continuousAt.continuousWithinAt)
            (fun x hx => (hder x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
            _ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
          intro x hx
          have hx' := interior_subset hx
          rw [(hder x (sub hx')).deriv]
          have hh := (abs_le.mp (diff x (sub hx'))).2
          rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)] at hh
          exact sub_nonneg.mpr hh
        · have sub : Set.Icc a t ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc ha.1 ht'
          apply antitoneOn_of_deriv_nonpos (convex_Icc a t)
            (fun x hx => (hder x (sub hx)).continuousAt.continuousWithinAt)
            (fun x hx => (hder x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
            _ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
          intro x hx
          have hx' := interior_subset hx
          rw [(hder x (sub hx')).deriv]
          have hh := (abs_le.mp (diff x (sub hx'))).1
          rw [abs_of_nonpos (sub_nonpos.mpr hx'.2)] at hh
          linarith
      simp only [f, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_zero, zero_div, zero_sub] at H
      linarith
    constructor
    · linarith [aux (-1) (by norm_num)]
    · linarith [aux 1 (by norm_num)]
  have x := mul_le_mul_of_nonneg_left (cap 0 ⟨le_rfl,zero_le_one⟩) (sub_nonneg.mpr ht')
  have y := mul_le_mul_of_nonneg_left (cap 1 ⟨zero_le_one,le_rfl⟩) ht
  conv at x => lhs; arg 1; rw [← abs_of_nonneg (sub_nonneg.mpr ht')]
  rw [← abs_mul] at x
  conv at y => lhs; arg 1; rw [← abs_of_nonneg ht]
  rw [← abs_mul] at y
  unfold arc mix
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp x).1,(abs_le.mp y).1],
    by linarith [(abs_le.mp x).2,(abs_le.mp y).2]⟩)

end Program
end Excursion
