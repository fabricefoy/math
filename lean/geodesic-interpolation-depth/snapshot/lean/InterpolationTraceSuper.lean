import InterpolationTraceCharge

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
namespace Graph
variable (A : Graph G E)


def stepBound (F : V → ℝ) (c : E → ℝ) (v : V) :=
  ∑ i ∈ A.out v, A.flow i * (F (A.head i)-F v) ≤ ∑ i ∈ A.out v, A.flow i*c i

lemma recur_bound (F : V → ℝ) (c : E → ℝ) (hc : ∀ i, 0 ≤ c i)
    (step : ∀ v, A.stepBound F c v) (v : V) (d : ℕ) (hd : A.stop ≤ A.rank v+d)
    (go : List E → Prop) (T : List E → ℝ)
    (lim : ∀ l ∈ A.onward d v, T l ≤ F (A.dest v (cutPath go l))) :
    ∑ l ∈ A.onward d v, A.wt l*T l ≤ F v + A.pay c v := by
  induction d generalizing v go T with
  | zero => have := A.capRank v; omega
  | succ d ih =>
    by_cases hh : A.halt v ∨ ¬go []
    · have he (l) (hl : l ∈ A.onward (d+1) v) : T l ≤ F v := by
        apply (lim _ hl).trans
        rcases hh with h|h
        · rw [onward,if_pos h] at hl
          obtain rfl := mem_singleton.mp hl
          exact le_rfl
        cases l <;> simp [cutPath,h,dest]
      apply le_trans _ (le_add_of_nonneg_right (A.pay_nn c hc v))
      conv_rhs => rw [← one_mul (F v),← A.mass_onward v (d+1),sum_mul]
      exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (he l hl) (A.weight_nonneg _)
    push_neg at hh
    obtain ⟨hh,go0⟩ := hh
    rw [onward,if_neg hh] at lim ⊢
    rw [split_sum]
    apply le_of_mul_le_mul_left _ (A.pos v)
    rw [mul_sum,mul_add,A.pay_eq,if_neg hh]
    have ho := A.outgoing v (by by_contra hn; exact hh (.inr hn))
    change ∑ i ∈ A.out v, A.flow i = _ at ho
    apply le_trans (b := ∑ i ∈ A.out v, A.flow i*(F (A.head i)+A.pay c (A.head i)))
    · refine sum_le_sum fun i hi => ?_
      have he := (mem_filter.mp hi).2
      simp only [factor,he,mul_assoc,← mul_sum]
      rw [← mul_assoc,mul_div_cancel₀ _ (A.pos v).ne']
      apply mul_le_mul_of_nonneg_left _ (A.nonneg _)
      have hj := A.later i
      rw [he] at hj
      refine ih _ (by omega) (fun l => go (i::l)) (fun l => T (i::l)) ?_
      intro l hl
      have h := lim _ (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨l,hl,rfl⟩⟩)
      rw [cutPath,if_pos go0] at h
      exact h
    have h := step v
    simp only [stepBound,mul_sub,sum_sub_distrib,← sum_mul,ho] at h
    simp only [send,mul_add,sum_add_distrib]
    linarith only [h]

lemma start_bound (g : G) (c : E → ℝ) (hc : ∀ i, 0 ≤ c i)
    (go : List E → Prop) (T : List E → ℝ) (F : E → V → ℝ)
    (step : ∀ i v, A.stepBound (F i) c v)
    (lim : ∀ i ∈ A.out g.val, ∀ w ∈ A.onward A.stop (A.head i),
      T (i::w) ≤ F i (A.dest (A.head i) (cutPath (fun l => go (i::l)) w)))
    (ini : ∑ i ∈ A.out g.val, A.flow i*F i (A.head i) ≤ ∑ i ∈ A.out g.val, A.flow i*c i) :
    (∑ l ∈ A.book g, A.wt l*T l) ≤ A.bill c g := by
  apply le_of_mul_le_mul_left _ (A.pos g.val)
  rw [bill,book,split_sum,mul_sum,A.split_cost c g.val]
  apply le_trans (b := ∑ i ∈ A.out g.val, A.flow i*(F i (A.head i)+A.pay c (A.head i)))
  · refine sum_le_sum fun i hi => ?_
    have he := (mem_filter.mp hi).2
    simp only [factor,he,mul_assoc,← mul_sum]
    rw [← mul_assoc,mul_div_cancel₀ _ (A.pos g.val).ne']
    exact mul_le_mul_of_nonneg_left (A.recur_bound _ c hc (step i) _ _ (by omega)
      (fun l => go (i::l)) (fun l => T (i::l)) (lim i hi)) (A.nonneg _)
  simp only [send,mul_add,sum_add_distrib]
  exact add_le_add ini le_rfl

lemma end_bound (g : G) (c : E → ℝ) (hc : ∀ i, 0 ≤ c i)
    (go : List E → Prop) (go0 : go []) (F : V → ℝ) (step : ∀ v, A.stepBound F c v) :
    (∑ l ∈ A.book g, A.wt l*(F (A.dest g.val (cutPath go l))-F g.val)) ≤ A.bill c g := by
  apply A.start_bound g c hc go _ (fun _ v => F v-F g.val)
  · intro i v
    simpa only [stepBound,sub_sub_sub_cancel_right] using step v
  · intro i _ w _
    rw [cutPath,if_pos go0]
    exact le_rfl
  exact step _

end Graph
end Excursion
