import InterpolationTraceSuper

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


def cutMean (g : G) (go : List E → Prop) (f : V → ℝ) :=
  ∑ l ∈ A.book g, A.wt l * f (A.dest g.val (cutPath go l))

def costAt (c : E → ℝ) (x : Option G) := x.elim 0 (A.bill c)
def price (c : E → ℝ) (v : V) := ∑ i ∈ A.out v, A.flow i*c i

lemma test_bound (g : G) (c : E → ℝ) (hc : ∀ i, 0 ≤ c i)
    (go : List E → Prop) (F : V → ℝ) (step : ∀ v, A.stepBound F c v) :
    A.cutMean g go F ≤ F g.val + A.bill c g := by
  by_cases h : go []
  · have b := A.end_bound g c hc go h F step
    simp only [mul_sub,sum_sub_distrib,← sum_mul,A.complete,one_mul] at b
    exact (sub_le_iff_le_add'.mp b)
  have eq (l : List E) : cutPath go l = [] := by cases l <;> simp [cutPath,h]
  unfold cutMean
  simp only [eq,show A.dest g.val [] = g.val from rfl,← sum_mul,A.complete,one_mul]
  exact le_add_of_nonneg_right (sum_nonneg fun l _ => mul_nonneg (A.weight_nonneg _)
    (List.sum_nonneg (by intro z hz; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz; exact hc _)))

lemma integral_mark (g : G) (test : List E → ℝ) :
    ∑ i, A.kernel (some g) i * test (A.edges i) = ∑ l ∈ A.book g, A.wt l*test l :=
  A.kernel_test g test

lemma delta_test (g : G) (f : V → ℝ) (F : A.Mark → ℝ)
    (eqn : ∀ i, A.edges i ∈ A.book g → F i = f (A.tip g i)) :
    (∑ i, A.kernel (some g) i*F i) = ∑ l ∈ A.book g, A.wt l*f (A.dest g.val l) := by
  rw [← A.kernel_test g (fun l => f (A.dest g.val l))]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : A.edges i ∈ A.book g
  · rw [eqn i h]; rfl
  cases i with
  | none => simp [kernel]
  | some i => simp [kernel,edges] at h ⊢; simp [h]

lemma all_path (l : List E) : cutPath (fun _ => True) l = l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cutPath,ih]

lemma book_lim (g : G) (F : V → ℝ) (f : A.Mark → ℝ) (c : E → ℝ)
    (hf : ∀ i, A.edges i ∈ A.book g → f i = F (A.tip g i))
    (hc : ∀ i, 0 ≤ c i) (st : ∀ v, A.stepBound F c v) :
    (∑ i, A.kernel (some g) i*f i) ≤ F g.val+A.bill c g := by
  rw [A.delta_test g F f hf]
  simpa only [cutMean,all_path] using A.test_bound g c hc (fun _ => True) F st

lemma pay_pos (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) (v) : 0 ≤ A.costAt c v := by
  cases v with
  | none => exact le_rfl
  | some g =>
    exact sum_nonneg fun l _ => mul_nonneg (A.weight_nonneg _)
      (List.sum_nonneg (by intro z hz; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz; exact hc _))

variable [Fintype V]
theorem launch_charge (hi : ∀ v, A.incoming v ≤ A.load v) (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) :
    A.totalLoad * A.initial (A.costAt c) ≤ ∑ e, A.flow e*c e := by
  rw [initial,mul_sum]
  apply le_trans _ (A.fee_bound hi c hc)
  exact le_of_eq (sum_congr rfl fun g _ => by
    rw [← mul_assoc,mul_div_cancel₀ _ A.positive.ne']; rfl)

end Graph
end Excursion
