import InterpolationPrefixLoss

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

def outside (F : V → ℝ) (T : ℝ) (w : List A.Mark) :=
  ∃ e ∈ A.original w, T ≤ F (A.head e)

def stopAt (F : V → ℝ) (T : ℝ) (v : V) (l : List E) :=
  A.dest v (cutPath (fun p => F (A.dest v p) < T) l)

lemma stop_cases (F : V → ℝ) (T : ℝ) (v : V) (l : List E) :
    T ≤ F (A.stopAt F T v l) ∨
      (A.stopAt F T v l = A.dest v l ∧ ∀ e ∈ l, F (A.head e) < T) := by
  induction l generalizing v with
  | nil => exact Or.inr ⟨rfl,by simp⟩
  | cons i l ih =>
    by_cases hv : F v < T
    · have eq : A.stopAt F T v (i::l) = A.stopAt F T (A.head i) l := by
        unfold stopAt
        rw [cutPath,if_pos (show F (A.dest v []) < T from hv)]
        rfl
      rw [eq]
      by_cases hi : F (A.head i) < T
      · rcases ih (A.head i) with h|⟨h,t⟩
        · exact Or.inl h
        exact Or.inr ⟨h,by simpa using And.intro hi t⟩
      left
      cases l with
      | nil => exact le_of_not_gt hi
      | cons j l =>
        unfold stopAt
        rw [cutPath,if_neg (show ¬ F (A.dest (A.head i) []) < T from hi)]
        exact le_of_not_gt hi
    left
    unfold stopAt
    rw [cutPath,if_neg (show ¬ F (A.dest v []) < T from hv)]
    exact le_of_not_gt hv

/-- Test every original head of a mark, including the edge into a generator. -/
lemma box_word (F : V → ℝ) (T : ℝ) (hf : ∀ v, 0 ≤ F v)
    (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) (st : ∀ v, A.stepBound F c v)
    (n : ℕ) (v : Option G) :
    (A.words n v).E (fun w => if A.outside F T w then T else 0) ≤
      v.elim 0 (fun g => F g.val) + A.visit (A.costAt c) n v := by
  have pos := A.pay_pos c hc
  induction n generalizing v with
  | zero =>
    change (if A.outside F T [] then T else 0) ≤ _
    cases v <;> simp [outside,original,visit,hf]
  | succ n ih =>
    rw [draw_eq,visit]
    cases v with
    | none =>
      rw [Fintype.sum_option]
      have eq (w : List A.Mark) : A.outside F T (none::w) = A.outside F T w := by
        simp [outside,original,edges]
      simpa [kernel,advance,eq,costAt] using (ih none)
    | some g =>
      let go := fun p => F (A.dest g.val p) < T
      have step := A.test_bound g c hc go F st
      unfold cutMean at step
      rw [← A.kernel_test g (fun l => F (A.dest g.val (cutPath go l)))] at step
      rw [Option.elim_some,← add_assoc]
      refine le_trans ?_ (add_le_add step le_rfl)
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (A.kernel_pos _ _)
      change _ ≤ F (A.stopAt F T g.val (A.edges i)) + _
      rcases A.stop_cases F T g.val (A.edges i) with hit | ⟨e,all⟩
      · have le : (A.words n (A.advance (some g) i)).E
            (fun w => if A.outside F T (i::w) then T else 0) ≤ F (A.stopAt F T g.val (A.edges i)) := by
          rw [← (A.words n (A.advance (some g) i)).scalar (F _)]
          apply Avg.mono
          intro w
          split
          · exact hit
          exact hf _
        exact le.trans (le_add_of_nonneg_right (A.visit_pos _ pos _ _))
      have eq (w : List A.Mark) : A.outside F T (i::w) = A.outside F T w := by
        apply propext
        simp only [outside,original,List.flatMap_cons,List.mem_append]
        constructor
        · rintro ⟨a,ha,hh⟩
          exact ⟨a,ha.resolve_left (fun h => (not_le.mpr (all _ h)) hh),hh⟩
        rintro ⟨a,ha,hh⟩
        exact ⟨a,Or.inr ha,hh⟩
      simp only [eq,e]
      refine (ih _).trans (add_le_add ?_ le_rfl)
      rw [advance]
      split
      · exact le_rfl
      exact hf _

theorem box_loss (n : ℕ) (F : G → V → ℝ) (T : ℝ) (ht : 0 < T)
    (hz : ∀ g, F g g.val = 0) (hf : ∀ g v, 0 ≤ F g v)
    (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) (st : ∀ g v, A.stepBound (F g) c v)
    (hd : A.dominated) :
    (A.law n).mass (A.eitherWord (fun g => A.outside (F g) T)) ≤
      2*((n:ℝ)*A.initial (A.costAt c)/T) := by
  apply (A.either_bound n _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [A.agrees,le_div_iff₀ ht,← Avg.mulR]
  refine le_trans ?_ (A.initial_visits n _ rfl (A.pay_pos _ hc) hd)
  apply A.launch.mono
  intro g
  change (A.words n (some g)).E (fun w => chance (A.outside (F g) T w)*T) ≤ _
  simpa only [chance,ite_mul,one_mul,zero_mul,Option.elim_some,hz,zero_add] using
    A.box_word (F g) T (hf g) c hc (st g) n (some g)

end Excursion.Graph
