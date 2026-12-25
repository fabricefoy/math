import InterpolationTraceTest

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


def labelledMean (g : G) (b : Bool) (x : V → ℝ) :=
  ∑ i, A.kernel (some g) i * (if A.tag g (some i) = b then x (A.tip g i) else 0)

lemma branch_affine (g : G) (b : Bool) (x : V → ℝ)
    (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) (step : ∀ v, A.stepBound x c v)
    (site : ∀ e ∈ A.out g.val, A.bit e = b → x (A.head e) = 0) :
    A.labelledMean g b x ≤ A.bill c g := by
  let F := fun i v => if A.bit i = b then x v else 0
  have nn (v) := sum_nonneg (s := A.out v) (fun i _ => mul_nonneg (A.nonneg i) (hc i))
  let t := fun l : List E => if (l.head?.map A.bit).getD false = b then x (A.dest g.val l) else 0
  have e : A.labelledMean g b x = ∑ l ∈ A.book g, A.wt l*t l := by
    unfold labelledMean
    rw [← A.kernel_test g t]
    exact sum_congr rfl fun i _ => rfl
  rw [e]
  apply A.start_bound g c hc (fun _ => True) t F
  · intro i v
    by_cases h : A.bit i = b
    · simpa [F,h] using step v
    simpa [stepBound,F,h] using nn v
  · intro i hi w _
    simp only [t,F,List.head?_cons,Option.map_some,Option.getD_some,all_path]
    exact le_rfl
  refine le_trans (b:=0) ?_ (nn _)
  apply le_of_eq
  exact sum_eq_zero fun i hi => by
    by_cases h : A.bit i = b
    · simp [F,h,site i hi h]
    simp [F,h]

end Graph
end Excursion
