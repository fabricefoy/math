import InterpolationTraceBox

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


abbrev Team := Pair G A.Mark
def coordEnd (g : G) (l : List A.Mark) := A.tailPos g.val (some g) l
def MoveAt (x : Option G) (v : V) := ∀ w, x=some w → v=w.val

lemma folded (w : List A.Mark) (v : V) (x : Option G) :
    (w.foldl (fun p i => (A.arrive p.2 i p.1, A.advance p.2 i)) (v,x)).2 =
    w.foldl A.advance x := by
  induction w generalizing v x with
  | nil => rfl
  | cons i t ih => exact ih _ _

lemma after_one (g : G) (l : List A.Mark) (i) :
    A.coordEnd g (l++[i]) = A.arrive (A.state g l) i (A.coordEnd g l) := by
  simp only [coordEnd,tailPos,state,List.foldl_append,List.foldl_cons,List.foldl_nil,folded]

lemma last_live (g : G) (l : List A.Mark) :
    ∀ u, A.state g l = some u → A.coordEnd g l = u.val := by
  induction l using List.reverseRecOn with
  | nil => intro u h; exact congrArg Subtype.val (Option.some.inj h)
  | append_singleton t i _ =>
    rw [after_one,show A.state g (t++[i]) = A.advance (A.state g t) i by simp [state]]
    cases A.state g t with
    | none => simp [advance]
    | some u =>
      intro w h
      simp only [advance] at h
      split at h
      · exact congrArg Subtype.val (Option.some.inj h)
      contradiction

lemma visit_mono (f : Option G → ℝ) (hn : ∀ v, 0 ≤ f v) (j : ℕ) (x) :
    A.visit f j x ≤ A.visit f (j+1) x := by
  induction j generalizing x with
  | zero => simp [visit,hn]
  | succ j ih =>
    rw [visit,Graph.visit]
    exact add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (A.kernel_pos _ _))

def active (x : A.Team) := A.state x.root x.left
def other (x : A.Team) := A.state x.root x.right
def leftPos (x : A.Team) := A.coordEnd x.root x.left
def rightPos (x : A.Team) := A.coordEnd x.root x.right
def sameGate (x : A.Team) := ∃ g, A.active x = some g ∧ A.other x = some g
def tickMass (x : A.Team) := if A.sameGate x then (1:ℝ) else 0
def earlyCount (n j : ℕ) :=
  ∑ k ∈ range j, (A.law n).mean k A.tickMass

def reserve (f : Option G → ℝ) (j : ℕ) (x : A.Team) :=
  A.visit f j (A.active x) + A.visit f j (A.other x)

lemma reserve_next (n : ℕ) (f : Option G → ℝ) (hn : ∀ v, 0 ≤ f v) (j : ℕ) (x : A.Team) :
    f (A.state x.root ((A.law n).front x)) + (A.law n).next x (A.reserve f j) ≤
      A.reserve f (j+1) x := by
  simp only [Law.next,Law.front,Law.push,reserve,active,other]
  by_cases hh : (A.law n).pick x
  · simp only [hh,if_true]
    simp only [law,state,List.foldl_append,List.foldl_cons,List.foldl_nil,
      mul_add,sum_add_distrib,← sum_mul,A.kernel_total,one_mul,←add_assoc]
    exact add_le_add le_rfl (A.visit_mono _ hn _ _)
  simp only [hh,Bool.false_eq_true,if_false]
  simp only [law,state,List.foldl_append,List.foldl_cons,List.foldl_nil,
    mul_add,sum_add_distrib,← sum_mul,A.kernel_total,one_mul]
  rw [add_left_comm]
  exact add_le_add (A.visit_mono _ hn _ _) le_rfl

end Graph
end Excursion
