import InterpolationOwnerPath

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

def resume (G : Finset V) (v : V) : Option G := if h : v ∈ G then some ⟨v,h⟩ else none

/-- Finish the current excursion, then draw the remaining complete marks. -/
def rest (n : ℕ) (v : V) (p l : List E) :=
  (A.words n (resume G (A.dest v l))).E fun w => chance (p <+: l ++ A.original w)

def bag (n : ℕ) (v : V) (p : List E) (s : Finset (List E)) :=
  ∑ l ∈ s, A.wt l * A.rest n v p l

lemma bag_step (n : ℕ) (v : V) (e : E) (p : List E) (f : V → Finset (List E))
    (he : A.tail e = v) :
    A.bag n v (e::p) (A.extendPaths v f) =
      A.flow e / A.load (A.tail e) * A.bag n (A.head e) p (f (A.head e)) := by
  rw [bag,A.split_sum,sum_eq_single_of_mem e (show e ∈ A.out v from mem_filter.mpr ⟨mem_univ _,he⟩)]
  · simp [bag,rest,A.factor,List.cons_prefix_cons,dest,mul_sum,mul_assoc]
  intro i _ hi
  simp [rest,chance,List.cons_prefix_cons,Ne.symm hi,Avg.scalar]

lemma book_cylinder (n : ℕ) (g : G) (p : List E) :
    (A.words (n+1) (some g)).E (fun w => chance (p <+: A.original w)) =
    A.bag n g.val p (A.book g) := by
  rw [draw_eq,bag,← A.kernel_test g (A.rest n g.val p)]
  refine sum_congr rfl fun i _ => ?_
  by_cases m : A.edges i ∈ A.book g
  · have eq : A.advance (some g) i = resume G (A.dest g.val (A.edges i)) := by
      simp [advance,tip,m,resume]
    rw [eq]
    rfl
  have zero : A.kernel (some g) i = 0 := by
    cases i with
    | none => rfl
    | some i => exact if_neg m
  rw [zero,zero_mul,zero_mul]

def exactPrefix (n : ℕ) := ∀ (g : G) (p : List E) (z : V),
    EdgePath A.tail A.head g.val p z → A.departures p ≤ n →
    (A.words n (some g)).E (fun w => chance (p <+: A.original w)) = A.wt p

lemma onward_cylinder (n : ℕ) (ih : A.exactPrefix n) (d : ℕ) (v : V)
    (cap : A.stop ≤ A.rank v + d) (p : List E) (z : V)
    (path : EdgePath A.tail A.head v p z) (enough : A.departures p ≤ n) :
    A.bag n v p (A.onward d v) = A.wt p := by
  induction d generalizing v p with
  | zero => have := A.capRank v; omega
  | succ d rec =>
    cases p with
    | nil =>
      simp only [bag,rest,List.nil_prefix,chance,if_true,Avg.scalar,mul_one,A.mass_onward]
      rfl
    | cons e p =>
      rw [onward]
      split
      · rename_i h
        have sel := h.resolve_right (not_not.mpr ⟨e,path.1⟩)
        rw [bag,sum_singleton,rest,show A.dest v [] = v from rfl,resume,dif_pos sel,
          show A.wt [] = 1 from rfl,one_mul]
        exact ih ⟨v,sel⟩ _ z path enough
      rename_i h
      have no : v ∉ G := fun hv => h (.inl hv)
      have step := A.later e
      rw [path.1] at step
      simp only [departures,List.countP_cons,decide_eq_true_eq,path.1,if_neg no,add_zero] at enough
      rw [A.bag_step _ _ _ _ _ path.1,rec _ (by omega) p path.2 enough,A.factor]

/-- A cut may lie strictly inside the last excursion. Its unobserved part
has total conditional mass one, even when several labelled continuations exist. -/
theorem word_cylinder (n : ℕ) : A.exactPrefix n := by
  induction n with
  | zero =>
    intro g p z path enough
    cases p with
    | nil => simp [words,Avg.unit,chance,wt,pathWeight]
    | cons e p => simp [departures,List.countP_cons,path.1,g.property] at enough
  | succ n ih =>
    intro g p z path enough
    cases p with
    | nil => simp [chance,Avg.scalar,wt,pathWeight]
    | cons e p =>
      simp only [departures,List.countP_cons,decide_eq_true_eq,path.1,if_pos g.property,
        Nat.add_le_add_iff_right] at enough
      rw [book_cylinder,book,A.bag_step _ _ _ _ _ path.1,
        A.onward_cylinder n ih _ _ (by omega) p z path.2 enough,A.factor]

end Excursion.Graph
