import InterpolationPrefixProgram

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)


def departures (p : List E) := p.countP (fun e => decide (A.tail e ∈ G))
def arrivals (p : List E) := p.countP (fun e => decide (A.head e ∈ G))

lemma strict_edge (e : E) : A.tail e < A.head e :=
  (show StrictMono A.rank from fun _ _ h => A.timeOrder _ _ h).lt_iff_lt.mp (A.later e)

lemma path_counts {p : List E} {v w : V} (h : EdgePath A.tail A.head v p w) :
    A.departures p + (if w ∈ G then 1 else 0) =
    A.arrivals p + (if v ∈ G then 1 else 0) := by
  induction p generalizing v with
  | nil => rw [show v = w from h]; rfl
  | cons e p ih =>
    have step := ih h.2
    simp only [departures,arrivals,List.countP_cons,decide_eq_true_eq,h.1] at step ⊢
    omega

lemma path_length {p : List E} {v w : V} (h : EdgePath A.tail A.head v p w) :
    A.rank v + p.length ≤ A.rank w := by
  induction p generalizing v with
  | nil => rw [show v = w from h]; simp
  | cons e p ih =>
    have s := A.later e
    rw [h.1] at s
    have := ih h.2
    rw [List.length_cons]
    omega

lemma path_join {v w u : V} {l r : List E} (hl : EdgePath A.tail A.head v l w)
    (hr : EdgePath A.tail A.head w r u) : EdgePath A.tail A.head v (l++r) u := by
  induction l generalizing v with
  | nil => rw [show v=w from hl]; exact hr
  | cons e q ih => exact ⟨hl.1,ih hl.2⟩

lemma path_end {v w : V} {p : List E} (h : EdgePath A.tail A.head v p w) :
    A.dest v p = w := by
  induction p generalizing v with
  | nil => exact h
  | cons i t ih => exact ih h.2

lemma cut_tail {v w : V} (p : List E) (e : E) (t : List E)
    (h : EdgePath A.tail A.head v (p++e::t) w) : A.tail e = A.dest v p := by
  induction p generalizing v with
  | nil => exact h.1
  | cons i p ih => exact ih h.2

lemma one_departure (g : G) {p : List E} (h : p ∈ A.book g) : A.departures p = 1 := by
  obtain ⟨e,t,rfl,he,ht⟩ := (A.excursion g h).2.2.2
  have z : A.departures t = 0 := List.countP_eq_zero.mpr (by simpa using ht)
  simp [departures,List.countP_cons,he,g.property] at z ⊢
  exact z

lemma cons_live (g : G) (i : A.Mark) (w : List A.Mark) (h : A.state g (i::w) ≠ none) :
    A.edges i ∈ A.book g ∧ ∃ u : G, A.advance (some g) i = some u ∧
      A.tip g i = u.val ∧ A.state u w ≠ none := by
  have s := A.live_prefix g (show [i] <+: i::w from ⟨w,rfl⟩) h
  change A.advance (some g) i ≠ none at s
  change w.foldl A.advance (A.advance (some g) i) ≠ none at h
  rw [advance] at s h ⊢
  split at s
  · rename_i m
    rw [dif_pos m] at h ⊢
    exact ⟨m.1,_,rfl,rfl,h⟩
  exact (s rfl).elim

lemma kernel_book (g : G) (i : A.Mark) (h : A.edges i ∈ A.book g) :
    A.kernel (some g) i = A.wt (A.edges i) := by
  cases i with
  | none => obtain ⟨e,w,he,_⟩ := (A.excursion g h).2.2.2; contradiction
  | some i => exact if_pos h

def wordWeight : Option G → List A.Mark → ℝ
  | _, [] => 1
  | v, i::w => A.kernel v i * wordWeight (A.advance v i) w

theorem flatten_live (g v : G) (w : List A.Mark) (hv : A.state g w = some v) :
    EdgePath A.tail A.head g.val (A.original w) v.val ∧
    A.departures (A.original w) = w.length ∧
    A.wordWeight (some g) w = A.wt (A.original w) := by
  induction w generalizing g with
  | nil => exact ⟨congrArg Subtype.val (Option.some.inj hv),rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨book,u,adv,tip,_⟩ := A.cons_live g i w (by simp [hv])
    change w.foldl A.advance (A.advance (some g) i) = _ at hv
    rw [adv] at hv
    obtain ⟨path,count,weight⟩ := ih u hv
    have e : EdgePath A.tail A.head g.val (A.edges i) u.val := tip ▸ (A.excursion g book).1
    refine ⟨A.path_join e path,?_,?_⟩
    · change A.departures (A.edges i ++ A.original w) = _
      rw [departures,List.countP_append]
      change A.departures (A.edges i) + A.departures (A.original w) = _
      rw [A.one_departure g book,count,List.length_cons,add_comm]
    rw [wordWeight,adv,weight,A.kernel_book g i book]
    simp [original,wt,pathWeight]

end Excursion.Graph
