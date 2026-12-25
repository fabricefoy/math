import InterpolationHeatFork

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}

/-- Original program data. The chronological index includes the generators.
An exit is the last original edge of an excursion. -/
structure Graph (G : Finset V) (E : Type) [Fintype E] where
  tail : E → V
  head : E → V
  bit : E → Bool
  flow : E → ℝ
  load : V → ℝ
  pos : ∀ v, 0 < load v
  nonneg : ∀ e, 0 ≤ flow e
  rank : V → ℕ
  stop : ℕ
  capRank : ∀ v, rank v < stop
  later : ∀ e, rank (tail e) < rank (head e)
  timeOrder : ∀ v w, v < w → rank v < rank w
  live : ∀ g ∈ G, ∃ i, tail i = g
  outgoing : ∀ v, (∃ i, tail i = v) → ∑ i ∈ Finset.univ.filter (fun i => tail i = v), flow i = load v
  populated : G.Nonempty
  base : V → Pt
  vertical : V → ℝ

namespace Graph
variable (A : Graph G E)

def out (v : V) := Finset.univ.filter fun i => A.tail i = v
def halt (v : V) := v ∈ G ∨ ¬ ∃ i, A.tail i = v

def extendPaths (v : V) (f : V → Finset (List E)) :=
  (A.out v).biUnion fun i => (f (A.head i)).image (List.cons i)

def onward : ℕ → V → Finset (List E)
  | 0, _ => {[]}
  | d+1, v => if A.halt v then {[]} else A.extendPaths v (onward d)

def book (g : G) := A.extendPaths g.val (A.onward A.stop)
def wt (l : List E) := pathWeight (fun i => A.flow i/A.load (A.tail i)) l

theorem split_sum (v : V) (f : V → Finset (List E)) (test : List E → ℝ) :
    ∑ l ∈ A.extendPaths v f, test l =
    ∑ i ∈ A.out v, ∑ w ∈ f (A.head i), test (i::w) := by
  rw [extendPaths,Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro l hl hr
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp hr
    exact hij (List.cons.inj he).1.symm

lemma factor (i : E) (l : List E) :
    A.wt (i::l) = A.flow i / A.load (A.tail i) * A.wt l := rfl

lemma next_sum (v : V) (h : ∃ i, A.tail i = v) (f : V → Finset (List E))
    (ok : ∀ i ∈ A.out v, ∑ l ∈ f (A.head i), A.wt l = 1) :
    ∑ l ∈ A.extendPaths v f, A.wt l = 1 := by
  rw [split_sum]
  refine Eq.trans ?_ (incidence_kernel_sum (A.out v) A.flow (A.pos v).ne' (A.outgoing _ h))
  exact Finset.sum_congr rfl fun i hi => by
    simp only [factor,← Finset.mul_sum,ok i hi,one_mul,mul_one,(Finset.mem_filter.mp hi).2]

theorem mass_onward (v : V) (d : ℕ) : ∑ l ∈ A.onward d v, A.wt l = 1 := by
  induction d generalizing v with
  | zero => simp [onward,wt,pathWeight]
  | succ d ih =>
    rw [onward]
    split
    · simp [wt,pathWeight]
    · rename_i h
      exact A.next_sum _ (by by_contra hh; exact h (Or.inr hh)) _ (fun _ _ => ih _)

theorem complete (g : G) : ∑ l ∈ A.book g, A.wt l = 1 :=
  A.next_sum _ (A.live _ g.property) _ (fun _ _ => A.mass_onward _ _)

def dest (v : V) (l : List E) : V := l.foldl (fun _ i => A.head i) v

lemma onward_ok (v : V) (d : ℕ) (h : A.rank v + d ≥ A.stop)
    (l : List E) (hl : l ∈ A.onward d v) :
    EdgePath A.tail A.head v l (A.dest v l) ∧ A.rank v ≤ A.rank (A.dest v l) ∧
    A.halt (A.dest v l) ∧ ∀ i ∈ l, A.tail i ∉ G := by
  induction d generalizing v l with
  | zero => have := A.capRank v; omega
  | succ d ih =>
    rw [onward] at hl
    split at hl
    · rename_i hstop
      obtain rfl := Finset.mem_singleton.mp hl
      exact ⟨rfl, le_rfl,hstop,by simp⟩
    · rename_i hh
      obtain ⟨i,hi,hl⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hl
      have he := (Finset.mem_filter.mp hi).2
      have ht := A.later i
      rw [he] at ht
      obtain ⟨a,b,c,u⟩ := ih (A.head i) (by omega) w hw
      exact ⟨⟨he,a⟩,le_trans ht.le b,c, by
        intro e he'
        rcases List.mem_cons.mp he' with rfl | hmem
        · rw [he]; exact fun h => hh (.inl h)
        · exact u _ hmem⟩

theorem excursion (g : G) {l : List E} (hl : l ∈ A.book g) :
    EdgePath A.tail A.head g.val l (A.dest g.val l) ∧
    A.rank g.val < A.rank (A.dest g.val l) ∧ A.halt (A.dest g.val l) ∧
    ∃ i w, l = i::w ∧ A.tail i = g.val ∧ ∀ e ∈ w, A.tail e ∉ G := by
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  have he := (Finset.mem_filter.mp hi).2
  obtain ⟨a,b,c,u⟩ := A.onward_ok (A.head i) A.stop (by omega) _ hw
  exact ⟨⟨he,a⟩,lt_of_lt_of_le (by rw [← he]; exact A.later _) b,c,i,w,rfl,he,u⟩
