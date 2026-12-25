import InterpolationMarkBudget
import InterpolationMarkPaths

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)

def pool := (Finset.univ : Finset G).biUnion A.book
abbrev Mark := Option ↥A.pool

def edges (i : A.Mark) : List E := (i.map Subtype.val).getD []
def tag (_ : G) (i : Option A.Mark) : Bool :=
  ((A.edges (i.getD none)).head?.map A.bit).getD false

def kernel (g : Option G) (i : A.Mark) : ℝ :=
  match g,i with
  | none,none => 1
  | some v,some w => if w.val ∈ A.book v then A.wt w.val else 0
  | _,_ => 0

theorem kernel_test (g : G) (f : List E → ℝ) :
    (∑ i, A.kernel (some g) i * f (A.edges i)) = ∑ l ∈ A.book g, A.wt l * f l := by
  rw [Fintype.sum_option]
  simp only [kernel,edges,Option.map_some,Option.getD_some,zero_mul,add_zero,zero_add,ite_mul]
  have sub : A.book g ⊆ A.pool := fun _ h => Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, h⟩
  change (∑ x : ↥A.pool, if x.val ∈ A.book g then A.wt x.val * f x.val else 0) = _
  rw [← Finset.sum_subtype A.pool (fun _ => Iff.rfl)
    (fun l => if l ∈ A.book g then A.wt l * f l else 0)]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub]

lemma kernel_total (g : Option G) : ∑ i, A.kernel g i = 1 := by
  cases g with
  | none => rw [Fintype.sum_option]; simp [kernel]
  | some v => simpa using (A.kernel_test v (fun _ => 1)).trans (by simpa using A.complete v)

lemma kernel_pos (g : Option G) (i : A.Mark) : 0 ≤ A.kernel g i := by
  cases g <;> cases i <;> simp only [kernel] <;> try norm_num
  split
  · rename_i v w _
    generalize w.val = l

    induction l with
    | nil => change 0 ≤ (1:ℝ);norm_num
    | cons i t ih => rw [factor]; exact mul_nonneg (div_nonneg (A.nonneg _) (A.pos _).le) ih
  · exact le_rfl

def tip (v : G) (i : A.Mark) : V := A.dest v.val (A.edges i)
def advance (g : Option G) (i : A.Mark) : Option G :=
  match g with
  | none => none
  | some v => if h : A.edges i ∈ A.book v ∧ A.tip v i ∈ G then some ⟨A.tip v i,h.2⟩ else none
def state (g : G) (l : List A.Mark) := l.foldl A.advance (some g)

def position (x : Option G) := match x with
  | none => A.stop
  | some g => A.rank g.val

def totalLoad := ∑ g : G, A.load g.val
theorem positive : 0 < A.totalLoad := by
  obtain ⟨g,hg⟩ := A.populated
  exact Finset.sum_pos (fun i _ => A.pos i.val) ⟨⟨g,hg⟩,Finset.mem_univ _⟩

def law (n : ℕ) : Law G A.Mark where
  launch g := A.load g.val/A.totalLoad
  pos g := div_nonneg (A.pos _).le A.positive.le
  total := by rw [← Finset.sum_div]; exact div_self A.positive.ne'
  prob g l := A.kernel (A.state g l)
  nonneg _ _ _ := A.kernel_pos _ _
  norm _ _ := A.kernel_total _
  order g l := A.position (A.state g l)
  cap := n

lemma strictScan (n : ℕ) (hn : 0 < n) : (A.law n).StrictStart := by
  refine ⟨hn, fun g i => ?_⟩
  change A.rank g.val < A.position (A.advance (some g) i)
  rw [advance]
  split
  · rename_i h
    exact (A.excursion g h.1).2.1
  · exact A.capRank _

lemma first_bit (v : G) (n : ℕ) : (A.law n).branch A.tag v =
    ∑ i ∈ A.out v, A.flow i / A.load v.val * (if A.bit i then 1 else 0) := by
  let f := fun w : List E => if (w.head?.map A.bit).getD false then (1:ℝ) else 0
  change (∑ i, A.kernel (some v) i * f (A.edges i)) = _
  rw [kernel_test,book,split_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := (Finset.mem_filter.mp hi).2
  simp only [f,List.head?_cons,Option.map_some,Option.getD_some,factor,he,←Finset.sum_mul,←Finset.mul_sum,A.mass_onward,mul_one]
  simp [← Finset.sum_mul,←Finset.mul_sum,A.mass_onward]

def delta (g : Option G) (i : A.Mark) : Pt :=
  match g with
  | none => 0
  | some v => if A.edges i ∈ A.book v then A.base (A.tip v i) - A.base v.val else 0
def jump (g : Option G) (i : A.Mark) : ℝ :=
  match g with
  | none => 0
  | some v => if A.edges i ∈ A.book v then
      √(sqr (A.delta (some v) i) + (A.vertical (A.tip v i) - A.vertical v.val)^2)
    else 0

lemma base_le (g : Option G) (i : A.Mark) : size (A.delta g i) ≤ A.jump g i := by
  cases g with
  | none => simp [size,sqr,jump,delta]
  | some v =>
    rw [jump]
    split
    · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rename_i h; simp [delta,h,size,sqr]

lemma padding (g : G) (l u : List A.Mark) (h : A.state g l = none) (i : A.Mark) :
    A.state g (l ++ u) = none ∧
    A.kernel (A.state g (l ++ u)) i = (if i = none then 1 else 0) ∧
    A.delta (A.state g (l ++ u)) i = 0 ∧ A.jump (A.state g (l ++ u)) i = 0 := by
  have ha : A.state g (l ++ u) = none := by
    unfold state at *
    rw [List.foldl_append,h]
    induction u with
    | nil => rfl
    | cons i t ih => exact ih
  rw [ha]
  cases i <;> simp [kernel,delta,jump]

theorem terminal_mark (g : G) (i : ↥A.pool) (h : i.val ∈ A.book g)
    (terminal : A.dest g.val i.val ∉ G) :
    A.advance (some g) (some i) = none ∧
    A.delta (some g) (some i) = A.base (A.dest g.val i.val) - A.base g.val ∧
    ∃ e w, i.val = e::w ∧ A.tag g (some (some i)) = A.bit e := by
  obtain ⟨e,w,he,_,_⟩ := (A.excursion g h).2.2.2
  refine ⟨by simp [advance,tip,edges,terminal],by simp [delta,tip,edges,h],e,w,he,?_⟩
  simp [tag,edges,he]

def original (l : List A.Mark) := l.flatMap A.edges
