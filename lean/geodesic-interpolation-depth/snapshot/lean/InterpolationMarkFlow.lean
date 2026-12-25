import InterpolationMarkLaw

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)


def value (f : Option G → ℝ) (v : V) := if h : v ∈ G then f (some ⟨v,h⟩) else 0
def pot (f : Option G → ℝ) (v : V) :=
  ∑ l ∈ A.onward A.stop v, A.wt l * value f (A.dest v l)

lemma stable (d : ℕ) (v : V) (h : A.stop ≤ A.rank v+d) :
    A.onward (d+1) v = A.onward d v := by
  induction d generalizing v with
  | zero => have := A.capRank v; omega
  | succ d ih =>
    rw [onward]
    conv_rhs => rw [onward]
    split
    · rfl
    · unfold extendPaths
      refine Finset.biUnion_congr rfl ?_
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      have ht := A.later i
      rw [he] at ht
      rw [ih _ (by omega)]

lemma potential_eq (f : Option G → ℝ) (v : V) :
    A.pot f v = if A.halt v then value f v else
       ∑ i ∈ A.out v, (A.flow i/A.load v) * A.pot f (A.head i) := by
  unfold pot
  conv_lhs => rw [← A.stable A.stop v (by omega),onward]
  split
  · simp [wt,pathWeight,dest]
  · rw [split_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by
      rw [factor,(Finset.mem_filter.mp hi).2,mul_assoc]
      rfl

lemma next_val (f : Option G → ℝ) (hf : f none = 0) (g : G) :
    ∑ i, A.kernel (some g) i * f (A.advance (some g) i) =
      ∑ i ∈ A.out g.val, (A.flow i / A.load g.val) * A.pot f (A.head i) := by
  let F := fun l => value f (A.dest g.val l)
  have aux (i : A.Mark) : A.kernel (some g) i * f (A.advance (some g) i) =
      A.kernel (some g) i * F (A.edges i) := by
    cases i with
    | none => simp [kernel]
    | some w =>
      by_cases h : w.val ∈ A.book g
      · simp only [advance,tip,edges,Option.map,Option.getD,F,value,h,true_and,hf]
        split <;> simp_all [hf]
      · simp [kernel,h]
  simp_rw [aux]
  rw [kernel_test,book,split_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [pot,Finset.mul_sum,factor,(Finset.mem_filter.mp hi).2,mul_assoc]
  rfl

lemma weight_nonneg (l : List E) : 0 ≤ A.wt l := by
  induction l with
  | nil => change 0 ≤ (1:ℝ); norm_num
  | cons i t ih => rw [factor]; exact mul_nonneg (div_nonneg (A.nonneg _) (A.pos _).le) ih

def dominated : Prop := ∀ f : Option G → ℝ, f none = 0 → (∀ g, 0 ≤ f g) →
  ∑ g : G, A.load g.val * ∑ i, A.kernel (some g) i * f (A.advance (some g) i) ≤
    ∑ g : G, A.load g.val * f (some g)

variable [Fintype V]
def incoming (v : V) := ∑ i ∈ Finset.univ.filter (fun i => A.head i = v), A.flow i

lemma group_at (u : E → V) (w : E → ℝ) :
    (∑ v, ∑ i ∈ Finset.univ.filter (fun i => u i = v), w i) = ∑ i, w i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem subinvariant (hi : ∀ v, A.incoming v ≤ A.load v) : A.dominated := by
  intro f hf hp
  let t := A.pot f
  let fee := fun v => ∑ i ∈ A.out v, A.flow i * t (A.head i)
  have nt (v : V) : 0 ≤ t v := by
    refine Finset.sum_nonneg fun l _ => mul_nonneg (A.weight_nonneg _) ?_
    unfold value
    split
    · apply hp
    · exact le_rfl
  have he (v : V) : fee v = A.load v * ∑ i ∈ A.out v, (A.flow i/A.load v) * t (A.head i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by have := A.pos v; field_simp
  have hflow : ∑ v, fee v ≤ ∑ v, A.load v * t v := by
    unfold fee out
    rw [group_at A.tail,← group_at A.head]
    exact Finset.sum_le_sum fun v _ => by
      apply le_trans (b := A.incoming v * t v)
      · unfold incoming
        rw [Finset.sum_mul]
        exact le_of_eq (Finset.sum_congr rfl fun i h => by rw [(Finset.mem_filter.mp h).2])
      exact mul_le_mul_of_nonneg_right (hi v) (nt _)
  have hzero (v : V) (hv : v ∉ G) : fee v = A.load v * t v := by
    rw [he]
    by_cases hh : ∃ i, A.tail i = v
    · unfold t
      conv_rhs => rw [potential_eq, if_neg (by simp [halt,hv,hh])]
    · have ho : A.out v = ∅ := by ext; simp [out,not_exists.mp hh]
      rw [ho,Finset.sum_empty]
      unfold t
      rw [potential_eq, if_pos (show A.halt v from .inr hh)]
      simp [value,hv]
  have hsum : ∑ v ∈ G, fee v ≤ ∑ v ∈ G, A.load v * t v := by
    rw [← Finset.sum_add_sum_compl G fee,
       ← Finset.sum_add_sum_compl G (fun v => A.load v * t v)] at hflow
    rw [Finset.sum_congr (s₁ := Gᶜ) rfl (fun v h => hzero v (Finset.mem_compl.mp h))] at hflow
    exact le_of_add_le_add_right hflow
  rw [Finset.sum_subtype G (fun _ => Iff.rfl) fee] at hsum
  apply le_trans (b := ∑ g : G, fee g.val)
  · apply le_of_eq
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [he,A.next_val _ hf]
  apply hsum.trans
  rw [Finset.sum_subtype G (fun _ => Iff.rfl) (fun v => A.load v*t v)]
  exact le_of_eq (Finset.sum_congr rfl fun g _ => by
    dsimp [t]; rw [potential_eq,if_pos (show A.halt g.val from .inl g.property)]; simp [value,g.property])
