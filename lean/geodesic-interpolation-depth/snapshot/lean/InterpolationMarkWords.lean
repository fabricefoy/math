import InterpolationMarkFrame

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

variable {G I : Type} [Fintype G] [Fintype I] [Inhabited I] (P : Law G I)

set_option linter.unusedSectionVars false

def accum {A : Type} [AddCommMonoid A] (f : G → List I → A) (g : G) (l : List I) :=
  ∑ i ∈ Finset.range l.length, f g (l.take i)

lemma accum_push {A : Type} [AddCommMonoid A] (f : G → List I → A) (g : G)
    (l : List I) (i : I) : accum f g (l ++ [i]) = accum f g l + f g l := by
  unfold accum
  rw [List.length_append,List.length_singleton,Finset.sum_range_succ,
    List.take_left]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [List.take_append_of_le_length (Finset.mem_range.mp hj).le]

theorem ticks (y : Pair G I) (j : ℕ) :
    P.observe (j+1) y = P.push (P.observe j y) (P.readAt (P.observe j y) y) := by
  have h (x : Pair G I) : P.expose y (j+1) x =
      P.push (P.expose y j x) (P.readAt (P.expose y j x) y) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [Law.expose, ih]; rfl
  exact h _

theorem seen (y : Pair G I) (j : ℕ) :
    (P.observe j y).root = y.root ∧
    (P.observe j y).left.length + (P.observe j y).right.length = j := by
  induction j with
  | zero => simp [Law.observe,Law.expose,Law.start]
  | succ j ih =>
    rw [ticks,P.root_push,ih.1]
    have := ih.2
    unfold Law.push
    split <;> simp only [List.length_append,List.length_singleton] <;> exact ⟨trivial,by omega⟩

lemma extend_word (l w : List I) (hp : l <+: w) (h : l.length < w.length) :
    l ++ [(w[l.length]?).getD default] <+: w := by
  obtain ⟨z,rfl⟩ := hp
  cases z with
  | nil => simp at h
  | cons i z => exact ⟨z, by simp⟩

lemma exposed (y : Pair G I) (hl : y.left.length = P.cap) (hr : y.right.length = P.cap)
    (j : ℕ) (hj : j ≤ 2*P.cap) :
    (P.observe j y).left <+: y.left ∧ (P.observe j y).right <+: y.right := by
  induction j with
  | zero => simp [Law.observe,Law.expose,Law.start]
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have := (seen P y j).2
    have := a.length_le
    have := b.length_le
    rw [ticks]
    unfold Law.push Law.readAt
    split <;> rename_i hp <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, if_false]
    · simp [Law.pick] at hp
      exact ⟨extend_word _ _ a (by omega),b⟩
    · simp [Law.pick] at hp
      exact ⟨a,extend_word _ _ b (by omega)⟩

theorem scan_sum {A : Type} [AddCommMonoid A] (f : G → List I → A)
    (y : Pair G I) (j : ℕ) :
    (∑ i ∈ Finset.range j, f (P.observe i y).root (P.front (P.observe i y))) =
    accum f y.root (P.observe j y).left + accum f y.root (P.observe j y).right := by
  induction j with
  | zero => simp [Law.observe,Law.expose,Law.start,accum]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,ticks]
    have he : (P.observe j y).root = y.root := (seen P y j).1
    simp only [Law.front,Law.push,he]
    split <;> rw [accum_push] <;> abel

def marginal (f : G → List I → ℝ) :=
  ∑ g, P.launch g * P.grow g P.cap [] (f g)

lemma constant (g : G) (n : ℕ) (l : List I) (c : ℝ) :
    P.grow g n l (fun _ => c) = c := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [Law.grow,ih,← Finset.sum_mul,P.norm,one_mul]

lemma marginal_left (f : G → List I → ℝ) :
    P.mean (2*P.cap) (fun x => f x.root x.left) = marginal P f := by
  simp only [Law.mean,Law.from_start,constant,marginal]

lemma marginal_right (f : G → List I → ℝ) :
    P.mean (2*P.cap) (fun x => f x.root x.right) = marginal P f := by
  rw [← P.swap_mean (fun x => f x.root x.right)]
  exact marginal_left _ _

lemma mean_scale (c : ℝ) (f : Test G I) :
    P.mean (2*P.cap) (fun x => c * f x) = c * P.mean (2*P.cap) f := by
  have aux (j : ℕ) (x : Pair G I) :
      P.run j x (fun y => c*f y) = c * P.run j x f := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      simp only [Law.run,Law.next,ih,Finset.mul_sum,mul_left_comm c]
  simp only [Law.mean,aux,Finset.mul_sum,mul_left_comm c]

def both (f : G → List I → ℝ) (y : Pair G I) := f y.root y.left + f y.root y.right
lemma two_marginals (f : G → List I → ℝ) :
    P.mean (2*P.cap) (both f) = 2 * marginal P f := by
  unfold both
  rw [P.mean_add, marginal_left, marginal_right,two_mul]

lemma prefix_cost (f : G → List I → ℝ) (hp : ∀ g l, 0 ≤ f g l)
    (g : G) {l w : List I} (h : l <+: w) :
    accum f g l ≤ accum f g w := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h.length_le) (f := fun i => f g (w.take i)) (fun _ _ _ => hp _ _))
  exact le_of_eq (Finset.sum_congr rfl fun i hi => by
    obtain ⟨z,rfl⟩ := h
    change f g (l.take i) = f g ((l ++ z).take i)
    rw [List.take_append_of_le_length (Finset.mem_range.mp hi).le])
