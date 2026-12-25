import InterpolationGeoActual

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


def pay (f : E → ℝ) (v : V) :=
  ∑ l ∈ A.onward A.stop v, A.wt l * (l.map f).sum

def bill (f : E → ℝ) (g : G) :=
  ∑ l ∈ A.book g, A.wt l * (l.map f).sum

def send (f : E → ℝ) (v : V) :=
  ∑ i ∈ A.out v, A.flow i * (f i + A.pay f (A.head i))

lemma split_cost (f : E → ℝ) (v : V) :
    A.load v * (∑ l ∈ A.extendPaths v (A.onward A.stop), A.wt l * (l.map f).sum) =
    A.send f v := by
  rw [split_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he := (mem_filter.mp hi).2
  simp only [factor,he,List.map_cons,List.sum_cons,mul_assoc,mul_add,sum_add_distrib,
    ← mul_sum,← sum_mul,A.mass_onward,one_mul,pay]
  have hp := A.pos v
  field_simp

lemma pay_eq (f : E → ℝ) (v : V) :
    A.load v * A.pay f v = if A.halt v then 0 else A.send f v := by
  unfold pay
  conv_lhs => rw [← A.stable A.stop v (by omega),onward]
  split
  · simp
  exact A.split_cost f v

lemma pay_nn (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) (v : V) : 0 ≤ A.pay f v :=
  sum_nonneg fun l _ => mul_nonneg (A.weight_nonneg _) (List.sum_nonneg (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hf i))

variable [Fintype V]

theorem fee_bound (hi : ∀ v, A.incoming v ≤ A.load v) (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ g : G, A.load g.val * A.bill f g) ≤ ∑ i, A.flow i*f i := by
  have un (v : V) (hv : v ∉ G) : A.send f v = A.load v*A.pay f v := by
    rw [pay_eq]; split
    · rename_i hv'
      have he := Or.resolve_left hv' hv
      have h : A.out v = ∅ := by ext; simp [out,not_exists.mp he]
      simp [send,h]
    rfl
  have hh : (∑ v, A.send f v) ≤ (∑ i, A.flow i*f i) + ∑ v, A.load v*A.pay f v := by
    unfold send out
    rw [group_at A.tail]
    simp only [mul_add,sum_add_distrib]
    apply add_le_add le_rfl
    rw [← group_at A.head]
    refine sum_le_sum fun v _ => le_trans ?_ (mul_le_mul_of_nonneg_right (hi v) (A.pay_nn f hf v))
    unfold incoming
    rw [sum_mul]
    apply le_of_eq
    exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]
  rw [← sum_add_sum_compl G (A.send f),← sum_add_sum_compl G (fun v => A.load v*A.pay f v),
    sum_congr (s₁ := Gᶜ) rfl (fun v h => un v (mem_compl.mp h))] at hh
  have eqn (g : G) : A.load g.val*A.bill f g = A.send f g.val := A.split_cost f _
  simp_rw [eqn]
  rw [sum_subtype G (fun _ => Iff.rfl) (A.send f)] at hh
  all_goals try infer_instance
  have zero (v) (hv : v ∈ G) : A.load v*A.pay f v = 0 := by rw [pay_eq,if_pos (show A.halt v from .inl hv)]
  have z0 : (∑ i ∈ G, A.load i*A.pay f i) = 0 := sum_eq_zero zero
  have hx := (add_le_add_left (congrArg (· + ∑ i ∈ Gᶜ, A.load i * A.pay f i) z0).le
    (∑ i, A.flow i*f i))
  rw [zero_add] at hx
  exact le_of_add_le_add_right (hh.trans hx)

def cutPath (go : List E → Prop) : List E → List E
  | [] => []
  | i::w => if go [] then i :: cutPath (fun l => go (i::l)) w else []

lemma prefix_sub (go : List E → Prop) (l : List E) : cutPath go l <+: l := by
  induction l generalizing go with
  | nil => simp [cutPath]
  | cons i w ih =>
    rw [cutPath]
    split
    · obtain ⟨u,hu⟩ := ih (fun l => go (i::l))
      exact ⟨u,congrArg (List.cons i) hu⟩
    exact ⟨_,rfl⟩

theorem stopped_charge (hi : ∀ v, A.incoming v ≤ A.load v)
    (go : G → List E → Prop) (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ g : G, A.load g.val * ∑ l ∈ A.book g, A.wt l * ((cutPath (go g) l).map f).sum)
      ≤ ∑ i, A.flow i * f i := by
  apply le_trans _ (A.fee_bound hi f hf)
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left ?_ (A.weight_nonneg _)) (A.pos _).le
  obtain ⟨u,hu⟩ := prefix_sub (go g) l
  conv_rhs => rw [← hu,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right (List.sum_nonneg (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hf i))

theorem labelled (hi : ∀ v, A.incoming v ≤ A.load v)
    (go : G → List E → Prop) (e : E) :
    (∑ g : G, A.load g.val * ∑ l ∈ A.book g, A.wt l * ((cutPath (go g) l).count e:ℝ))
      ≤ A.flow e := by
  have eqn (l : List E) : (l.map fun i => if i=e then (1:ℝ) else 0).sum = (l.count e:ℝ) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases h : i=e
      · subst i; simp [ih,add_comm]
      simp [h,ih,List.count_cons]
  simpa only [eqn,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] using
    A.stopped_charge hi go (fun i => if i=e then 1 else 0) (fun i => by by_cases h : i = e <;> simp [h])

end Graph
end Excursion
