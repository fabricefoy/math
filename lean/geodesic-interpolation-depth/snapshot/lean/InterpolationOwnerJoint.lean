import InterpolationOwnerCylinder

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

def cylinder (g : V) (p q : List E) (x : A.Team) :=
  x.root.val = g ∧ p <+: A.original x.left ∧ q <+: A.original x.right

lemma chance_and (P Q : Prop) : chance (P ∧ Q) = chance P * chance Q := by
  by_cases h : P <;> simp [chance,h]

theorem joint_cylinder (n : ℕ) (g : G) (p q : List E) (u v : V)
    (hp : EdgePath A.tail A.head g.val p u) (hq : EdgePath A.tail A.head g.val q v)
    (lp : A.departures p ≤ n) (lq : A.departures q ≤ n) :
    (A.law n).mass (A.cylinder g.val p q) =
      A.load g.val / A.totalLoad * (A.wt p * A.wt q) := by
  simp only [Law.mass,Law.mean,Law.from_start,A.grow_eq,List.nil_append]
  change (∑ y : G, A.load y.val / A.totalLoad * (A.words n (some y)).E fun l =>
    (A.words n (some y)).E fun r =>
      chance (y.val = g.val ∧ p <+: A.original l ∧ q <+: A.original r)) = _
  rw [sum_eq_single_of_mem g (mem_univ _)]
  · simp only [true_and, chance_and,Avg.mul,A.word_cylinder n g q v hq lq,
      Avg.mulR,A.word_cylinder n g p u hp lp]
  intro y _ ne
  have neq : y.val ≠ g.val := fun h => ne (Subtype.ext h)
  simp [neq,chance,Avg.scalar]

def charge (e : E) (j : TraceOwnershipPrefix V E) :=
  A.load j.fork * A.wt j.reference * (A.wt j.alternate * (A.flow e/A.load (A.tail e)))

def fractionKept (n : ℕ) (e : E) (j : TraceOwnershipPrefix V E) (D : A.Team → Prop) :=
  (A.law n).mass D / (A.charge e j / A.totalLoad)

lemma mass_positive (n : ℕ) (D : A.Team → Prop) : 0 ≤ (A.law n).mass D := by
  have z : (A.law n).mean (2*(A.law n).cap) (fun _ => 0) = 0 := by
    simp [Law.mean,Law.run_const]
  exact z.symm.le.trans ((A.law n).mean_le _ (fun x => show (0:ℝ) ≤ if D x then 1 else 0 by
    split <;> norm_num))

/-- One event can keep any set of joint suffixes. On a null cylinder
the retained mass and the chosen conditional probability both vanish. -/
theorem joint_suffix (n : ℕ) (e : E) (j : TraceOwnershipPrefix V E)
    (g : j.fork ∈ G) (o : V) (p : EdgePath A.tail A.head j.fork j.reference o)
    (q : EdgePath A.tail A.head j.fork j.alternate (A.tail e))
    (lp : A.departures j.reference ≤ n) (lq : A.departures (j.alternate++[e]) ≤ n)
    (D : A.Team → Prop) (sub : ∀ x, D x → A.cylinder j.fork j.reference (j.alternate++[e]) x) :
    A.fractionKept n e j D ∈ Set.Icc (0:ℝ) 1 ∧
    (A.law n).mass D = A.charge e j * A.fractionKept n e j D / A.totalLoad := by
  have qe : EdgePath A.tail A.head j.fork (j.alternate++[e]) (A.head e) :=
    A.path_join q ⟨rfl,rfl⟩
  have bound := (A.law n).mass_le sub
  rw [A.joint_cylinder n ⟨j.fork,g⟩ _ _ _ _ p qe lp lq,
    show A.wt (j.alternate++[e]) = A.wt j.alternate * (A.flow e/A.load (A.tail e)) by
      simp [wt,pathWeight]] at bound
  have top : (A.law n).mass D ≤ A.charge e j / A.totalLoad := bound.trans_eq (by
    unfold charge; ring)
  have nn := A.mass_positive n D
  unfold fractionKept
  rw [mul_div_right_comm (A.charge e j)]
  rcases (nn.trans top).eq_or_lt with zero | pos
  · rw [← zero,le_antisymm (top.trans_eq zero.symm) nn]
    simp
  exact ⟨⟨div_nonneg nn pos.le,(div_le_one pos).mpr top⟩,(mul_div_cancel₀ _ pos.ne').symm⟩

end Excursion.Graph
