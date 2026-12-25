import InterpolationOwnerCuts

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

variable (F : G → V → ℝ) (T : ℝ) (H : Level (G := G)) (L : ℕ)
variable (near : V → V → Bool)
variable (close : ∀ (g : G) v w, F g v < T → F g w < T → near v w)
include close in
theorem assign (k : ℕ) (hk : k ∈ lengths H) (x : A.Team)
    (ord : A.ordered F T H L k x) :
    ∃ o ∈ G, ∃ e ∈ A.crossingSet near o, ∃ j ∈ (A.owners H L o e).filter
      (fun j => A.arrivals j.reference = k), A.groupEvent F T H L o e j x := by
  have pos := H.hn
  obtain ⟨lo,hi⟩ := (window H k).mp hk
  have kp : 0 < k := by omega
  obtain ⟨l,r,card,_⟩ := (show A.passes F T L k x from ord.2.2.1.2)
  obtain ⟨o,ho,eo,p,lp,ar,lt,box⟩ := A.original_data F T _ _ _ kp l
  obtain ⟨v,hv,ev,q,lq,_⟩ := A.original_data F T _ _ _ kp r
  have later : A.endpoint k x.left < A.endpoint k x.right := ord.2.2.2
  rw [eo,ev] at later
  obtain ⟨⟨pre,e,post⟩,⟨eq,path,low,high,_⟩,_⟩ :=
    trace_first_original_crossing A.tail A.head A.strict_edge q lt later.le
  change A.original (x.right.take k) = pre ++ e :: post at eq
  have right : F x.root (A.head e) < T :=
    lt_of_not_ge fun bad => r.2.2 ⟨e,by rw [eq]; simp,bad⟩
  have short : A.departures (pre++[e]) ≤ H.n := by
    rw [eq,show e::post = [e]++post from rfl,← List.append_assoc,
      departures,List.countP_append] at lq
    unfold departures
    omega
  refine ⟨o.val,o.property,e,mem_filter.mpr ⟨mem_univ _,low,high,close x.root _ _ box right⟩,
    ⟨x.root.val,A.original (x.left.take k),pre⟩,mem_filter.mpr ⟨?_,ar⟩,?_⟩
  · exact (A.owner_iff _ _ _ _ _).mpr ⟨x.root.property,p,path,ar.symm ▸ hk,
      (A.common_bound x k o v ho hv e pre post eq).trans card,lp.trans_le hi,short⟩
  unfold groupEvent
  dsimp only
  rw [ar]
  exact ⟨ord,rfl,eo,rfl,post,by simp [eq]⟩

/-- Each event is counted once, with all compatible suffixes together. -/
theorem group_mass (o : V) (e : E) (j : TraceOwnershipPrefix V E) (mem : j ∈ A.owners H L o e) :
    let D := A.groupEvent F T H L o e j
    A.fractionKept H.n e j D ∈ Set.Icc (0:ℝ) 1 ∧
    (A.law H.n).mass D = A.charge e j * A.fractionKept H.n e j D / A.totalLoad := by
  obtain ⟨g,p,q,_,_,lp,lq⟩ := (A.owner_iff _ _ _ _ _).mp mem
  exact A.joint_suffix H.n e j g o p q lp lq _ (A.group_sub F T H L o e j)

lemma union_mass {α : Type} (n : ℕ) (s : Finset α) (D : α → A.Team → Prop) :
    (A.law n).mass (fun x => ∃ i ∈ s, D i x) ≤ ∑ i ∈ s, (A.law n).mass (D i) := by
  induction s using Finset.induction_on with
  | empty => simp [Law.mass,Law.mean,Law.run_const]
  | @insert i s h ih =>
    rw [sum_insert h]
    simp only [mem_insert,exists_eq_or_imp]
    exact ((A.law n).union_le (D i) (fun x => ∃ j ∈ s, D j x)).trans
      (add_le_add le_rfl ih)

def kept (o : V) (e : E) (j : TraceOwnershipPrefix V E) :=
  A.fractionKept H.n e j (A.groupEvent F T H L o e j)

def cutFlow (near : V → V → Bool) :=
  ∑ o ∈ G, (A.load o / A.totalLoad) * ∑ e ∈ A.crossingSet near o, A.flow e

include close in
theorem ownership {a : ℝ} (ha : 0 < a) (floor : ∀ v ∈ G, a ≤ A.load v)
    (balance : ∀ v, (univ.filter (fun e => A.head e = v)).Nonempty → A.incoming v = A.load v) :
    (∑ k ∈ lengths H, (A.law H.n).mass (A.ordered F T H L k)) ≤
      ((L:ℝ)/a) * A.cutFlow near := by
  have W : ∑ v ∈ G, A.load v = A.totalLoad := sum_subtype G (fun _ => Iff.rfl) A.load
  have bound := trace_original_edge_ownership_sum A.tail A.head A.load A.flow G (lengths H)
    L near (A.owners H L) (A.kept F T H L) ha A.populated A.strict_edge A.pos A.nonneg floor balance
  dsimp only at bound
  rw [W] at bound
  apply le_trans _ (bound ?_)
  · apply sum_le_sum
    intro k hk
    apply le_trans ((A.law H.n).mass_le (A.assign F T H L near close k hk))
    apply le_trans (A.union_mass _ _ _)
    apply sum_le_sum
    intro o _
    apply le_trans (A.union_mass _ _ _)
    apply sum_le_sum
    intro e _
    apply le_trans (A.union_mass _ _ _)
    apply sum_le_sum
    intro j hj
    exact (A.group_mass F T H L o e j (mem_filter.mp hj).1).2.le
  intro o _ e _ j hj
  obtain ⟨g,p,q,k,c,_⟩ := (A.owner_iff _ _ _ _ _).mp hj
  exact ⟨g,p,q,k,c,(A.group_mass F T H L o e j hj).1.2⟩

end Excursion.Graph
