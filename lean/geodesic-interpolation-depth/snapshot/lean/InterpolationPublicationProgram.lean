import InterpolationUniformRate
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort

/- Forward evaluation, unique metric division and free endpoint copies. -/
open scoped unitInterval
open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open Excursion.Witness
noncomputable section
namespace Excursion.Publication

variable {M : Type} [MetricSpace M]

theorem speeds (g : Interpolation M) : EndpointSpeed g := by
  intro x y t
  have a := g.dist_le x y x t.property
  have b := g.dist_le x y y t.property
  rw [dist_self, dist_comm y x] at a
  rw [dist_self] at b
  have c := dist_triangle x (g.interp x y t) y
  rw [dist_comm x (g.interp x y t)] at c
  change dist (g.interp x y t) x ≤ _ at a
  change dist (g.interp x y t) y ≤ _ at b
  constructor <;> linarith

theorem identify (g : Interpolation M) (hc : CatZeroVertexComparison g)
    (x y p : M) (t : I) (hx : dist p x = (t:ℝ)*dist x y)
    (hy : dist p y = (1-(t:ℝ))*dist x y) : g.interp x y t = p := by
  have h := hc p x y t
  rw [dist_comm x p, dist_comm y p, hx, hy, euclideanModelSq] at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := g.interp x y t) (y := p)])

open KKM.OscillatoryHadamard KKM.OscillatoryKleinFan

theorem unique_witness :
    ∃ a₀ > (0:ℝ), ∀ a δ : ℝ, ∀ ha : a ∈ Set.Icc (0:ℝ) 1, ∀ hδ : δ ∈ Set.Icc (0:ℝ) 1,
      a ≤ a₀ → 0 < δ →
      letI : MetricSpace Domain := lengthMetric ha hδ
      ∀ h : Interpolation Domain, ∀ x y p : Domain, ∀ t : I,
        lengthDist a δ p x = (t:ℝ)*lengthDist a δ x y →
        lengthDist a δ p y = (1-(t:ℝ))*lengthDist a δ x y →
        h.interp x y t = p := by
  obtain ⟨a₀,h₀,comp⟩ := oscillatory_global_comparisons
  refine ⟨a₀,h₀,?_⟩
  intro a δ ha hδ hsmall hpos
  letI : MetricSpace Domain := lengthMetric ha hδ
  obtain ⟨g,_,_,cat,_,_⟩ := comp a δ ha hδ hsmall hpos
  intro h x y p t hx hy
  have v := speeds h x y t
  exact (identify g cat x y _ t v.1 v.2).symm.trans (identify g cat x y p t hx hy)

/- Instructions with strict earlier references, in forward evaluation order.
    An empty instruction is an input. -/
variable {N : ℕ}
def charged (op : Fin N → Option (JoinInstruction (Fin N))) : Finset (Fin N) :=
  Finset.univ.filter fun i => ∃ t, op i = some t ∧ t.fraction ≠ 0 ∧ t.fraction ≠ 1

theorem compile (g : Interpolation M) (S : Set M) (op : Fin N → Option (JoinInstruction (Fin N)))
    (z : Fin N → M) (out : Fin N)
    (gen : ∀ i, op i = none → z i ∈ S)
    (run : ∀ i t, op i = some t → t.left < i ∧ t.right < i ∧
      z i = g.interp (z t.left) (z t.right) t.fraction) :
    ∃ L : Finset (Fin N), ∃ D : Tape N L, ∃ y : Fin N → M, ∃ o : Fin N,
      D.Realizes g y ∧ (∀ i ∉ L, y i ∈ S) ∧ y o = z out ∧ L.card = (charged op).card := by
  classical
  let C := charged op
  have rep : ∀ i : Fin N, ∃ j : Fin N, j ≤ i ∧ z j = z i ∧ (j ∈ C ∨ z j ∈ S) := by
    intro i
    refine (wellFounded_lt (α := Fin N)).induction (C := fun i => ∃ j : Fin N, j ≤ i ∧ z j = z i ∧ (j ∈ C ∨ z j ∈ S)) i ?_
    intro i ih
    cases e : op i with
    | none => exact ⟨i,le_rfl,rfl,Or.inr (gen i e)⟩
    | some t =>
      obtain ⟨hl,hr,hz⟩ := run i t e
      by_cases h0 : t.fraction = 0
      · obtain ⟨j,hj,hzj,ok⟩ := ih _ hl
        rw [h0] at hz
        have he : z i = z t.left := hz.trans (g.left _ _)
        exact ⟨j,hj.trans hl.le,hzj.trans he.symm,ok⟩
      by_cases h1 : t.fraction = 1
      · obtain ⟨j,hj,hzj,ok⟩ := ih _ hr
        rw [h1] at hz
        have he : z i = z t.right := hz.trans (g.right _ _)
        exact ⟨j,hj.trans hr.le,hzj.trans he.symm,ok⟩
      exact ⟨i,le_rfl,rfl,Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,e,h0,h1⟩)⟩
  choose v hv he hs using rep
  let L := C.image Fin.rev
  have src (i : ↥L) : ∃ t, op i.val.rev = some t ∧ t.fraction ≠ 0 ∧ t.fraction ≠ 1 := by
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp i.property
    rw [← h,Fin.rev_rev]
    exact (Finset.mem_filter.mp hj).2
  choose inst hinst using src
  let D : Tape N L := {
    op := fun i => ⟨(v (inst i).left).rev, (v (inst i).right).rev,(inst i).fraction⟩
    left := by
      intro i
      have h := (hv _).trans_lt (run _ _ (hinst i).1).1
      simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr h
    right := by
      intro i
      have h := (hv _).trans_lt (run _ _ (hinst i).1).2.1
      simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr h }
  have first : ∃ p, z p ∈ S := by
    let p : Fin N := ⟨0,lt_of_le_of_lt (Nat.zero_le _) out.isLt⟩
    refine ⟨p,gen p ?_⟩
    cases hp : op p with
    | none => rfl
    | some t => exact False.elim (Nat.not_lt_zero _ (run p t hp).1)
  obtain ⟨p,hp⟩ := first
  let y := fun i : Fin N => if i.rev ∈ C then z i.rev else if z i.rev ∈ S then z i.rev else z p
  have good (i : Fin N) : y (v i).rev = z i := by
    simp only [y,Fin.rev_rev,he]
    rcases hs i with hit | hit
    · simp [hit]
    · rw [he] at hit
      simp [hit]
  refine ⟨L,D,y,(v out).rev,?_,?_,?_,Finset.card_image_of_injective _ Fin.rev_injective⟩
  · intro i
    change y i.val = g.interp (y (v (inst i).left).rev)
      (y (v (inst i).right).rev) (inst i).fraction
    rw [good,good]
    have live : i.val.rev ∈ C := (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inst i,hinst i⟩)
    rw [show y i.val = z i.val.rev from if_pos live]
    exact (run _ _ (hinst i).1).2.2
  · intro i hi
    have bad : i.rev ∉ C := fun h => hi (Finset.mem_image.mpr ⟨i.rev,h,Fin.rev_rev i⟩)
    simp only [y,if_neg bad]
    split <;> assumption
  · exact good out


/-- The program may have arbitrary finite labels. A parent relation runs from
an input of an instruction to that instruction. -/
def parent {V : Type} (op : V → Option (JoinInstruction V)) (j i : V) : Prop :=
  ∃ t, op i = some t ∧ (j = t.left ∨ j = t.right)

def acyclic {V : Type} (op : V → Option (JoinInstruction V)) : Prop :=
  ∀ i, ¬ Relation.TransGen (parent op) i i

variable {V : Type} [Fintype V]

/-- The closed interval includes both copy operations. -/
structure Program (d : M → M → ℝ) (S : Set M) (V : Type) where
  op : V → Option (JoinInstruction V)
  val : V → M
  out : V
  dag : acyclic op
  inputs : ∀ i, op i = none → val i ∈ S
  run : ∀ i t, op i = some t →
    d (val i) (val t.left) = (t.fraction:ℝ)*d (val t.left) (val t.right) ∧
    d (val i) (val t.right) = (1-(t.fraction:ℝ))*d (val t.left) (val t.right)

open scoped Classical

def interior (op : V → Option (JoinInstruction V)) (i : V) : Prop :=
  ∃ t, op i = some t ∧ t.fraction ≠ 0 ∧ t.fraction ≠ 1

def Program.cost {d : M → M → ℝ} {S : Set M} (P : Program d S V) : ℕ :=
  (Finset.univ.filter (interior P.op)).card

theorem numbering {op : V → Option (JoinInstruction V)} (h : acyclic op) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ i j, parent op j i → e j < e i := by
  let r := Relation.TransGen (parent op)
  let key (i : V) := Finset.univ.filter (fun j => r j i)
  have inc {i j : V} (a : parent op j i) : (key j).card < (key i).card := by
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.tail a⟩
    · intro bad
      exact h j (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j,Relation.TransGen.single a⟩))).2
  let tag := Fintype.equivFin V
  let code (i : V) := toLex ((key i).card,tag i)
  have inj : Function.Injective code := by
    intro i j he
    exact tag.injective (congrArg (fun p => (ofLex p).2) he)
  letI : LinearOrder V := LinearOrder.lift' code inj
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  refine ⟨e.toEquiv,?_⟩
  intro i j hji
  apply e.strictMono
  show code j < code i
  exact Prod.Lex.left _ _ (inc hji)

variable {S : Set M}

/-- Free copies are eliminated at evaluation time, including a copy chosen
as the output. The equality counts all and only interior instructions. -/
def Compiles (g : Interpolation M) (S : Set M) : Prop :=
  ∀ {V : Type} [Fintype V] (P : Program dist S V),
    ∃ L : Finset (Fin (Fintype.card V)), ∃ T : Tape _ L, ∃ z : Fin (Fintype.card V) → M,
      ∃ out : Fin (Fintype.card V), T.Realizes g z ∧ (∀ i ∉ L, z i ∈ S) ∧
        z out = P.val P.out ∧ L.card = P.cost

theorem programs (g : Interpolation M)
    (hg : ∀ x y p : M, ∀ t : I, dist p x = (t:ℝ)*dist x y →
      dist p y = (1-(t:ℝ))*dist x y → g.interp x y t = p) :
    Compiles g S := by
  intro V inst P
  obtain ⟨e,h⟩ := numbering P.dag
  let rename (t : JoinInstruction V) : JoinInstruction (Fin (Fintype.card V)) :=
    ⟨e t.left, e t.right, t.fraction⟩
  let op := fun i => (P.op (e.symm i)).map rename
  let z := P.val ∘ e.symm
  have eval (i) (t) (ht : op i = some t) :
      t.left < i ∧ t.right < i ∧ z i = g.interp (z t.left) (z t.right) t.fraction := by
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ht
    have l := h _ _ ⟨u,hu,Or.inl rfl⟩
    have r := h _ _ ⟨u,hu,Or.inr rfl⟩
    rw [e.apply_symm_apply] at l r
    obtain ⟨x,y⟩ := P.run _ _ hu
    refine ⟨l,r,?_⟩
    simpa only [rename,z,Function.comp_apply,Equiv.symm_apply_apply] using
      (hg _ _ _ u.fraction x y).symm
  have inp (i) (hi : op i = none) : z i ∈ S :=
    P.inputs _ (Option.map_eq_none_iff.mp hi)
  obtain ⟨L,T,z',o,he,hs,out,sz⟩ := compile g S op z (e P.out) inp eval
  refine ⟨L,T,z',o,he,hs,by simpa only [z,Function.comp_apply,Equiv.symm_apply_apply] using out,?_⟩
  rw [sz,Program.cost,charged,Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv e.symm
  intro i
  cases eq : P.op (e.symm i) <;> simp [interior,op,eq,rename]

/-- A metric formulation of the division rule, including degenerate pairs. -/
def Division (d : M → M → ℝ) (join : M → M → I → M) : Prop :=
  ∀ x y : M, ∀ t : I, ∀ p : M, join x y t = p ↔
    d p x = (t:ℝ)*d x y ∧ d p y = (1-(t:ℝ))*d x y

theorem divides (g : Interpolation M)
    (hg : ∀ x y p : M, ∀ t : I, dist p x = (t:ℝ)*dist x y →
      dist p y = (1-(t:ℝ))*dist x y → g.interp x y t = p) :
    Division dist g.interp := by
  intro x y t p
  constructor
  · rintro rfl
    exact speeds g x y t
  · exact fun q => hg x y p t q.1 q.2

end Excursion.Publication
