import InterpolationMarkWitness

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

/-- Gate positions in the normalized witness coordinates. Terminal generators
are vertices outside live. The two edge labels remain distinct at equal parents. -/
structure Program (N : ℕ) (live : Finset (Fin N)) (G : Finset (Fin N)) where
  selected : G ⊆ live
  present : G.Nonempty
  parent : live → Bool → Fin N
  later : ∀ g i, g.val < parent g i
  frac : live → ℝ
  lo : ∀ g, 0 ≤ frac g
  hi : ∀ g, frac g ≤ 1
  visits : Fin N → ℝ
  positive : ∀ g, 0 < visits g
  coord : Fin N → Pt
  height : Fin N → ℝ
  unit : ℝ
  hu : 0 < unit

namespace Program
variable {N : ℕ} {live G : Finset (Fin N)}
abbrev Label (live : Finset (Fin N)) := ↥live × Bool
variable (R : Program N live G)

def edgeLoad (e : Label live) :=
  R.visits e.1.val * (if e.2 then R.frac e.1 else 1-R.frac e.1)
def child (e : Label live) := R.parent e.1 e.2

def graph : Graph G (Label live) where
  tail e := e.1.val
  head := R.child
  bit := Prod.snd
  flow := R.edgeLoad
  load := R.visits
  pos := R.positive
  nonneg e := by
    apply mul_nonneg (R.positive _).le
    split
    · exact R.lo _
    · exact sub_nonneg.mpr (R.hi _)
  rank := Fin.val
  stop := N
  capRank i := i.isLt
  later e := R.later _ _
  timeOrder _ _ h := h
  live g hg := ⟨(⟨g,R.selected hg⟩,true),rfl⟩
  outgoing v hv := by
    obtain ⟨⟨g,i⟩,rfl⟩ := hv
    simp [Finset.sum_filter,Fintype.sum_prod_type,Subtype.val_inj,Fintype.sum_bool,edgeLoad]
    ring
  populated := R.present
  base v := R.unit⁻¹ • R.coord v
  vertical v := R.height v / R.unit

def selectedGate (g : G) : live := ⟨g.val,R.selected g.property⟩
theorem original_branch (g : G) :
    R.graph.splitMass g = R.frac (R.selectedGate g) := by
  let v := R.selectedGate g
  unfold Graph.splitMass Graph.out
  have fact (x : live) : x.val = g.val ↔ x = v := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp [graph,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,edgeLoad,fact,
    (R.positive _).ne']
  change R.visits g.val * R.frac v / R.visits g.val = R.frac v
  field_simp [(R.positive g.val).ne']

theorem mark_displacement (g : G) (i : ↥R.graph.pool) (h : i.val ∈ R.graph.book g) :
    R.graph.delta (some g) (some i) =
      R.unit⁻¹ • (R.coord (R.graph.dest g.val i.val) - R.coord g.val) := by
  simp only [Graph.delta,Graph.tip,Graph.edges,Option.map,Option.getD,h,if_true,smul_sub]
  rfl


lemma sampled_branch (g : G) (n : ℕ) :
    (R.graph.law n).branch R.graph.tag g = R.frac (R.selectedGate g) :=
  (R.graph.first_bit g n).trans (R.original_branch g)

lemma inactive_input (H : Graph.Level (G := G)) (z : Pair G R.graph.Mark)
    (i : R.graph.Mark) (hz : R.graph.state z.root ((R.graph.law H.n).front z) = none) :
    (fun a => (R.graph.data H).mark a z i) = 0 := by
  funext a
  simp [Scale.mark,R.graph.no_padding_bias H hz,act]

lemma invalid_input (H : Graph.Level (G := G)) (z : Pair G R.graph.Mark)
    (i : R.graph.Mark) (v : G)
    (hz : R.graph.state z.root ((R.graph.law H.n).front z) = some v)
    (hi : R.graph.edges i ∉ R.graph.book v) :
    (R.graph.law H.n).prob z.root ((R.graph.law H.n).front z) i = 0 ∧
    (fun a => (R.graph.data H).mark a z i) = 0 := by
  constructor
  · change R.graph.kernel (R.graph.state z.root ((R.graph.law H.n).front z)) i = 0
    rw [hz]
    cases i <;> simp [Graph.kernel, Graph.edges] at *
    simp [*]
  · funext a
    simp only [Scale.mark]
    have hv : (R.graph.data H).truncMark z.root ((R.graph.law H.n).front z) i = 0 := by
      simp only [Scale.truncMark]
      split
      · change R.graph.delta (R.graph.state z.root ((R.graph.law H.n).front z)) i = 0
        rw [hz]
        simp [Graph.delta,hi]
      · rfl
    simp [hv,act]

-- Match the chronological order's decision procedures in the edge theorem.
local instance (priority := high) gateEq : DecidableEq (Fin N) := LinearOrder.toDecidableEq
local instance (priority := high) gateLT : DecidableLT (Fin N) := LinearOrder.toDecidableLT
local instance (priority := high) gateLE : DecidableLE (Fin N) := LinearOrder.toDecidableLE

/-- Specialization to a finite interpolation program with distinct original labels. -/
theorem program_fork (J : R.graph.Events) {b β br r : ℝ} (U : R.graph.Selected b β br r) (lengths : Finset ℕ) (L : ℕ)
    (near : Fin N → Fin N → Bool) (assignments : Fin N → (Label live) → Finset (TraceOwnershipPrefix (Fin N) (Label live)))
    (accept : Fin N → (Label live) → TraceOwnershipPrefix (Fin N) (Label live) → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hload : ∀ v ∈ G, a ≤ R.graph.load v)
    (conserve : ∀ v, (Finset.univ.filter (fun e => R.graph.head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => R.graph.head e = v), R.graph.flow e = R.graph.load v)
    (B : Law.Losses G R.graph.Mark)
    (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (hrank : b ≤ R.graph.yesMass U.level)
    (hbranch : ∀ g, U.level.good g → β ≤ R.frac (R.selectedGate g) ∧ R.frac (R.selectedGate g) ≤ 1-β)
    {k : ℕ} {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/8) (hε : ε ≤ (R.graph.law U.level.n).clock k) (hk : k ≤ 2*(R.graph.law U.level.n).cap)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (hn : (R.graph.law U.level.n).timeStep ≤ r^4/10^8)
    (hj : (R.graph.law U.level.n).mass B.jump ≤ b*β/32) (hd : (R.graph.law U.level.n).mass B.drift ≤ b*β/32)
    (hearly : (R.graph.law U.level.n).mass B.early ≤ b*β/16) (hx : (R.graph.law U.level.n).mass B.box ≤ b*β/16)
    (ht : (R.graph.law U.level.n).mass B.exit ≤ b*β/16)
    (cover : ∀ j ∈ lengths, ∀ x, Law.qualified (R.graph.tests U.level J) x → ¬ (R.graph.tests U.level J).keep j x → ((R.graph.law U.level.n).attach_disk (R.graph.data U.level).mark B k r).any x) :
    let cuts (o : Fin N) := Finset.univ.filter (fun e => R.graph.tail e < o ∧ o ≤ R.graph.head e ∧ near o (R.graph.head e))
    let traceLength (j : TraceOwnershipPrefix (Fin N) (Label live)) :=
      j.reference.countP (fun e => decide (R.graph.head e ∈ G))
    let W := ∑ o ∈ G, R.graph.load o
    (∀ o ∈ G, ∀ e ∈ cuts o, ∀ j ∈ assignments o e,
      j.fork ∈ G ∧ EdgePath R.graph.tail R.graph.head j.fork j.reference o ∧
      EdgePath R.graph.tail R.graph.head j.fork j.alternate (R.graph.tail e) ∧ traceLength j ∈ lengths ∧
      (G ∩ (o :: j.reference.reverse.map R.graph.tail).toFinset ∩
        (R.graph.tail e :: j.alternate.reverse.map R.graph.tail).toFinset).card ≤ L ∧
      accept o e j ≤ 1) →
    (∑ k ∈ lengths, (R.graph.law U.level.n).mass (Law.oriented (R.graph.tests U.level J) k)) ≤
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (R.graph.load j.fork * pathWeight (fun d => R.graph.flow d / R.graph.load (R.graph.tail d)) j.reference *
          (pathWeight (fun d => R.graph.flow d / R.graph.load (R.graph.tail d)) j.alternate *
            (R.graph.flow e / R.graph.load (R.graph.tail e))) * accept o e j) / W) →
    ∀ C B₁ α : ℝ, 0 < C → 0 ≤ B₁ → 0 ≤ α → 0 < β → ((R.graph.law U.level.n).cap : ℝ)/2 ≤ (lengths.card : ℝ) →
    (L : ℝ) ≤ 2*α*Real.sqrt ((R.graph.law U.level.n).cap : ℝ) →
    α ≤ b*β*a/(100*C*(B₁+1)) →
    (∑ o ∈ G, (R.graph.load o / W) * ∑ e ∈ cuts o, R.graph.flow e) ≤
      C*(B₁*Real.sqrt ((R.graph.law U.level.n).cap : ℝ)+1) → False := by
  exact R.graph.scale_fork J U lengths L near assignments accept ha hload conserve B
    hb hβ hu hrank (fun g hg => by rw [R.original_branch];exact hbranch g hg) he he' hε hk radius hbr hbr' hn
    hj hd hearly hx ht cover


end Program
end Excursion
