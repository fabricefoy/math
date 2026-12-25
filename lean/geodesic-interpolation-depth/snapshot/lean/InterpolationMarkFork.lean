import InterpolationMarkTransfer
import InterpolationMarkRoot

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)


variable [Fintype V] (H : Level (G := G)) (J : A.Events)

/-- Ownership on the original graph with the selected excursion kernel.
The marginal estimate is before centering, launch restriction and merging. -/
theorem witness_fork (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hload : ∀ v ∈ G, a ≤ A.load v)
    (conserve : ∀ v, (Finset.univ.filter (fun e => A.head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => A.head e = v), A.flow e = A.load v)
    (B : Law.Losses G A.Mark)
    {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (hrank : b ≤ A.yesMass H)
    (hbranch : ∀ g, H.good g → β ≤ A.splitMass g ∧ A.splitMass g ≤ 1-β)
    {k : ℕ} {ε r br : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/8) (hε : ε ≤ (A.law H.n).clock k) (hk : k ≤ 2*(A.law H.n).cap)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (hn : (A.law H.n).timeStep ≤ r^4/10^8)
    {d : ℝ} (U : A.Selection H b β br d) (fit : d ≤ (r^3/10^8)/2)
    (hj : (A.law H.n).mass B.jump ≤ b*β/32) (hd : (A.law H.n).mass B.drift ≤ b*β/32)
    (hearly : (A.law H.n).mass B.early ≤ b*β/16) (hx : (A.law H.n).mass B.box ≤ b*β/16)
    (ht : (A.law H.n).mass B.exit ≤ b*β/16)
    (cover : ∀ j ∈ lengths, ∀ x, Law.qualified (A.tests H J) x → ¬ (A.tests H J).keep j x → ((A.law H.n).attach_disk (A.data H).mark B k r).any x) :
    let cuts (o : V) := Finset.univ.filter (fun e => A.tail e < o ∧ o ≤ A.head e ∧ near o (A.head e))
    let traceLength (j : TraceOwnershipPrefix V E) :=
      j.reference.countP (fun e => decide (A.head e ∈ G))
    let W := ∑ o ∈ G, A.load o
    (∀ o ∈ G, ∀ e ∈ cuts o, ∀ j ∈ assignments o e,
      j.fork ∈ G ∧ EdgePath A.tail A.head j.fork j.reference o ∧
      EdgePath A.tail A.head j.fork j.alternate (A.tail e) ∧ traceLength j ∈ lengths ∧
      (G ∩ (o :: j.reference.reverse.map A.tail).toFinset ∩
        (A.tail e :: j.alternate.reverse.map A.tail).toFinset).card ≤ L ∧
      accept o e j ≤ 1) →
    (∑ k ∈ lengths, (A.law H.n).mass (Law.oriented (A.tests H J) k)) ≤
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (A.load j.fork * pathWeight (fun d => A.flow d / A.load (A.tail d)) j.reference *
          (pathWeight (fun d => A.flow d / A.load (A.tail d)) j.alternate *
            (A.flow e / A.load (A.tail e))) * accept o e j) / W) →
    ∀ C B₁ α : ℝ, 0 < C → 0 ≤ B₁ → 0 ≤ α → 0 < β → ((A.law H.n).cap : ℝ)/2 ≤ (lengths.card : ℝ) →
    (L : ℝ) ≤ 2*α*Real.sqrt ((A.law H.n).cap : ℝ) →
    α ≤ b*β*a/(100*C*(B₁+1)) →
    (∑ o ∈ G, (A.load o / W) * ∑ e ∈ cuts o, A.flow e) ≤
      C*(B₁*Real.sqrt ((A.law H.n).cap : ℝ)+1) → False := by
  have hin (v : V) : A.incoming v ≤ A.load v := by
    by_cases h : (Finset.univ.filter (fun e => A.head e = v)).Nonempty
    · exact (conserve v h).le
    · rw [incoming,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      exact (A.pos v).le
  have horder (i : E) : A.tail i < A.head i := by
    rcases lt_trichotomy (A.tail i) (A.head i) with h|h|h
    · exact h
    · have := A.later i
      rw [h] at this
      exact False.elim ((lt_irrefl _) this)
    · exact False.elim ((A.later i).asymm (A.timeOrder _ _ h))
  have hs := A.strictScan H.n H.hn
  have hD := fun z i => (A.all_marks H U z i).trans fit
  have herr := (A.original_budget H J U hbr' (A.subinvariant hin)).trans U.allocation
  exact heat_fork_exclusion A.tail A.head A.load A.flow G lengths L near assignments accept
    ha A.populated horder A.pos A.nonneg hload conserve (A.law H.n) (A.tests H J) B
    hb hβ hu hs hrank (A.edge_branch H J hbranch) (A.data H).mark
    he he' hε hk radius hbr hbr'.le hn hD (by convert herr using 1; ring)
    hj hd hearly hx ht cover

end Graph
end Excursion
