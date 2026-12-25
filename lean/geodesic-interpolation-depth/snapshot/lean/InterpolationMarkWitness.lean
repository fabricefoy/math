import InterpolationMarkFork
import InterpolationMarkPast

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)


variable [Fintype V] (J : A.Events)


variable {b β br r : ℝ}

theorem excursion_bounds (U : A.Selected b β br r) (hb : 0 < br)
    (hi : ∀ v, A.incoming v ≤ A.load v) :
    let H := U.level
    let P := A.law H.n
    let D := (A.data H).mark
    P.StrictStart ∧
    (∀ z i, √(sqr (fun a => D a z i)) ≤ (r^3/10^8)/2) ∧
    P.mass (fun x => Law.qualified (A.tests H J) x ∧ P.bracketFail D br x) ≤
      2*U.p + 8*U.rho*U.t/(U.ell*br) ∧
    2*U.p + 8*U.rho*U.t/(U.ell*br) ≤ b*β/128 := by
  exact ⟨A.strictScan _ U.hn,fun z i =>
    (A.all_marks _ (U.calibrated hb) z i).trans (U.halves hb).1,
    A.original_budget _ J (U.calibrated hb) hb (A.subinvariant hi), U.arithmetic hb⟩

/-- The one-history inputs enter the original ownership inequality at
the same index, with the frame computed from the finite past. -/
theorem scale_fork {b β br r : ℝ} (U : A.Selected b β br r) (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hload : ∀ v ∈ G, a ≤ A.load v)
    (conserve : ∀ v, (Finset.univ.filter (fun e => A.head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => A.head e = v), A.flow e = A.load v)
    (B : Law.Losses G A.Mark)
    (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (hrank : b ≤ A.yesMass U.level)
    (hbranch : ∀ g, U.level.good g → β ≤ A.splitMass g ∧ A.splitMass g ≤ 1-β)
    {k : ℕ} {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/8) (hε : ε ≤ (A.law U.level.n).clock k) (hk : k ≤ 2*(A.law U.level.n).cap)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (hn : (A.law U.level.n).timeStep ≤ r^4/10^8)
    (hj : (A.law U.level.n).mass B.jump ≤ b*β/32) (hd : (A.law U.level.n).mass B.drift ≤ b*β/32)
    (hearly : (A.law U.level.n).mass B.early ≤ b*β/16) (hx : (A.law U.level.n).mass B.box ≤ b*β/16)
    (ht : (A.law U.level.n).mass B.exit ≤ b*β/16)
    (cover : ∀ j ∈ lengths, ∀ x, Law.qualified (A.tests U.level J) x → ¬ (A.tests U.level J).keep j x → ((A.law U.level.n).attach_disk (A.data U.level).mark B k r).any x) :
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
    (∑ k ∈ lengths, (A.law U.level.n).mass (Law.oriented (A.tests U.level J) k)) ≤
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (A.load j.fork * pathWeight (fun d => A.flow d / A.load (A.tail d)) j.reference *
          (pathWeight (fun d => A.flow d / A.load (A.tail d)) j.alternate *
            (A.flow e / A.load (A.tail e))) * accept o e j) / W) →
    ∀ C B₁ α : ℝ, 0 < C → 0 ≤ B₁ → 0 ≤ α → 0 < β → ((A.law U.level.n).cap : ℝ)/2 ≤ (lengths.card : ℝ) →
    (L : ℝ) ≤ 2*α*Real.sqrt ((A.law U.level.n).cap : ℝ) →
    α ≤ b*β*a/(100*C*(B₁+1)) →
    (∑ o ∈ G, (A.load o / W) * ∑ e ∈ cuts o, A.flow e) ≤
      C*(B₁*Real.sqrt ((A.law U.level.n).cap : ℝ)+1) → False := by
  exact A.witness_fork U.level J lengths L near assignments accept ha hload conserve B
    hb hβ hu hrank hbranch he he' hε hk radius hbr hbr' hn
    (U.calibrated hbr') (U.halves hbr').1 hj hd hearly hx ht cover

end Graph
end Excursion
