import InterpolationHeatApplication
/-! Specialization of the original ownership inequality with the conditional disk estimate proved for the same two histories. -/

open scoped Classical
open InterpolationReverseFlow InterpolationHeat Real
noncomputable section
namespace InterpolationOrderedPair
variable {I : Type} [Inhabited I]

/-- Direct specialization of the original edge charge to the disk event.
The first moment and all four second moments are computed before restriction. -/
theorem heat_fork_exclusion [Fintype I] {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (load : V → ℝ) (flow : E → ℝ)
    (G : Finset V) (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a) (hG : G.Nonempty) (horder : ∀ e, tail e < head e)
    (hpos : ∀ v, 0 < load v) (hflow : ∀ e, 0 ≤ flow e)
    (hload : ∀ v ∈ G, a ≤ load v)
    (hconserve : ∀ v, (Finset.univ.filter (fun e => head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => head e = v), flow e = load v)
    (P : Law G I) (T : Law.PrefixTests G I) (B : Law.Losses G I)
    {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (ho : P.StrictStart) (hrank : b ≤ P.launchMass T.good)
    (hbranch : ∀ g, T.good g → β ≤ P.branch T.tag g ∧ P.branch T.tag g ≤ 1-β)
    (D : Law.Input ↥G I) {k : ℕ} {ε r br : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/8) (hε : ε ≤ P.clock k) (hk : k ≤ 2*P.cap)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 ≤ br)
    (hn : P.timeStep ≤ r^4/10^8)
    (hD : ∀ z i, √(sqr (fun a => D a z i)) ≤ (r^3/10^8)/2)
    (herr : P.mass (fun x => Law.qualified T x ∧ P.bracketFail D br x) ≤ b*β*(1/64)/2)
    (hj : P.mass B.jump ≤ b*β/32) (hd : P.mass B.drift ≤ b*β/32)
    (hearly : P.mass B.early ≤ b*β/16) (hx : P.mass B.box ≤ b*β/16)
    (ht : P.mass B.exit ≤ b*β/16)
    (cover : ∀ j ∈ lengths, ∀ x, Law.qualified T x → ¬ T.keep j x → (P.attach_disk D B k r).any x) :
    let cuts (o : V) := Finset.univ.filter (fun e => tail e < o ∧ o ≤ head e ∧ near o (head e))
    let traceLength (j : TraceOwnershipPrefix V E) :=
      j.reference.countP (fun e => decide (head e ∈ G))
    let W := ∑ o ∈ G, load o
    (∀ o ∈ G, ∀ e ∈ cuts o, ∀ j ∈ assignments o e,
      j.fork ∈ G ∧ EdgePath tail head j.fork j.reference o ∧
      EdgePath tail head j.fork j.alternate (tail e) ∧ traceLength j ∈ lengths ∧
      (G ∩ (o :: j.reference.reverse.map tail).toFinset ∩
        (tail e :: j.alternate.reverse.map tail).toFinset).card ≤ L ∧
      accept o e j ≤ 1) →
    (∑ k ∈ lengths, P.mass (Law.oriented T k)) ≤
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (load j.fork * pathWeight (fun d => flow d / load (tail d)) j.reference *
          (pathWeight (fun d => flow d / load (tail d)) j.alternate *
            (flow e / load (tail e))) * accept o e j) / W) →
    ∀ C B₁ α : ℝ, 0 < C → 0 ≤ B₁ → 0 ≤ α → 0 < β → (P.cap : ℝ)/2 ≤ (lengths.card : ℝ) →
    (L : ℝ) ≤ 2*α*Real.sqrt (P.cap : ℝ) →
    α ≤ b*β*a/(100*C*(B₁+1)) →
    (∑ o ∈ G, (load o / W) * ∑ e ∈ cuts o, flow e) ≤
      C*(B₁*Real.sqrt (P.cap : ℝ)+1) → False := by
  exact fork_exclusion tail head load flow G lengths L near assignments accept
    ha hG horder hpos hflow hload hconserve P T (P.attach_disk D B k r)
    hb hβ hu ho.1 hrank hbranch (P.bracketFail D br) (by norm_num : (0:ℝ) ≤ 1/64) herr
    (P.fork_heat D T B ho hb hβ hu hrank hbranch he he' hε hk radius hbr hbr' hn hD)
    hj hd hearly hx ht cover

end InterpolationOrderedPair
