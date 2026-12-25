import InterpolationRankBudget
import InterpolationMarkProgram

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

/-- The height argument supplies the launch mass for the very same law. -/
theorem height_fork {b β br r : ℝ} (U : A.Selected b β br r) (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hload : ∀ v ∈ G, a ≤ A.load v)
    (conserve : ∀ v, (Finset.univ.filter (fun e => A.head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => A.head e = v), A.flow e = A.load v)
    (B : Law.Losses G A.Mark)
    (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (S : Signal (G := G)) {θ h E₀ E₁ η u : ℝ}
    (data : A.LaunchData S U θ h E₀ E₁ η u)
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
  exact A.scale_fork J U lengths L near assignments accept ha hload conserve B
    hb hβ hu (A.launch_rank S U data) hbranch he he' hε hk radius hbr hbr' hn
    hj hd hearly hx ht cover

end Graph

namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

/-- The two original edge labels distinguish the parents even if they coincide. -/
def witnessSignal (K : G → ℝ) : Graph.Signal (G := G) where
  xi g a := R.unit⁻¹ • (R.coord (R.parent (R.selectedGate g) a) - R.coord g.val)
  K := K
  phase g := Real.cos (R.coord g.val false / R.unit)

lemma prob_right (g : G) : R.graph.prob g true = R.frac (R.selectedGate g) := by
  apply Eq.trans _ (R.sampled_branch g 0)
  simp [Graph.prob,Graph.nextLaw,Block.Avg.finite,Law.branch,Graph.law,Graph.state]

lemma parent_factor (g : G) :
    R.graph.tau g = (1-R.frac (R.selectedGate g))*R.frac (R.selectedGate g) := by
  have hh := R.graph.prob_add g
  rw [R.prob_right] at hh
  rw [Graph.tau,R.prob_right]
  rw [show R.graph.prob g false = 1-R.frac (R.selectedGate g) by linarith]

lemma cosine_cap (K : G → ℝ) (g : G) : |(R.witnessSignal K).phase g| ≤ 1 :=
  Real.abs_cos_le_one _

/-- The launch test on the finite program uses the original parent displacements. -/
theorem program_rank (K : G → ℝ) {b β br r θ h E₀ E₁ η u : ℝ}
    (U : R.graph.Selected b β br r)
    (data : R.graph.LaunchData (R.witnessSignal K) U θ h E₀ E₁ η u) :
    b ≤ R.graph.yesMass U.level :=
  R.graph.launch_rank _ U data

end Program
end Excursion

