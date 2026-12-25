import InterpolationOwnerAssign
import InterpolationGeoPhysical

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2200000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}
variable (D : R.Prepared a l s A P u C fan h)

def nearby (R : Program N live G) (B : ℝ) (o v : Fin N) := decide (R.d3 o v < B)

lemma half_boxes (R : Program N live G) {B : ℝ} (hB : 0 < B) (g : G) (v w : Fin N)
    (p : R.square v g.val < B^2/4) (q : R.square w g.val < B^2/4) :
    nearby R B v w := by
  apply decide_eq_true
  have half (y : Fin N) (h : R.square y g.val < B^2/4) : R.d3 y g.val < B/2 := by
    rw [← R.d3_sq] at h
    nlinarith
  have t := R.triangle3 v g.val w
  rw [R.d3_comm g.val w] at t
  linarith only [t,half v p,half w q]

private lemma in_filter {ι : Type} {p : ι → Prop} {dec : DecidablePred p}
    {t : Finset ι} {i : ι} (h : i ∈ @Finset.filter ι p dec t) : p i :=
  (mem_filter.mp h).2

/-- The first vertex has no incoming edge. Positive visits force the unit
source there, so every head of an edge has exact incoming balance. -/
lemma incoming_exact (S : R.Source a l) (v : Fin N)
    (h : ∃ e, R.graph.head e = v) :
    R.graph.incoming v = R.graph.load v := by
  let z : Fin N := ⟨0,by have := S.out.isLt; omega⟩
  have first (w : Fin N) : z ≤ w := Nat.zero_le w.val
  have empty : R.graph.incoming z = 0 := by
    apply sum_eq_zero
    intro e he
    have step := R.graph.strict_edge e
    rw [in_filter he] at step
    exact (not_lt_of_ge (first _) step).elim
  have bal := S.balance z
  rw [empty,add_zero] at bal
  have out : z = S.out := by
    split at bal
    · assumption
    exact ((R.positive z).ne' bal).elim
  obtain ⟨e,he⟩ := h
  have step := R.graph.strict_edge e
  rw [he] at step
  have later := (first _).trans_lt step
  rw [out] at later
  change _ = R.visits v
  rw [S.balance v,if_neg later.ne',zero_add]

lemma chosen_load {M : Type} [MetricSpace M] (T : Witness.Tape N live) (z : Fin N → M)
    (w : Fin N → ℝ) (δ s A P u C : ℝ) (v : Fin N)
    (hv : v ∈ Witness.Plateau.chosen T z w δ s A P u C) :
    min 1 (4*u/(C*A)) ≤ s*w v := by
  obtain ⟨mem,test⟩ := mem_filter.mp hv
  exact (test ⟨v,mem⟩ rfl).2.2.1

def scaledCut (R : Program N live G) (B s : ℝ) :=
  ∑ o ∈ G, (R.visits o / R.graph.totalLoad) *
    ∑ e ∈ R.graph.crossingSet (nearby R B) o, s * R.edgeLoad e

lemma scale_cut (R : Program N live G) (B s : ℝ) (a₀ : ℝ) (L : ℕ) :
    ((L:ℝ)/(a₀/s)) * R.graph.cutFlow (nearby R B) =
    ((L:ℝ)/a₀) * scaledCut R B s := by
  have eq : scaledCut R B s = s * R.graph.cutFlow (nearby R B) := by
    unfold scaledCut Graph.cutFlow
    rw [mul_sum]
    exact sum_congr rfl fun o _ => by rw [← mul_sum,mul_left_comm]; rfl
  rw [eq,div_div_eq_mul_div]
  ring

include D
theorem original_ownership (U : R.graph.Selected b β br r)
    (launch : R.graph.LaunchData (R.witnessSignal R.Kgood) U θ h (4*P^2) E₁ (5*u) u₀)
    (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A)
    (size : U.c = allowance fan P C u A)
    (hb : 0 < b) (hβ : 0 < β) (coin : β ≤ probFloor u P (P^2) A)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (mesh : (R.graph.law U.n).timeStep ≤ r^4/10^8)
    {J m : ℕ} (hj : 0 < J) {d : ℝ} (hn : U.n = J*m)
    (selected : R.graph.score hj m U.rho + R.graph.largeCost J m U.rho +
      R.graph.adverse J m U.rho ≤ d)
    (small : d ≤ (b*β/16)/4)
    (center : U.t ≤ (b*β/16)*r*√U.ell/8)
    (mass : (U.n:ℝ)/R.graph.totalLoad ≤ (b*β/16)/2)
    (L : ℕ) (hl : 0 < L) {B : ℝ} (hB : 0 < B)
    (cost : U.c * (√(⌈ε*U.n⌉₊:ℝ)+(⌈ε*U.n⌉₊:ℝ)/s)/L ≤ b*β/16)
    (width : 8*U.n*U.c/B^2 ≤ b*β/16)
    {a₀ : ℝ} (positive : 0 < a₀) (floor : ∀ v ∈ G, a₀ ≤ s*R.visits v) :
    let F := fun (g : G) v => R.square v g.val
    let massSum := ∑ k ∈ Graph.lengths U.level,
      (R.graph.law U.n).mass (R.graph.ordered F (B^2/4) U.level L k)
    5*b*β*U.n/32 ≤ massSum ∧ massSum ≤ ((L:ℝ)/a₀) * scaledCut R B s := by
  obtain ⟨_,low⟩ := D.prefix_acceptance U launch hc hu ha size hb hβ coin he he' radius
    hbr hbr' mesh hj hn selected small center mass L hl hB cost width
  have hs := D.budget.scale
  have raw (v : Fin N) (hv : v ∈ G) : a₀/s ≤ R.graph.load v :=
    (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact floor v hv)
  rw [← scale_cut]
  exact ⟨low,R.graph.ownership (fun g v => R.square v g.val) _ U.level L (nearby R B)
    (half_boxes R hB) (div_pos positive hs) raw (fun v h => incoming_exact D.S v (by
      obtain ⟨e,he⟩ := h
      have hz := in_filter he
      exact ⟨e,hz⟩))⟩

end Excursion.Program.Prepared
