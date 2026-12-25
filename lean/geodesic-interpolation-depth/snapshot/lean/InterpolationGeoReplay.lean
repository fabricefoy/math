import InterpolationGeoPrune
import InterpolationGeoChord

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open ReplayFlow JoinInstruction
open scoped unitInterval
variable {N : ℕ} {L : Finset (Fin N)}

namespace Tape
variable {M : Type} [MetricSpace M] {D : Tape N L} {g : Interpolation M} {z : Fin N → M}

open KKM.OscillatoryMetric
variable {i₀ : Fin N} {w : Fin N → ℝ}

lemma Trim.evaluation (S : D.Trim i₀ w) (hs : EndpointSpeed g) (h : D.Realizes g z) :
    S.tape.Realizes g (z ∘ S.idV) := by
  intro i
  obtain ⟨j,hj,ht,hl,hr⟩ := S.label i
  simp only [Function.comp_apply,ht,hj,h j]
  rcases hl with e|e
  · rw [e]
    rcases hr with f|f
    · rw [f]
    · rw [f]
      exact (dist_eq_zero.mp (by rw [(hs _ _ _).1]; simp)).trans
        (dist_eq_zero.mp (by rw [(hs _ _ _).1]; simp)).symm
  have hr' := hr.resolve_right (by simp [e])
  rw [hr',e]
  exact (dist_eq_zero.mp (by rw [(hs _ _ _).2]; simp)).trans
    (dist_eq_zero.mp (by rw [(hs _ _ _).2]; simp)).symm

lemma Trim.size (S : D.Trim i₀ w) : S.L'.card ≤ L.card := by
  apply card_le_card_of_injOn S.idV
  · intro i hi; exact (S.live i).mp hi
  exact S.mono.injective.injOn

lemma Balance.unique {w' : Fin N → ℝ} (h : D.Balance i₀ w) (h' : D.Balance i₀ w') : w=w' := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [h i,h' i]
    congr 1
    apply sum_congr rfl
    intro j _
    rcases le_or_gt i j.val with e|e
    · rw [D.forward j i e,mul_zero,mul_zero]
    rw [ih _ e]

/-- Pair, radius and all scalar tests use a single visit vector. -/
theorem Balance.pair (h : D.Balance i₀ w) (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (hz : D.Realizes g z) (o : M) {B : ℝ}
    (hb : ∀ v, dist (z v) o ≤ B) :
    (∑ i : L, w i.val^2*D.tau i*D.chord z i) ≤ B := by
  obtain ⟨w',_,h',hp⟩ := D.expand hc hs hz i₀ o hb
  rwa [h.unique h']

variable (D : Tape N L) (z : Fin N → M)
def span (δ : ℝ) (i : L) := D.chord z i/δ

def marked (w : Fin N → ℝ) (δ s A P E u C : ℝ) : Finset (Fin N) :=
  L.filter fun v => ∀ i : L, i.val = v →
    min 1 (u^2/(P*A)) ≤ D.span z δ i ∧ D.span z δ i ≤ C ∧
    min 1 (4*u/(C*A)) ≤ s*w v ∧ w v*s ≤ 1+P/u ∧
    min (1/4) (u^3/(P*E*A)) ≤ (D.op i).fraction.val ∧
    min (1/4) (u^3/(P*E*A)) ≤ 1-(D.op i).fraction.val

variable (q : Fin N → X) (w : Fin N → ℝ) {δ : ℝ} (hd : 0 < δ)
variable {G : Finset (Fin N)}

def replay (hd : 0 < δ) (hw : ∀ v, 0 < w v) (hG : G ⊆ L) (hn : G.Nonempty) : Program N L G where
  selected := hG
  present := hn
  parent j b := if b then (D.op j).right else (D.op j).left
  later j b := by split; exact D.right _; exact D.left _
  frac j := (D.op j).fraction
  lo j := (D.op j).fraction.property.1
  hi j := (D.op j).fraction.property.2
  visits := w
  positive := hw
  coord i b := if b then q i 1 else q i 0
  height i := q i 2
  unit := δ
  hu := hd

variable {D q z w} {hd : 0 < δ}
variable {s A P E u C : ℝ} {hw : ∀ v, 0 < w v} {hG : G ⊆ L} {hn : G.Nonempty}

theorem replay_flow (h : D.Balance i₀ w) (v) :
    w v = (if v=i₀ then 1 else 0) + (D.replay q w hd hw hG hn).graph.incoming v := by
  rw [h v]; congr 1
  simp only [Graph.incoming, Program.graph, sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  apply sum_congr rfl
  intro i _
  simp [Program.edgeLoad,Program.child,replay,kernel,mean,Program.mix]
  split_ifs <;> ring

structure Recipe (D : Tape N L) (δ s A P u C : ℝ) : Prop where
  hp : 0 < P
  ht : 0 < δ
  hs : 1 ≤ s
  ha : 0 < A
  hu : 0 < u
  count : (L.card : ℝ) ≤ A*s^3
  cap : 1+P^2/u ≤ C

variable {o : M}

theorem make_band (bal : D.Balance i₀ w) (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (hz : D.Realizes g z) (hb : ∀ i, dist (z i) o ≤ P*(δ*s))
    (F : D.Recipe δ s A P u C)
    (keep : D.marked z w δ s A P (P^2) u C ⊆ G) :
    (D.replay q w hd hw hG hn).Band (D.span z δ) s A P (P^2) u C := by
  have hP := F.hp
  have hm := F.hu
  have hC := F.cap
  have hp := F.hs
  have hC' : 0 < C := by linarith [show 0 < P^2/u by positivity]
  have hn' : ∀ i, 0 ≤ w i := fun i => (hw i).le
  refine ⟨by linarith,F.ha,hP,by positivity,hm,hC',fun i => div_nonneg (show 0 ≤ D.chord z i from dist_nonneg) hd.le,F.count,?_,?_,?_,?_⟩
  · have hx := bal.pair hc hs hz o hb
    apply le_trans (b := (∑ i : L, w i.val^2*D.tau i*D.chord z i)/δ)
    · rw [sum_div]
      exact le_of_eq (sum_congr rfl fun i _ => by
        simp only [Program.pairCost,Program.linear,Program.variance,replay,tau,span]; ring)
    rw [div_le_iff₀ hd]; linarith only [hx]
  · have hx := bal.energy hn' hc hz o hb
    apply le_trans (b := (∑ i : L, w i.val *D.tau i*D.chord z i^2)/δ^2)
    · rw [sum_div]
      exact le_of_eq (sum_congr rfl fun i _ => by
        simp only [Program.cost,Program.linear,Program.variance,replay,tau,span]; ring)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx,sq_nonneg (dist (z i₀) o)]
  · rw [div_le_iff₀ hC']
    linarith [ (div_le_iff₀ hm).mp (show P^2/u ≤ C-1 by linarith)]
  intro i i₁ i₂ i₃ i₄ i₅ i₆
  apply keep
  refine mem_filter.mpr ⟨i.property,?_⟩
  rintro j h
  have : j = i := Subtype.ext h
  subst j
  exact ⟨i₃,i₁,i₆,i₂,i₄,i₅⟩

end Tape
end Witness
end Excursion
