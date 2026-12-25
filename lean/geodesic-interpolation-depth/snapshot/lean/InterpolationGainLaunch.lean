import InterpolationGainMomentum

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

/-- Visit-weighted sum on G, extended by zero to the original gates. -/
def paid (g : live) := if g.val ∈ G then R.visits g.val * R.signed g else 0

lemma exact_launch (s : ℝ) :
    (R.graph.totalLoad/s^2)*R.graph.launch.E (Graph.signalY (R.witnessSignal R.Kgood)) =
      (∑ g : live, R.paid g) / s^2 := by
  have eqn : (∑ g : live, R.paid g) =
      ∑ g : G, R.graph.load g.val * Graph.signalY (R.witnessSignal R.Kgood) g := by
    simp only [paid,←sum_filter]
    symm
    apply sum_bij (fun g _ => R.selectedGate g)
    · intro g _
      exact mem_filter.mpr ⟨mem_univ _,g.property⟩
    · intro i _ j _ h; exact Subtype.ext (congrArg (fun g : ↥live => g.val) h)
    · intro g hg
      exact ⟨⟨g.val,(mem_filter.mp hg).2⟩,mem_univ _,rfl⟩
    · intro g _
      rw [Graph.signalY,(R.delta_at g).2]
      rfl
  rw [eqn]
  change _*(∑ g : G, R.graph.load g.val / R.graph.totalLoad *
    Graph.signalY (R.witnessSignal R.Kgood) g) = _
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro g _
  have hw := R.graph.positive
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel₀ _ hw.ne']

namespace Source
variable {R} {a s A P E u C : ℝ} {l : ↥live → ℝ}
variable (D : R.Source a l) (B : R.Band l s A P E u C)
include D B

lemma charge (hl : ∀ g : ↥live, R.unit*l g ≤ 1)
    (hc : ∀ g : ↥live, g.val ∈ G → l g ≤ C) :
    (∑ g : live, R.visits g.val * R.defect (R.corrected a) g) ≤
      (∑ g, R.momentum a l g) + (∑ g, R.paid g) +
        100*(1+C)*R.unit*(E*s^2) + 64*(5*u*s^2) := by
  have ht := R.hu
  have hC := B.cap
  apply le_trans _ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left B.energy
    (show 0 ≤ 100*(1+C)*R.unit by positivity))) (mul_le_mul_of_nonneg_left B.discarded
      (by norm_num : (0:ℝ) ≤ 64)))
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  have hw := R.positive g.val
  have htau := R.variance_nn g
  have hglen := B.length g
  have hx : 0 ≤ 100*(1+C)*R.unit*R.cost l g := by unfold cost linear; positivity
  let M := (D.chord g).lam-R.frac g
  let z := R.corrected a (R.parent g true)-R.corrected a (R.parent g false)
  have hm : R.visits g.val*(M*z) ≤ R.momentum a l g := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hw.le).trans
    rw [abs_mul]
    unfold momentum linear
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.chord g).shift
      (abs_nonneg z)) hw.le]
  rw [(D.chord g).heightEq,mul_add,paid]
  change R.visits g.val*(M*z) + R.visits g.val*(D.chord g).sine ≤ _
  by_cases hg : g.val ∈ G
  · rw [if_pos hg,if_pos hg]
    have h := (le_abs_self _).trans ((D.chord g).affine_error (B.length _) (hc g hg))
    unfold cost linear
    linarith only [hm,mul_le_mul_of_nonneg_left h hw.le]
  · rw [if_neg hg,if_neg hg]
    have h := (le_abs_self _).trans ((D.chord g).coarse (B.length _) (hl g))
    unfold cost linear at hx ⊢
    linarith only [hm,hx,mul_le_mul_of_nonneg_left h hw.le]

/-- The signed launch inequality with the original budgets. All heights in
the proof are divided by aT³ and the final expectation is divided by s². -/
theorem launch_gain {D₁ fan h : ℝ}
    (hd : 1 ≤ D₁) (energy : E = D₁^2)
    (hr : R.unit*s ≤ 1)
    (hF : ∀ v, |R.corrected a v| ≤ (100*E+1)*s^2)
    (hl : ∀ g : ↥live, R.unit*l g ≤ 1)
    (hc : ∀ g : ↥live, g.val ∈ G → l g ≤ C)
    (output : fan*s^2/2 ≤ R.height D.out / (a*R.unit^3))
    (hs : 1 ≤ s) (hsmall : 8 ≤ fan*s^2)
    (radius : 16*D₁*(32*D₁+2)*(100*E+1)*(R.unit*s) ≤ fan/16)
    (scale : 1600*(1+C)*E ≤ fan*s)
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) :
    h ≤ (R.graph.totalLoad/s^2)*R.graph.launch.E (Graph.signalY (R.witnessSignal R.Kgood)) := by
  have hs' := B.scale
  have he := B.energyPos
  have ht := R.hu
  have hc' := B.cap
  have error : 100*(1+C)*R.unit*(E*s^2) ≤ fan*s^2/16 := by
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1600*(1+C)*E*s by positivity),
      mul_le_mul_of_nonneg_right scale hs'.le]
  rw [R.exact_launch, le_div_iff₀ (by positivity)]
  linarith only [D.height_floor, D.charge B hl hc, D.global_momentum B hd energy hr hF hs,
    output,hsmall,error,mul_le_mul_of_nonneg_right radius (sq_nonneg s),
    mul_le_mul_of_nonneg_right fee (sq_nonneg s),mul_le_mul_of_nonneg_right target (sq_nonneg s)]

end Source
end Program
end Excursion
