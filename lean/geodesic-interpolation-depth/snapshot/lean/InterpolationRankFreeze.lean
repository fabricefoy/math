import InterpolationRankTransverse

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}

open Launch
namespace Graph
variable (A : Graph G E)

variable (S : Signal (G := G)) {b β br r : ℝ} (U : A.Selected b β br r)

def weightLine (q : G → Pt) (θ : ℝ) (g : G) :=
  if A.thinRoot U g then slope θ (q g) else 0

def advancePhase (v : Option G) := ext0 S.phase v - A.step (ext0 S.phase) v

def phasePay (q : G → Pt) (θ : ℝ) (z : A.Past × Fin U.n) :=
  A.weightLine U q θ z.1.1 * A.advancePhase S (A.now z)

lemma unit_line {θ : ℝ} (ht : 0 < θ) (q : G → Pt) (hq : ∀ v, sqr (q v) = 1) (g : G) :
    |A.weightLine U q θ g| ≤ θ⁻¹ := by
  unfold weightLine;split
  · exact slope_bound ht (hq _)
  · simpa using (inv_nonneg.mpr ht.le)

theorem frozen_phase {θ C : ℝ} (hc : 1 ≤ C) (hp : ∀ g, |S.phase g| ≤ C)
    (ht : 0 < θ) (q : G → Pt) (hq : ∀ v, sqr (q v) = 1) :
    (A.clockLaw U.hn).E (A.phasePay S U q θ) ≤ 2*θ⁻¹*C/(U.n:ℝ) := by
  have bound (g : G) : (A.words U.n (some g)).E (fun w =>
      (Avg.uniform U.n U.hn).E (fun i => A.phasePay S U q θ ((g,w),i))) ≤ 2*θ⁻¹*C/(U.n:ℝ) := by
    let F := A.advancePhase S
    have eq (w : List A.Mark) :
        (Avg.uniform U.n U.hn).E (fun i => A.phasePay S U q θ ((g,w),i)) =
        A.weightLine U q θ g * A.tick U.n F (g,w) := by
      simp only [phasePay]
      rw [Avg.mul]
      simp [now,tick,Avg.uniform,Avg.finite,← mul_sum,Fin.sum_univ_eq_sum_range,F]
      exact Or.inl (Or.inl (Fin.sum_univ_eq_sum_range (fun i => F (A.here (g,w) i)) U.n))
    simp_rw [eq,Avg.mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (A.unit_line U ht q hq g) (A.phase_tick S g U.hn hp hc)
      (abs_nonneg _) (by positivity)).trans (by apply le_of_eq;ring)
  exact (A.launch.mono bound).trans (A.launch.scalar _).le

lemma energy_nn (g : G) : 0 ≤ A.energyV S g := mul_nonneg (A.tau_nn g) (sqr_nonneg _)

lemma ray_estimate {θ a : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1) (ha : 0 < a)
    (q : G → Pt) (hq : ∀ g, sqr (q g) = 1)
    (hk : ∀ g, |S.K g| ≤ A.tau g*|diffV S g false|/2) (z : A.Past × Fin U.n) :
    ext0 (signalY S) (A.now z) ≤
      (θ/2+a)*ext0 (A.energyV S) (A.now z) + ((θ⁻¹)^2/(16*a))*A.minor S U q z +
      θ⁻¹*ext0 (A.phaseErr S) (A.now z) + A.phasePay S U q θ z +
      |ext0 (signalY S) (A.now z)| * chance (¬ A.thinRoot U z.1.1) := by
  have ht0 : 0 ≤ θ⁻¹ := by positivity
  unfold phasePay minor weightLine
  cases A.now z with
  | none =>
    simp [ext0,advancePhase,step_dead]
  | some g =>
    simp only [ext0,Option.elim_some]
    by_cases h : A.thinRoot U z.1.1
    · rw [if_pos h, if_pos h,chance,if_neg (not_not.mpr h)]
      have hh := residual (diffV S g) ht ht' (hq z.1.1) (A.tau_nn g) (hk g)
      let x := diffV S g
      let y := Launch.proj (q z.1.1) x
      have hq' : θ⁻¹ * (A.tau g*size x*|y|)/2 ≤
          a*A.energyV S g + ((θ⁻¹)^2/(16*a))*A.minorV S (q z.1.1) g := by
        unfold energyV minorV
        change _ ≤ a*(A.tau g*sqr x) + ((θ⁻¹)^2/(16*a))*(A.tau g*y^2)
        rw [← size_sq,← sq_abs y]
        rw [← sub_nonneg]
        convert div_nonneg (mul_nonneg (A.tau_nn g)
          (sq_nonneg (4*a*size x-θ⁻¹*|y|))) (show 0 ≤ 16*a by positivity) using 1
        field_simp
        ring_nf
        rw [sq_abs]
      have hc := (abs_mul (slope θ (q z.1.1))
        (S.K g*x false - A.advancePhase S (some g))).le.trans
          (mul_le_mul_of_nonneg_right (slope_bound ht (hq z.1.1)) (abs_nonneg _))
      change _ ≤ θ⁻¹*A.phaseErr S g at hc
      change _ ≤ θ*(A.energyV S g)/2 + θ⁻¹ * (A.tau g*size x*|y|)/2 at hh
      change S.K g*x true ≤ _
      change |S.K g*(x true-slope θ (q z.1.1)*x false)| ≤ _ at hh
      linarith only [hq', (le_abs_self _).trans hc, (le_abs_self _).trans hh]
    · rw [if_neg h,if_neg h,chance,if_pos h]
      linarith [le_abs_self (signalY S g),mul_nonneg (by positivity : 0 ≤ θ/2+a) (A.energy_nn S g),
        mul_nonneg ht0 (show 0 ≤ A.phaseErr S g from abs_nonneg _)]
