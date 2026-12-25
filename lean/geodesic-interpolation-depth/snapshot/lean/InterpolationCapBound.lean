import InterpolationCapSweep

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

lemma room_price {B : ℝ} (hb : 0 ≤ B) (hp : 1 ≤ P) (hc : 0 < C) :
    6*width C B*(16*P+64*P^2) + P ≤ 10^4 * room P C^2*(B+1) := by
  obtain ⟨one,_,sqP,_,cap,_⟩ := room_contains hp hc
  have P2 : P ≤ P^2 := by nlinarith
  have w : width C B ≤ 2 * room P C * (B+1) := by
    unfold width
    linarith only [cap,one,hb,mul_le_mul_of_nonneg_right one hb]
  have m : 16*P+64*P^2 ≤ room P C := by linarith only [P2,sqP,sq_nonneg P]
  have z : P ≤ room P C := by linarith only [P2,sqP,sq_nonneg P]
  have p : P ≤ room P C^2*(B+1) :=
    z.trans ((show room P C ≤ room P C^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith)))
  have pw := mul_le_mul w m (by positivity) (by positivity)
  linarith only [pw,p,show 0 ≤ room P C^2*(B+1) by positivity]

variable (D : R.Prepared a l s A P u C fan h)
include D
lemma margin_linear (j : live) (hj : j.val ∈ G) :
    margin u P A ^ 2 ≤ R.variance j * l j := by
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  have hq : 0 < probFloor u P (P^2) A := by unfold probFloor; positivity
  have hc : 0 < lengthFloor u P A := by unfold lengthFloor; positivity
  obtain ⟨p,q⟩ := D.cuts.coins j hj
  have var : probFloor u P (P^2) A/2 ≤ R.frac j*(1-R.frac j) := by
    rcases le_total (R.frac j) (1/2) with e|e
    · linarith only [mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ 1-R.frac j) (R.lo j),p]
    linarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (R.hi j)),q]

  have ht := mul_le_mul var (D.cuts.lower j hj) hc.le
    (mul_nonneg (R.lo j) (sub_nonneg.mpr (R.hi j)))
  have m := margin_pos hu hp ha
  have t := mul_le_of_le_one_right m.le (margin_le hu hp ha)
  rw [←sq] at t
  refine t.trans ?_
  unfold margin variance
  linarith only [ht,mul_pos hq hc]

lemma diag_bound : margin u P A ^ 2 * arrivals R ≤ P*s := by
  refine (mul_le_mul_of_nonneg_left (arrivals_le D.S) (sq_nonneg _)).trans
    (le_trans ?_ D.budget.pair)
  rw [mul_sum,←chosen_sum R (fun v => margin u P A ^ 2 * R.visits v ^ 2)]
  apply sum_le_sum
  intro j _
  have hv := R.positive j.val
  split
  · rename_i hj
    have h₁ := mul_le_mul_of_nonneg_right (D.margin_linear j hj) (sq_nonneg (R.visits j.val))
    unfold pairCost linear
    linarith only [h₁]
  unfold pairCost linear variance
  have hq := R.lo j
  have hh := sub_nonneg.mpr (R.hi j)
  have hl := D.budget.length j
  positivity

/-- The launch denominator and normalized crossing flows use the same visits. -/
lemma integrated_capacity {B : ℝ} (hB : 0 < B) :
    scaledCut R B s ≤ allowance fan P C u A * (B+1) := by
  have hs := D.budget.scale
  have hp := D.chart.radius
  have hd := D.floor_pos
  have hg := margin_pos D.budget.fee hp D.budget.mult
  have hw := R.graph.positive
  have hk := room_price hB.le hp D.budget.cap
  have hh : margin u P A ^ 2 * (offFlow D.S B + arrivals R) ≤ 10^4*room P C^2*(B+1)*s := by
    linarith only [D.off_bound hB.le,D.diag_bound,mul_le_mul_of_nonneg_right hk hs.le]
  rw [scaledCut_split D.S hB,div_mul_eq_mul_div,allowance,div_mul_eq_mul_div,
    div_le_div_iff₀ hw (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ launchFloor fan C * s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left D.mass (show 0 ≤ 10^4*room P C^2*(B+1) by positivity)
  linarith only [h₁,h₂]

lemma selected_capacity (U : R.graph.Selected b β br r) (size : U.c = allowance fan P C u A)
    {B : ℝ} (hB : 0 < B) : scaledCut R B s ≤ U.c * (B+1) := by
  rw [size]
  exact D.integrated_capacity hB

end Excursion.Program.Prepared
