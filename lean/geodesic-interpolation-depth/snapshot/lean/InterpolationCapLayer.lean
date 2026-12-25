import InterpolationCapKernel

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

variable (D : R.Prepared a l s A P u C fan h)
include D
lemma big_axis (j : live) (hj : j.val ∈ G) :
    ∃ i, lengthFloor u P A / 16 ≤ |R.Z i (R.parent j true)-R.Z i (R.parent j false)| := by
  by_contra! hq
  let d := fun i => R.Z i (R.parent j true)-R.Z i (R.parent j false)
  have sm : (∑ i, (d i)^2) ≤ ∑ _i : Fin 3, (lengthFloor u P A /16)^2 :=
    sum_le_sum fun i _ => sq_le_sq.mpr ((hq i).le.trans (le_abs_self _))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sm
  change R.square _ _ ≤ _ at sm
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  have hc : 0 < lengthFloor u P A := by unfold lengthFloor; positivity
  linarith only [D.chart.gap j,sm,sq_pos_of_pos hc,pow_le_pow_left₀ hc.le (D.cuts.lower j hj) 2]

lemma gapped (j : live) (hj : j.val ∈ G) :
    ∃ i, margin u P A ≤ R.frac j*(1-R.frac j)*
        |R.Z i (R.parent j true)-R.Z i (R.parent j false)| := by
  obtain ⟨i,hi⟩ := D.big_axis j hj
  refine ⟨i,?_⟩
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  have hq : 0 < probFloor u P (P^2) A := by unfold probFloor;positivity
  have hc : 0 < lengthFloor u P A := by unfold lengthFloor;positivity
  obtain ⟨p,q⟩ := D.cuts.coins j hj
  have var : probFloor u P (P^2) A/2 ≤ R.frac j*(1-R.frac j) := by
    rcases le_total (R.frac j) (1/2) with e|e
    · linarith only [mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ 1-R.frac j) (R.lo j),p]
    linarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (R.hi j)),q]
  unfold margin
  refine le_trans ?_ (mul_le_mul var hi (by positivity) (mul_nonneg (R.lo j) (sub_nonneg.mpr (R.hi j))))
  linarith only [mul_pos hq hc]

lemma center_inside {B : ℝ} (j : live) (hj : j.val ∈ G) (v : Fin N) (hv : nearby R B j.val v) (i) :
    |(1-R.frac j)*R.Z i (R.parent j false)+R.frac j*R.Z i (R.parent j true)-R.Z i v|
      + margin u P A/2 ≤ B+(8*C+1) := by
  have hp := D.chart.radius
  have hu := D.budget.fee
  have ha := D.budget.mult
  have hm := margin_le hu hp ha
  have nn := R.lo j
  have hh := R.hi j
  have small : R.d3 j.val v < B := of_decide_eq_true hv
  have coord (x y) : |R.Z i x-R.Z i y| ≤ R.d3 x y := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f:=fun k => (R.Z k x-R.Z k y)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hc := D.budget.cap
  have launch := abs_le.mp (D.chart.center i j)
  have z := abs_le.mp ((coord j.val v).trans small.le)
  have fi := mul_le_mul_of_nonneg_left
    (show R.unit*l j^2 ≤ C by
      linarith only [mul_le_mul_of_nonneg_right (D.edge j) (D.budget.length j), D.cuts.upper j hj]) (R.variance_nn j)
  have smallT := mul_le_mul_of_nonneg_right (R.variance_cap j) hc.le
  have vcap : 0 ≤ R.unit := R.hu.le
  unfold defect at launch
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [fi,smallT,launch.1,launch.2,z.1,z.2,hm]

end Excursion.Program.Prepared
