import InterpolationTraceMetric
import InterpolationTracePair

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

variable {R}

lemma vector_charge {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (Y : Fin 3 → I → ℝ) (x : Fin 3 → ℝ) (d t : ℝ)
    (h : ∀ i, |(∑ m, p m*Y i m) - d*x i| ≤ t) :
    d*√(∑ i, x i^2) ≤ (∑ m, p m*√(∑ i, Y i m^2)) + √3*t := by
  have ht := (abs_nonneg _).trans (h 0)
  let q := √(∑ i, x i^2)
  have sq : q^2 = ∑ i, x i^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : q=0
  · change d*q ≤ _
    rw [hz,mul_zero]
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hp _) (Real.sqrt_nonneg _)) (by positivity)
  have pos : 0 < q := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hz)
  let v := fun i => ∑ m, p m*Y i m
  have ht' : d*q^2 - ∑ i, x i*v i ≤ q*(√3*t) := by
    have hc := Real.sum_mul_le_sqrt_mul_sqrt univ x (fun i => d*x i-v i)
    have hh : (∑ i, (d*x i-v i)^2) ≤ 3*t^2 := by
      have he := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sq_abs] at he
      simpa only [sub_sq_comm] using he
    have hh' := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq ht] at hh'
    have z := hc.trans (mul_le_mul_of_nonneg_left hh' pos.le)
    change ∑ i, x i*(d*x i-v i) ≤ q*_ at z
    simp only [mul_sub,sum_sub_distrib] at z
    rw [sq]
    simp only [mul_left_comm (x _) d,←pow_two,←mul_sum] at z
    linarith only [z]
  have inner : ∑ i, x i*v i ≤ q * ∑ m, p m * √(∑ i, Y i m ^2) := by
    unfold v
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun m _ => ?_
    simp only [mul_left_comm (x _) (p m),←mul_sum,mul_left_comm q (p m)]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ x (fun i => Y i m)) (hp m)
  change d*q ≤ _
  apply le_of_mul_le_mul_left _ pos
  linarith only [ht',inner]

def d3 (R : Program N live G) (v w) := √(R.square v w)
lemma d3_nn (R : Program N live G) (v w) : 0 ≤ R.d3 v w := sqrt_nonneg _
lemma d3_sq (R : Program N live G) (v w) : R.d3 v w ^ 2 = R.square v w :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
lemma d3_comm (R : Program N live G) (v w) : R.d3 v w = R.d3 w v := by
  simp only [d3,square,sub_sq_comm (R.Z _ v)]
lemma d3_zero (R : Program N live G) (v) : R.d3 v v = 0 := by simp [d3,square]

namespace Bounds
variable (H : R.Bounds l s P)
include H
lemma flight (g : G) (o : Fin N) :
    R.d3 g.val o ≤ (∑ m, R.graph.kernel (some g) m * R.d3 (R.graph.tip g m) o)
       + √3*R.graph.bill (R.branchFee l) g := by
  let f := fun i v => R.Z i v-R.Z i o
  have h (i) := H.endpoint g (fun _ => True) trivial i
  have he (i) :
      |(∑ m, R.graph.kernel (some g) m * f i (R.graph.tip g m))-1*f i g.val| ≤
        R.graph.bill (R.branchFee l) g := by
    have hh := R.graph.kernel_test g (fun l => R.Z i (R.graph.dest g.val l))
    simp only [Graph.cutMean,Graph.all_path] at h
    simp only [f,mul_sub,sum_sub_distrib,← sum_mul,Graph.kernel_total,one_mul,Graph.tip]
    rw [hh,sub_sub_sub_cancel_right]
    exact h i
  simpa only [f,d3,square,one_mul] using vector_charge _ (R.graph.kernel_pos (some g))
    (fun i m => f i (R.graph.tip g m)) (fun i => f i g.val) 1 _ he

lemma side (g : G) (b : Bool) :
    R.graph.prob g b * R.d3 (R.parent (R.selectedGate g) b) g.val ≤
    (∑ m, R.graph.kernel (some g) m * (if R.graph.tag g (some m) = b then R.d3 (R.graph.tip g m) g.val else 0))
      + √3*R.graph.bill (R.branchFee l) g := by
  let y := R.parent (R.selectedGate g) b
  let X := fun i => R.Z i y - R.Z i g.val
  let Y := fun i m => if R.graph.tag g (some m)=b then R.Z i (R.graph.tip g m)-R.Z i g.val else 0
  have hr (i) : |(∑ m, R.graph.kernel (some g) m * Y i m)-R.graph.prob g b*X i| ≤
      R.graph.bill (R.branchFee l) g := by
    unfold Graph.prob Graph.nextLaw Block.Avg.finite
    rw [sum_mul,←sum_sub_distrib]
    refine le_trans (le_of_eq (congrArg abs ?_)) (H.signed_micro g b i)
    refine sum_congr rfl fun m _ => ?_
    unfold micro Y X y
    by_cases hh : R.graph.tag g (some m) = b <;> simp only [hh,if_true,if_false] <;> ring
  have he (m) : √(∑ i, Y i m^2) =
      if R.graph.tag g (some m)=b then R.d3 (R.graph.tip g m) g.val else 0 := by
    unfold Y; split <;> simp [*,d3,square]
  simpa only [he] using vector_charge _ (R.graph.kernel_pos (some g)) Y X _ _ hr
end Bounds

end Program
end Excursion
