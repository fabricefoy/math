import InterpolationTraceFee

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

def Z (i : Fin 3) (v : Fin N) :=
  if i=2 then R.graph.vertical v else R.graph.base v (decide (i=1))

def square (v z : Fin N) := ∑ i, (R.Z i v-R.Z i z)^2

structure Bounds (l : ↥live → ℝ) (s P : ℝ) : Prop where
  scale : 1 ≤ s
  radius : 1 ≤ P
  spread : ∀ v z, R.square v z ≤ (16*P*s)^2
  center : ∀ i j, |R.defect (R.Z i) j| ≤ 32*R.unit*(R.variance j*l j^2)
  step : ∀ j, R.square (R.parent j true) (R.parent j false) ≤ 64*l j^2
  gap : ∀ j, l j^2/64 ≤ R.square (R.parent j true) (R.parent j false)

def factor (P : ℝ) := 64+3*32*P*32
variable {R}

lemma square_formula (R : Program N live G) (v z) :
    R.square v z = sqr (R.graph.base v-R.graph.base z)+(R.graph.vertical v-R.graph.vertical z)^2 := by
  simp [square,Z,Fin.sum_univ_three,sqr]

lemma variance_rule (R : Program N live G) (x : Fin N → ℝ) (i : live) (o : Fin N) :
    -R.defect (fun v => (x v-x o)^2) i =
    R.variance i*(x (R.parent i true)-x (R.parent i false))^2 -
    2*(x i.val-x o)*R.defect x i+(R.defect x i)^2 := by
  unfold defect variance
  ring

namespace Bounds
variable (H : R.Bounds l s P)
include H

lemma diameter (i : Fin 3) (v z) : |R.Z i v-R.Z i z| ≤ 16*P*s := by
  have hs := H.scale
  have hp := H.radius
  exact le_of_sq_le_sq (by rw [sq_abs]; exact le_trans (single_le_sum (f := fun j => (R.Z j v-R.Z j z)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) (H.spread v z)) (by positivity)

lemma local_square (hr : R.unit*s ≤ 1) (v : Fin N) (j : ↥live) :
    -R.defect (fun k => R.square k v) j ≤ factor P * (R.variance j*l j^2) := by
  let d := fun i => R.defect (R.Z i) j
  have row (i) :
      -R.defect (fun k => (R.Z i k-R.Z i v)^2) j ≤
      R.variance j*(R.Z i (R.parent j true)-R.Z i (R.parent j false))^2 +
      32*P*32*(R.variance j*l j^2) := by
    rw [variance_rule]
    have hh : |d i-2*(R.Z i j.val-R.Z i v)| ≤ 32*P*s := by
      have hb := H.diameter i (R.parent j false) j.val
      have hc := H.diameter i (R.parent j true) j.val
      have he := H.diameter i (R.parent j false) v
      have hf := H.diameter i (R.parent j true) v
      have hg := H.diameter i j.val v
      unfold d defect
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hg, mul_le_mul_of_nonneg_left (abs_le.mp he).1
        (sub_nonneg.mpr (R.hi j)),mul_le_mul_of_nonneg_left (abs_le.mp he).2 (sub_nonneg.mpr (R.hi j)),
        mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (R.lo j),mul_le_mul_of_nonneg_left (abs_le.mp hf).2 (R.lo j)]
    have hf := mul_le_mul (H.center i j) hh (abs_nonneg _)
      ((abs_nonneg _).trans (H.center i j))
    rw [← abs_mul] at hf
    have hw := mul_le_mul_of_nonneg_right hr (mul_nonneg (R.variance_nn j) (sq_nonneg (l j)))
    have hp := H.radius
    have ht := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ P)
    unfold d at hf
    linarith only [(abs_le.mp hf).2,ht]
  have h := sum_le_sum (s := univ) fun i _ => row i
  simp only [defect,square,sum_neg_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h ⊢
  have st := mul_le_mul_of_nonneg_left (H.step j) (R.variance_nn j)
  unfold factor
  unfold square at st
  linarith only [h,st]
end Bounds

end Program
end Excursion
