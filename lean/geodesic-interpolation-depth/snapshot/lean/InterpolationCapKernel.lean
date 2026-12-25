import InterpolationCapLens

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

open MeasureTheory

lemma lens_even (M z : ℝ) : lensAt M (-z) = lensAt M z := by
  have e := intervalIntegral.integral_comp_neg (a := -M) (b := M)
    (fun x : ℝ => |z+x|)
  simpa only [lensAt,neg_neg,show ∀ x : ℝ, -z+x=-(z+-x) by intro x; ring,abs_neg] using e

lemma lens_span {M : ℝ} (hM : 0 ≤ M) (z : ℝ) :
    lensAt M z - lensAt M 0 ≤ 2*M*|z| := by
  let f := fun x : ℝ => |z+x|-|0+x|
  have m := intervalIntegral.integral_mono_on (μ:=volume) (f:=f) (g:=fun _ => |z|) (neg_le_self hM)
    (Continuous.intervalIntegrable (by unfold f;fun_prop) _ _) intervalIntegrable_const (by
      intro x _
      exact (abs_sub_abs_le_abs_sub (z+x) (0+x)).trans_eq (by ring_nf))
  unfold f at m
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,smul_eq_mul] at m
  unfold lensAt
  linarith only [m]

def imageCost (R : Program N live G) (M : ℝ) (x y : Fin N) :=
  ∑ i, (lensAt M (R.Z i x - R.Z i y) - lensAt M 0)

lemma image_comm (R : Program N live G) (M x y) :
    imageCost R M x y = imageCost R M y x := by
  apply sum_congr rfl
  intro i _
  rw [←lens_even M (R.Z i x - R.Z i y),neg_sub]

lemma image_zero (R : Program N live G) (M x) : imageCost R M x x = 0 := by
  simp [imageCost]

lemma image_cap (D : R.Bounds l s P) {M : ℝ} (hm : 0 ≤ M) (x y : Fin N) :
    imageCost R M x y ≤ 6*M*(16*P*s) := by
  refine (sum_le_sum (s := univ) fun i _ =>
    (lens_span hm (R.Z i x - R.Z i y)).trans
      (mul_le_mul_of_nonneg_left (D.diameter i x y) (by positivity : 0 ≤ 2*M))).trans_eq ?_
  simp [sum_const,card_univ]; ring

end Excursion.Program.Prepared
