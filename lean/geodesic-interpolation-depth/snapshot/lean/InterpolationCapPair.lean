import InterpolationCapTick
import InterpolationCapRebate

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

variable (S : R.Source a l)
def cash (k : ℕ) (f : Fin N → ℝ) := ∑ v, stock S k v * f v

def pairValue (M : ℝ) (k : ℕ) :=
  cash S k fun x => cash S k (imageCost R M x)

lemma flip_charge (k m : ℕ) (M : ℝ) :
    cash S k (fun x => cash S m (imageCost R M x)) =
      cash S m (fun y => cash S k (imageCost R M y)) := by
  simp only [cash,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [image_comm R M y x,mul_left_comm]

lemma pair_start (M : ℝ) : pairValue S M 0 = 0 := by
  unfold pairValue cash
  rw [start_test,start_test,image_zero]

lemma pair_idle (M : ℝ) (k : ℕ) (off : ∀ j : live,j.val.val≠k) :
    pairValue S M k = pairValue S M (k+1) := by
  unfold pairValue cash
  simp only [idle_test S k off]

lemma average_const (k : ℕ) (t : ℝ) : cash S k (fun _ => t) = t := by
  rw [cash,← sum_mul,total_stock,one_mul]
lemma cash_le (k : ℕ) {f g : Fin N → ℝ} (h : ∀ v, f v ≤ g v) : cash S k f ≤ cash S k g :=
  sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (stock_pos S _ _)

lemma pair_limit (H : R.Bounds l s P) {M : ℝ} (hm : 0 ≤ M) (k : ℕ) :
    pairValue S M k ≤ 6*M*(16*P*s) := by
  unfold pairValue
  refine (cash_le S k (f := fun x => cash S k (imageCost R M x))
    (g := fun _ => 6*M*(16*P*s)) (fun x => ?_)).trans_eq (average_const S _ _)
  exact (cash_le S k (f:=imageCost R M x) (g:=fun _ => 6*M*(16*P*s)) (image_cap H hm x)).trans_eq (average_const S _ _)

lemma expand_one (j : live) (M : ℝ) (k : ℕ) (q : Fin N → ℝ) (c : ℝ)
    (h : ∀ v, R.defect (fun x => imageCost R M x v) j + q v ≤ c) :
    R.visits j.val*(cash S k q-c) ≤
      cash S k (fun x => cash S (j.val.val+1) (imageCost R M x)) -
      cash S k (fun x => cash S j.val.val (imageCost R M x)) := by
  conv_lhs => arg 2; rhs; rw [←average_const S k c]
  conv_rhs => unfold cash; rw [← sum_sub_distrib]
  conv_lhs => unfold cash; rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro v _
  dsimp only
  rw [←mul_sub, mul_left_comm,←mul_sub,move_test]
  apply mul_le_mul_of_nonneg_left _ (stock_pos S k v)
  have hh := mul_le_mul_of_nonneg_left (h v) (R.positive j.val).le
  have sym : imageCost R M v = (fun x => imageCost R M x v) := funext (image_comm R M v)
  rw [sym]
  linarith only [hh]

/-- Update the two factors in sequence. Only the first update collects a gain. -/
lemma pair_move (j : live) (M : ℝ) (q : Fin N → ℝ) (c : ℝ) (hn : ∀ v, 0 ≤ q v)
    (h : ∀ v, R.defect (fun x => imageCost R M x v) j + q v ≤ c) :
    R.visits j.val*(cash S j.val.val q-2*c) ≤
      pairValue S M (j.val.val+1) - pairValue S M j.val.val := by
  have h₀ := expand_one S j M j.val.val q c h
  have h₁ := expand_one S j M (j.val.val+1) (fun _ => 0) c
    (fun v => by dsimp; linarith only [h v,hn v])
  rw [average_const,flip_charge S (j.val.val+1) j.val.val] at h₁
  unfold pairValue
  linarith only [h₀,h₁]

end Excursion.Program.Prepared
