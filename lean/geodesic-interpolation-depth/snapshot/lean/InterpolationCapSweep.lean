import InterpolationCapSplit
import InterpolationCapPair

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

lemma chosen_sum (R : Program N live G) (f : Fin N → ℝ) :
    (∑ j : live, if j.val ∈ G then f j.val else 0) = ∑ v ∈ G, f v := by
  rw [← sum_subtype live (fun _ => Iff.rfl) (fun v => if v ∈ G then f v else 0),
    ←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr R.selected]

lemma pay_waiting (S : R.Source a l) (B u P A : ℝ) (j : live) :
    (if j.val ∈ G then margin u P A ^ 2 * (R.visits j.val * waiting S B j.val) else 0)
      ≤ R.visits j.val * cash S j.val.val (prize R B u P A j) := by
  unfold waiting cash
  by_cases hg : j.val ∈ G
  · rw [if_pos hg,mul_left_comm,mul_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro v _
    have hw := (R.positive j.val).le
    have hs := stock_pos S j.val.val v
    unfold prize
    split_ifs with h₀ h₁ h₂
    · exact le_of_eq (by ring)
    · exact (h₁ ⟨hg,h₀.2⟩).elim
    · simp only [mul_zero]
      positivity
    · simp
  simp [prize,hg]

variable (D : R.Prepared a l s A P u C fan h)
include D
lemma expense {B : ℝ} (hB : 0 ≤ B) :
    (∑ j : live, R.visits j.val * (2 * refund R B C l j)) ≤
      384 * width C B * (P^2*s) := by
  have hc := D.budget.cap
  have hs := D.budget.scale
  have hm : 0 ≤ width C B := by unfold width; positivity
  have hu := R.hu
  calc
    _ = 384 * width C B * R.unit * ∑ j, R.cost l j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold refund cost linear; ring
    _ ≤ 384 * width C B * R.unit * (P^2*s^2) := by gcongr; exact D.budget.energy
    _ = 384 * width C B * (P^2*s) * (R.unit*s) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) D.short

lemma off_bound {B : ℝ} (hB : 0 ≤ B) :
    margin u P A ^ 2 * offFlow D.S B ≤ 6*width C B*(16*P+64*P^2)*s := by
  have hc := D.budget.cap
  have hm : 0 ≤ width C B := by unfold width; positivity
  have step := sweep_total (pairValue D.S (width C B))
    (fun j => R.visits j.val * (cash D.S j.val.val (prize R B u P A j) - 2*refund R B C l j))
    (fun j => pair_move D.S j _ _ _ (fun v => by unfold prize; split; exact sq_nonneg _; exact le_rfl)
      (D.gain3 hB j)) (pair_idle D.S _)
  rw [pair_start,sub_zero] at step
  simp only [mul_sub,sum_sub_distrib] at step
  have pay := sum_le_sum (s:=univ) (fun j _ => pay_waiting D.S B u P A j)
  rw [chosen_sum R (fun v => margin u P A ^ 2 * (R.visits v * waiting D.S B v)),←mul_sum] at pay
  unfold offFlow
  linarith only [pay,step,D.expense hB,pair_limit D.S D.chart hm N]

end Excursion.Program.Prepared
