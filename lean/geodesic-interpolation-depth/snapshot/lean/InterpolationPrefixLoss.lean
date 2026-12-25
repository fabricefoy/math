import InterpolationTraceTotals

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

def eitherWord (F : G → List A.Mark → Prop) (x : A.Team) :=
  F x.root x.left ∨ F x.root x.right

lemma either_bound (n : ℕ) (F : G → List A.Mark → Prop) :
    (A.law n).mass (A.eitherWord F) ≤ 2*A.integral n (fun g l => chance (F g l)) := by
  let P := A.law n
  apply (P.union_le (fun x => F x.root x.left) (fun x => F x.root x.right)).trans
  change P.mean (2*P.cap) (fun x => chance (F x.root x.left)) + P.mean (2*P.cap) (fun x => chance (F x.root x.right)) ≤ _
  rw [marginal_left P (fun g l => chance (F g l)), marginal_right P (fun g l => chance (F g l)),two_mul]
  exact le_rfl

def ended (n : ℕ) (g : G) (w : List A.Mark) := w.length ≠ n ∨ A.state g w = none

theorem terminal_loss (n : ℕ) (hd : A.dominated) (he : A.exitFlow ≤ 1) :
    (A.law n).mass (A.eitherWord (A.ended n)) ≤ 2*n/A.totalLoad := by
  apply (A.either_bound n _).trans
  rw [A.agrees, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (A.exit_rate he n hd)
  apply A.support
  intro x hx
  simp [ended,hx,mid]

def big (c : ℝ) : Option G → List A.Mark → Prop
  | _, [] => False
  | v, i::w => c < A.jump v i ∨ big c (A.advance v i) w

def hazard (c : ℝ) (v : Option G) :=
  ∑ i, A.kernel v i * chance (c < A.jump v i)

lemma big_word (c : ℝ) (n : ℕ) (v : Option G) :
    (A.words n v).E (fun w => chance (A.big c v w)) ≤ A.visit (A.hazard c) n v := by
  induction n generalizing v with
  | zero => change chance False ≤ 0; simp [chance]
  | succ n ih =>
    rw [draw_eq,visit,hazard,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A.kernel_pos _ _)
    apply le_trans _ (add_le_add le_rfl (ih _))
    rw [← (A.words n (A.advance v i)).scalar (chance (c < A.jump v i)),
      ← (A.words n (A.advance v i)).add]
    apply Avg.mono
    intro w
    simp only [big,chance]
    split_ifs <;> norm_num
    tauto

variable (H : Level (G := G))

def oversize := A.eitherWord (fun g => A.big (A.data H).cutoff (some g))

theorem jump_loss (hd : A.dominated) :
    (A.law H.n).mass (A.oversize H) ≤ 2*A.jumpLaw.E (miss H.rho √(H.n:ℝ)) := by
  let c := (A.data H).cutoff
  have hc : 0 ≤ c := mul_nonneg H.hr (sqrt_nonneg _)
  have hz : A.hazard c none = 0 := by simp [hazard,jump,chance,not_lt.mpr hc]
  have hp (v) : 0 ≤ A.hazard c v := sum_nonneg fun i _ =>
    mul_nonneg (A.kernel_pos _ _) (by unfold chance; split <;> norm_num)
  apply (A.either_bound H.n _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [A.agrees]
  refine le_trans (b := A.initial (A.visit (A.hazard c) H.n)) ?_
    ((A.initial_visits H.n _ hz hp hd).trans_eq ?_)
  · exact A.launch.mono fun g => A.big_word c H.n (some g)
  rw [initial_sum]
  unfold initial hazard
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_left_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change (H.n:ℝ)*(_ * chance (H.rho*√(H.n:ℝ) < _)) = _
  simp only [chance,miss,Real.sq_sqrt (Nat.cast_nonneg _)]
  split <;> ring

def wordCost := both (accum (A.data H).cost)
def offCenter (r : ℝ) (x : A.Team) :=
  r * √H.ell * √(H.n:ℝ) / 2 < A.wordCost H x

lemma cost_nn (g : G) (l : List A.Mark) : 0 ≤ (A.data H).cost g l :=
  (sqrt_nonneg _).trans ((A.data H).avg_cost _ _)

variable {b β br r : ℝ}

theorem centering_loss (U : A.Selected b β br r) (hd : A.dominated) (hr : 0 < r) :
    (A.law U.n).mass (A.offCenter U.level r) ≤ 4*U.t/(r*√U.ell) := by
  let P := A.law U.n
  let c := r*√U.ell*√(U.n:ℝ)/2
  have hn := U.hn
  have hl := U.hl
  have hc : 0 < c := by unfold c; positivity
  apply le_of_mul_le_mul_left _ hc
  unfold Law.mass
  rw [← mean_scale]
  apply le_trans (b := P.mean (2*P.cap) (A.wordCost U.level))
  · apply P.mean_le
    intro x
    split
    · rw [mul_one]; exact le_of_lt (by assumption)
    rw [mul_zero]
    exact add_nonneg (sum_nonneg fun _ _ => A.cost_nn _ _ _)
      (sum_nonneg fun _ _ => A.cost_nn _ _ _)
  unfold wordCost
  rw [two_marginals]
  apply (mul_le_mul_of_nonneg_left (A.drift_transfer U.level hd U.drift U.tail)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  change 2*(√(U.n:ℝ)*U.t) ≤ _
  unfold c
  rw [mul_div_assoc' , le_div_iff₀ (by positivity)]
  exact le_of_eq (by ring)

end Excursion.Graph
