import InterpolationUniformLog
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

variable {H : ℝ} (T : Overhead X H)
include T

lemma box_price : log D.B₁ ≤ 13/2*log A+100*H := by
  have yc := D.c_pos
  have yq := D.q_pos
  rw [D.eqB₁]
  refine (log_pair zero_lt_one (by positivity)).trans ?_
  cost_rw
  rw [←le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [D.charge_price T,D.q_price T,log_nonneg D.ha,T.one,T.k2,T.k8]

lemma alpha_price : -log D.α ≤ 14*log A+log D.B₁+100*H := by
  have yc := D.c_pos
  have yb := D.b_pos
  have yβ := D.β_pos
  have ya₀ := D.a_pos
  have yB₁ := D.B₁_pos
  have h0 : 0 ≤ log D.B₁ := Real.log_nonneg (by rw [D.eqB₁];exact le_add_of_nonneg_right (by positivity))
  have h₁ := log_pair yB₁ zero_lt_one
  simp only [log_one,max_eq_left h0] at h₁
  rw [D.eqα]
  cost_rw
  rw [neg_le,le_min_iff]
  constructor <;> linarith only [D.charge_price T,D.visit_price T,D.load_price T,D.coin_price T,
    T.k2,T.k100,T.one,h₁,h0,log_nonneg D.ha]

lemma eps_price : -log D.ε ≤ 2*(-log D.α + 13*log A)+100*H := by
  have yα := D.α_pos
  have yq := D.q_pos
  have yc := D.c_pos
  have hα := Real.log_nonpos yα.le (D.eqα.le.trans ((min_le_left ..).trans (by norm_num)))
  rw [D.eqε]
  cost_rw
  rw [neg_le,le_min_iff]
  constructor <;> linarith only [D.q_price T,D.charge_price T,T.k8,T.k4,T.one,hα,log_nonneg D.ha]

lemma rad_price : -log D.r ≤ 5*(-log D.ε)+100*H := by
  have yε := D.ε_pos
  rw [D.eqr]
  cost_rw
  linarith only [T.one]

lemma jump_price : -log (D.r^3/10^8) ≤ 3*(-log D.r)+100*H := by
  have yr := D.r_pos
  cost_rw
  linarith only [T.k10,T.one]

lemma br_price : -log D.br ≤ 4*(-log D.r)+100*H := by
  have yr := D.r_pos
  rw [D.eqbr]
  cost_rw
  linarith only [T.k10,T.one]

lemma e_price : -log D.e ≤ max (4*log A) (4*log A-log D.br)+100*H := by
  have hv₁ := X.hv
  have yc := D.c_pos
  have yell := D.ell_pos
  have ybr := D.br_pos
  rw [D.eqe]
  cost_rw
  rw [neg_le,le_min_iff,le_min_iff]
  have left := le_max_left (4*log A) (4*log A-log D.br)
  have right := le_max_right (4*log A) (4*log A-log D.br)
  refine ⟨?_,?_,?_⟩ <;> linarith only [left,right,log_nonneg D.ha,T.k8,T.one,T.transverse,
    D.charge_price T,D.ell_price T]

lemma p_price : -log D.p ≤ 9*log A+100*H := by
  have hv₁ := X.hv
  have yc := D.c_pos
  have yb := D.b_pos
  have yβ := D.β_pos
  rw [D.eqp]
  cost_rw
  rw [neg_le,le_min_iff]
  constructor <;> linarith only [D.coin_price T,D.charge_price T,D.visit_price T,
    T.k8,T.k64,log_nonneg D.ha,T.transverse,T.one]

lemma rho_price :
    -log D.ρ ≤ 2*log A + max 0 (max (-log (D.r^3/10^8)) (max (-log D.r) (-log D.br/2))) + 100*H := by
  have yr := D.r_pos
  have ybr := D.br_pos
  have yell := D.ell_pos
  let up := max (0:ℝ) (max (-log (D.r^3/10^8)) (max (-log D.r) (-log D.br/2)))
  have ov : 0 ≤ up ∧ -log (D.r^3/10^8) ≤ up ∧ -log D.r ≤ up ∧ -log D.br/2 ≤ up := by
    simp only [←max_le_iff]; exact le_rfl
  change _ ≤ 2*log A+up+100*H
  rw [D.eqρ]
  cost_rw
  rw [neg_le,le_min_iff,add_min,add_min,le_min_iff,le_min_iff]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ov
  simp (disch := positivity) only [log_div,log_pow,Nat.cast_ofNat] at h₂
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,D.ell_price T,T.one,T.k2,T.k4,log_nonneg D.ha]

end Plan

end Excursion.Uniform
