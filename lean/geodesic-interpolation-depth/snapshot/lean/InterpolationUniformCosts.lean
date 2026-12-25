import InterpolationUniformEarly
import InterpolationUniformBudget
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

omit T in
lemma log_CM_bound {x : ℝ} (hx : 4 ≤ x) :
    log (Graph.CM x) ≤ log 1000+log 32+3*log x := by
  have h : 0 < x := by linarith
  have small : √2 ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  have l₁ : Block.L x ≤ 2*x := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have l₂ : Block.L (x+1) ≤ 2*x := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hh : Graph.CM x ≤ 1000*(32*x^3) := by
    unfold Graph.CM
    have h₁ : 0 ≤ Block.L x := Real.sqrt_nonneg _
    have h₂ : 0 ≤ Block.L (x+1) := Real.sqrt_nonneg _
    have h₃ := pow_le_pow_left₀ h₁ l₁ 3
    have h₄ := pow_le_pow_left₀ h₂ l₂ 3
    linarith only [mul_le_mul small h₃ (by positivity) (by norm_num),h₄,
      one_le_pow₀ (n:=3) (show 1 ≤ x by linarith)]
  have hi := Real.log_le_log (by unfold Graph.CM Block.L; positivity) hh
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Nat.cast_ofNat] at hi
  linarith only [hi]

lemma t_price : -log D.t ≤ max (8*log A) (max (11*log A-log D.r)
    (max (13*log A-log D.br) (-log D.α+9*log A)))+100*H := by
  have hv₁ := X.hv
  have yc := D.c_pos
  have yq := D.q_pos
  have yr := D.r_pos
  have yell := D.ell_pos
  have yb := D.b_pos
  have yβ := D.β_pos
  have ybr := D.br_pos
  have yρ := D.ρ_pos
  have yα := D.α_pos
  have yε := D.ε_pos
  have hρ := Real.log_nonpos yρ.le D.rho_le
  have hε := Real.log_nonpos yε.le (D.eps_cap.trans (by norm_num))
  let z := max (8*log A) (max (11*log A-log D.r)
    (max (13*log A-log D.br) (-log D.α+9*log A)))
  have h₁ : 8*log A ≤ z ∧ 11*log A-log D.r ≤ z ∧ 13*log A-log D.br ≤ z ∧
      -log D.α+9*log A ≤ z := by simp only [←max_le_iff]; exact le_rfl
  change _ ≤ z+100*H
  obtain ⟨ha,hb,hc,hd⟩ := h₁
  rw [D.eqt]
  cost_rw
  simp only [neg_le,le_min_iff]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,T.one,T.k8,T.k16,T.k32,T.k64,T.k4,
    T.transverse,D.q_price T,D.charge_price T,D.visit_price T,D.coin_price T,D.ell_price T,hρ,hε]

lemma d_price : -log D.d ≤ max 0 (max (2*(-log D.p-log D.e+36*log A))
    (max (-log D.p-log D.e+36*log A) (max (-log D.t) (9*log A))))+100*H := by
  have yt := D.t_pos
  have yq := D.q_pos
  have yp := D.p_pos
  have ye := D.e_pos
  have yM := D.M_pos
  have ok : 0 < Graph.CM D.M := by unfold Graph.CM Block.L; positivity
  let z := max 0 (max (2*(-log D.p-log D.e+36*log A))
    (max (-log D.p-log D.e+36*log A) (max (-log D.t) (9*log A))))
  have hb : 0 ≤ z ∧ 2*(-log D.p-log D.e+36*log A) ≤ z ∧
      -log D.p-log D.e+36*log A ≤ z ∧ -log D.t ≤ z ∧ 9*log A ≤ z := by
    simp only [←max_le_iff];exact le_rfl
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hb
  change _ ≤ z+100*H
  rw [D.eqd]
  cost_rw
  simp only [neg_le,le_min_iff]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,h₄,T.one,T.k2,T.k4,
    D.q_price T,log_CM_bound D.cfg_M,D.M_price T,T.k32,T.k1000]

lemma ratio_price : log (2*(D.J:ℝ)) ≤ 12*log A-log D.e+100*H := by
  have yM := D.M_pos
  have ye := D.e_pos
  have h₁ := round_log (show 0 < 16*(D.M+1)/D.e by positivity) 2 le_rfl
  have ht := log_pair yM zero_lt_one
  have hm : 0 ≤ log D.M := log_nonneg ((by norm_num : (1:ℝ)≤4).trans D.cfg_M)
  have he := Real.log_nonpos ye.le D.loss_e.1
  rw [D.eqJ,Nat.cast_add]
  simp only [log_one,max_eq_left hm] at ht
  rw [Real.log_mul (by norm_num) (by positivity)]
  refine (add_le_add_left h₁ (log 2)).trans ?_
  rw [←le_sub_iff_add_le',←le_sub_iff_add_le',max_le_iff]
  simp (disch := positivity) only [Real.log_div,Real.log_mul]
  constructor <;> linarith only [T.k2,T.k4,T.k16,T.one,log_nonneg D.ha,ht,D.M_price T,he]

end Plan

end Excursion.Uniform
