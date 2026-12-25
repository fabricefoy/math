import InterpolationUniformCosts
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

lemma base_price : log ((D.J:ℝ)*D.m₀) ≤ log (2*(D.J:ℝ)) +
    max 0 (max (-log D.br) (max (-log D.ε) (max (2*(-log D.α)) (4*log A)))) + 100*H := by
  have yα := D.α_pos
  have yε := D.ε_pos
  have ybr := D.br_pos
  have yc := D.c_pos
  have hθ₁ := X.hθ
  have hh₁ := X.hh
  have hp : 0 < D.m₀ := by simpa [m] using D.m_pos 0
  have hj : 0 < D.J := by have := D.J_ge; omega
  have up := round_log
    (show 0 < max (1/D.br) (max (4/D.ε) (max (1/D.α^2) (64*X.θ⁻¹*D.c/X.h))) by positivity) 0 (by decide)
  rw [Nat.cast_zero,add_zero,←D.eqm₀] at up
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  refine (add_le_add_left up _).trans ?_
  simp (disch := positivity) only [log_max₀,log_one,log_div,log_mul,log_inv,log_pow,Nat.cast_ofNat]
  let z := max 0 (max (-log D.br) (max (-log D.ε) (max (2*(-log D.α)) (4*log A))))
  have bounds : 0 ≤ z ∧ -log D.br ≤ z ∧ -log D.ε ≤ z ∧
      2*(-log D.α) ≤ z ∧ 4*log A ≤ z := by simp only [←max_le_iff]; exact le_rfl
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := bounds
  have v := T.k4
  have g₀ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  repeat' first | rw [←le_sub_iff_add_le'] | apply max_le
  all_goals linarith only [h₀,h₁,h₂,h₃,h₄,g₀,v,T.k64,T.angle,T.loss,D.charge_price T,T.one]

lemma price_F : log D.F ≤ max 0
    (max ((4*log A+max (-log D.p) (max (8*log A) (max (9*log A) (-log D.d))))/2)
      (max (4*log A-log D.t) (4*log A)))+100*H := by
  have yc := D.c_pos
  have yp := D.p_pos
  have yq := D.q_pos
  have yd := D.d_pos
  have yt := D.t_pos
  have hh₁ := X.hh
  have hθ₁ := X.hθ
  have hgeo := zero_lt_one.trans_le X.hg
  let z := max (-log D.p) (max (8*log A) (max (9*log A) (-log D.d)))
  have hs : -log D.p ≤ z ∧ 8*log A ≤ z ∧ 9*log A ≤ z ∧ -log D.d ≤ z := by
    simp only [←max_le_iff]; exact le_rfl
  have hw : -log D.fixedMin ≤ z + 15*H := by
    obtain ⟨f₁,f₂,f₃,f₄⟩ := hs
    unfold fixedMin limit
    cost_rw
    simp only [neg_le,le_min_iff]
    refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> linarith only [f₁,f₂,f₃,f₄,T.k2,T.k16,T.k128,
      D.charge_price T,D.q_price T,T.loss,T.one]
  have hz : 0 < D.fixedMin := by
    have h := D.floor_pos
    unfold fixedMin; positivity
  let y := max 0 (max ((4*log A+z)/2) (max (4*log A-log D.t) (4*log A)))
  have u : 0 ≤ y ∧ (4*log A+z)/2 ≤ y ∧ 4*log A-log D.t ≤ y ∧ 4*log A ≤ y := by
    simp only [←max_le_iff]; exact le_rfl
  obtain ⟨h₀,h₁,h₂,h₃⟩ := u
  change _ ≤ y+100*H
  unfold F bend
  cost_rw
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,T.k2,T.k32,T.angle,T.loss,
    T.geo,T.one,D.charge_price T,hw]

lemma count_price :
    log (D.L:ℝ) ≤ max 0 (-log D.d)+4*log A+2*max 0 (-log D.ρ)+100*H := by
  have yc := D.c_pos
  have yd := D.d_pos
  have yρ := D.ρ_pos
  have h₁ : 1 ≤ D.ρ⁻¹ := one_le_inv₀ yρ |>.mpr D.rho_le
  have hc := D.c_one
  have h₂ := one_le_pow₀ (n:=2) h₁
  have w : 1+D.c+(1+2/D.ρ^2+2/D.ρ)*D.c ≤ 8*D.c*(D.ρ⁻¹)^2 := by
    rw [div_eq_mul_inv,div_eq_mul_inv,←inv_pow]
    have ht := le_self_pow₀ h₁ (by decide : (2:ℕ)≠0)
    linarith only [hc,le_mul_of_one_le_right yc.le h₂,
      mul_le_mul_of_nonneg_left ht yc.le]
  rw [D.eqL,Nat.cast_add]
  apply (round_log (by positivity) 1 (by decide)).trans
  have hx := Real.log_le_log (by positivity) w
  rw [Real.log_div (by positivity) yd.ne',Real.log_mul (by norm_num) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) yc.ne',
    Real.log_pow,Real.log_inv,Nat.cast_ofNat] at hx
  rw [←le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [hx,le_max_left 0 (-log D.d),le_max_right 0 (-log D.d),
    le_max_left 0 (-log D.ρ),le_max_right 0 (-log D.ρ),log_nonneg D.ha,T.k4,T.k8,T.k2,
    D.charge_price T,T.one]

end Plan

end Excursion.Uniform
