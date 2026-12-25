import InterpolationUniformPlan
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

def m (i : ℕ) := D.m₀*(2*D.J)^i
def n (i : ℕ) := D.J*D.m i
def star := (D.n D.L:ℝ)
def jump := D.ρ*√D.star
def limit := min (D.p/2) (min (X.h/(128*D.c^2)) (D.q/2))
def price := min D.limit (D.d/(8*(1+D.jump^2)))
def bend := 32*X.θ⁻¹*D.c/X.h
def fixedMin := min D.limit (D.d/16)
def F := max X.geo (max (√(D.c/D.fixedMin)) (max (2*D.c/D.t) D.bend))
def S := max X.geo (max (√(D.c*D.star/D.price)) (max (2*D.c*√D.star/D.t) D.bend))

lemma ell_cut : D.ell ≤ X.v/(8*D.c) := D.eqell.le
lemma eps_cap : D.ε ≤ 1/8 := D.eqε.le.trans (min_le_left ..)
lemma r_le : D.r ≤ 1 := by
  have hε := D.ε_pos
  rw [D.eqr]
  exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by norm_num)) (by positivity)
    (pow_le_one₀ hε.le (D.eps_cap.trans (by norm_num)))
lemma rho_le : D.ρ ≤ 1 := D.eqρ.le.trans (min_le_left ..)
lemma J_ge : 2 ≤ D.J := by rw [D.eqJ]; omega
lemma L_pos : 0 < D.L := by rw [D.eqL]; omega
lemma initial_length :
    1/D.br ≤ D.m₀ ∧ 4/D.ε ≤ D.m₀ ∧ 1/D.α^2 ≤ D.m₀ ∧ 64*X.θ⁻¹*D.c/X.h ≤ D.m₀ := by
  rw [D.eqm₀]
  simpa only [max_le_iff] using Nat.le_ceil
    (max (1/D.br) (max (4/D.ε) (max (1/D.α^2) (64*X.θ⁻¹*D.c/X.h))))

lemma m_pos (i : ℕ) : 0 < D.m i := by
  have pp : 0 < 1/D.br := one_div_pos.mpr D.br_pos
  have h₁ : 0 < (D.m₀:ℝ) := pp.trans_le D.initial_length.1
  have hp : 0 < D.m₀ := by exact_mod_cast h₁
  have hj := D.J_ge
  have hj' : 0 < D.J := by omega
  unfold m; positivity

lemma basic (i : ℕ) : 0 < D.n i ∧ (D.m₀:ℝ) ≤ (D.n i:ℝ) := by
  have hj : 1 ≤ D.J := by have := D.J_ge; omega
  have hi : 1 ≤ (2*D.J)^i := one_le_pow₀ (by omega)
  exact ⟨Nat.mul_pos hj (D.m_pos i), Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right D.m₀ hi).trans (Nat.le_mul_of_pos_left _ hj))⟩

lemma size (i : ℕ) (hi : i < D.L) : (D.n i:ℝ) ≤ D.star := by
  unfold star n m
  apply Nat.cast_le.mpr
  have := D.J_ge
  gcongr
  · omega

lemma star_ge : 1 ≤ D.star := by
  unfold star
  exact_mod_cast (show 1 ≤ D.n D.L from (D.basic D.L).1)

lemma cap_jump : 1+D.jump^2 ≤ 2*D.star := by
  have h := D.star_ge
  have s₀ : 0 ≤ D.star := by linarith
  rw [jump,mul_pow,sq_sqrt s₀]
  have hp := D.ρ_pos
  linarith only [h,mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=2) hp.le D.rho_le) s₀]

lemma floor_pos : 0 < D.limit := by
  have hc := D.c_pos
  have h := X.hh
  have hp := D.p_pos
  have hq := D.q_pos
  unfold limit; positivity

lemma price_pos : 0 < D.price := by
  have h := D.floor_pos
  have hd := D.d_pos
  unfold price; positivity

lemma paid : D.S ≤ D.F*(D.J*D.m₀*(2*(D.J:ℝ))^D.L) := by
  have hn : D.star = D.J*D.m₀*(2*(D.J:ℝ))^D.L := by
    simp only [star,n,m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [←hn]
  have hf := X.hg
  have hw : 0 ≤ D.F := le_trans (by linarith : 0 ≤ X.geo) (le_max_left _ _)
  have hz : 0 < D.fixedMin := by
    have h := D.floor_pos
    have hd := D.d_pos
    unfold fixedMin; positivity
  have hx := cutoff D.star_ge hz (min_le_left _ _) (min_le_right _ _) D.cap_jump
  exact formula_seven D.star_ge D.c_pos.le hz hx D.t_pos hw (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

end Plan

end Excursion.Uniform
