import InterpolationUniformFinalCosts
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
lemma ratio_pos : 0 < 2*(D.J:ℝ) := by
  have hj : 0 < D.J := by have := D.J_ge; omega
  positivity

omit T in
lemma base_pos : 0 < (D.J:ℝ)*D.m₀ := by
  simpa [n,m] using (show 0 < (D.n 0:ℝ) by exact_mod_cast (D.basic 0).1)

omit T in
lemma identity : D.star = (D.J:ℝ)*D.m₀*(2*(D.J:ℝ))^D.L := by
  simp only [star,n,m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

omit T in
lemma F_pos : 0 < D.F := (zero_lt_one.trans_le X.hg).trans_le (le_max_left ..)

/-- Both scales, all fourteen charge inequalities and the geometric threshold
are projections of this plan. The continuation can be any predicate on S. -/
theorem seven {stop : ℝ → Prop} (h : stop D.S) : Seven (100*H) A stop := by
  have hf := D.F_pos
  have hd := D.d_pos
  have hl := D.t_pos
  have hmin : 0 < D.fixedMin := by
    have := D.floor_pos; unfold fixedMin; positivity
  have hw := D.cap_jump
  have hw' := D.star_ge
  rw [D.identity] at hw hw'
  have ht : log (1/D.t) = -log D.t := by rw [one_div,log_inv]
  have hs : log (1/D.d) = -log D.d := by rw [one_div,log_inv]
  refine ⟨log D.B₁,-log D.α,-log D.ε,-log D.r,-log (D.r^3/10^8),-log D.br,
    -log D.e,-log D.p,-log D.ρ,-log D.t,-log D.d,D.F,D.J*D.m₀,2*(D.J:ℝ),X.geo,D.c,D.limit,
    D.jump,D.bend,D.t,D.d,D.L,hf,D.base_pos,D.ratio_pos,D.L_pos,hw',
    zero_lt_one.trans_le X.hg,D.c_pos.le,hmin,hw,hl,ht,hs,le_max_left ..,
    le_trans (le_max_left ..) (le_max_right ..),
    le_trans (le_max_left ..) ((le_max_right ..).trans (le_max_right ..)),
    le_trans (le_max_right ..) ((le_max_right ..).trans (le_max_right ..)),
    D.box_price T,D.alpha_price T,D.eps_price T,D.rad_price T,D.jump_price T,D.br_price T,?_,
    D.p_price T,D.rho_price T,?_,?_,?_,?_,?_,D.count_price T,?_⟩
  · simpa only [sub_eq_add_neg] using D.e_price T
  · simpa only [sub_eq_add_neg] using D.t_price T
  · simpa only [sub_eq_add_neg] using D.d_price T
  · simpa only [sub_eq_add_neg] using D.ratio_price T
  · exact D.base_price T
  · simpa only [sub_eq_add_neg] using D.price_F T
  · rw [←D.identity]; exact h

end Plan

end Excursion.Uniform
