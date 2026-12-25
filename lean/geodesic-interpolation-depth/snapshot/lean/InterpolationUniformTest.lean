import InterpolationUniformBlocks
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

lemma c_def : D.c = allowance fan 600 X.C X.u A := D.eqc
lemma two (i : ℕ) : D.m (i+1) = D.J*D.m i + D.J*D.m i := by
  simp only [m,pow_succ]; ring

lemma loss_d : D.d ≤ (D.p*D.e/(4*Graph.CM D.M))^2 ∧ D.d ≤ (D.p*D.e/(4*Graph.CM D.M)) ∧
    D.d ≤ D.t/2 ∧ D.d ≤ D.q/4 := by
  have e := D.eqd.le.trans (min_le_right ..)
  simpa only [le_min_iff] using e

lemma loss_t : D.t ≤ X.v/(16*D.c^2) ∧ D.t ≤ D.q*D.r*√D.ell/8 ∧
    D.t ≤ D.b*D.β*(1/64)*D.ell*D.br/(32*D.ρ) ∧ D.t ≤ D.α*D.q/(4*D.ε) := by
  simpa only [le_min_iff] using D.eqt.le

lemma loss_p : D.p ≤ X.v/(8*D.c^2) ∧ D.p ≤ D.b*D.β*(1/64)/8 := by
  simpa only [le_min_iff] using D.eqp.le

lemma loss_e : D.e ≤ 1 ∧ D.e ≤ X.v/(8*D.c) ∧ D.e ≤ D.ell*D.br/8 := by
  simpa only [le_min_iff] using D.eqe.le

lemma loss_rho :
    D.ρ ≤ √D.ell/2 * min (D.r^3/10^8) (min (D.r/4) (√D.br/2)) :=
  D.eqρ.le.trans (min_le_right ..)

lemma loss_box : D.α ≤ D.b*D.β*D.a₀/(100*D.c*(D.B₁+1)) := D.eqα.le.trans (min_le_right ..)

lemma rank_test : 64*D.c^2*D.b ≤ X.h := by
  have hc := D.c_pos
  exact (le_div_iff₀' (by positivity)).mp (D.eqb.le.trans (min_le_right ..))

lemma tall : 128*D.c^3 ≤ X.h*D.M := by
  have h := X.hh
  rw [D.eqM,mul_add,mul_div_cancel₀ _ h.ne']
  linarith

lemma narrow : 8*D.c*D.ell ≤ X.v := (le_div_iff₀' (by have := D.c_pos; positivity)).mp D.ell_cut

lemma jump_mesh (i : ℕ) : 1/(D.n i:ℝ) ≤ D.r^4/10^8 := by
  have hn : 0 < (D.n i:ℝ) := by exact_mod_cast (D.basic i).1
  rw [←D.eqbr,div_le_iff₀ hn,mul_comm]
  exact (div_le_iff₀ D.br_pos).mp (D.initial_length.1.trans (D.basic i).2)

lemma long_enough (i : ℕ) : 64*X.θ⁻¹*D.c ≤ (D.n i:ℝ)*X.h :=
  (div_le_iff₀ X.hh).mp (D.initial_length.2.2.2.trans (D.basic i).2)

end Plan

end Excursion.Uniform
