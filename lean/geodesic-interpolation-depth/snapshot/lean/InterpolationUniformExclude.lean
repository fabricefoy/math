import InterpolationUniformTest
import InterpolationUniformBudget
import InterpolationUniformWindow
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

/-- Every numerical hypothesis of the finite contradiction comes from D. -/
theorem exclude {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
    {a s : ℝ} {l : ↥live → ℝ} (hs : D.S ≤ s)
    (Q : R.Prepared a l s A 600 X.u X.C fan X.h)
    (hvis : ∀ v ∈ G, D.a₀ ≤ s*R.visits v) : False := by
  have sh := zero_lt_one.trans_le (X.hg.trans (D.capS hs).1)
  have hco : D.β ≤ probFloor X.u 600 (600^2) A := D.eqβ.le
  have hj : 0 < D.J := by have := D.J_ge; omega
  have pref : D.d ≤ (D.b*D.β/16)/4 := D.loss_d.2.2.2.trans (by rw [D.eqq])
  have center : D.t ≤ (D.b*D.β/16)*D.r*√D.ell/8 := D.loss_t.2.1.trans (by rw [D.eqq])
  have turns : D.ε ≤ 1/8 := D.eps_cap
  have inv : D.e ≤ X.v/(8*D.c) := D.loss_e.2.1
  have rest := D.loss_p.1
  have loss := D.loss_t.1
  have sep := D.spread
  have start := D.budget
  have dim := D.rank_test
  have top := D.tall
  have lower := D.narrow
  have axis := D.loss_box
  have width := (D.capS hs).2.1
  have tail := D.loss_t.2.2.1
  have hor (i : ℕ) (hi : i < D.L) := (D.treasury hs i hi).2.2
  have fin (i : ℕ) (hi : i < D.L) := (D.treasury hs i hi).2.1
  have gates (i : ℕ) (hi : i < D.L) := D.window sh i (hor i hi)
  simp only [D.c_def] at start dim top lower inv rest loss axis width hor fin gates
  exact Q.scale_contradiction X.hc X.hu' D.ha hj D.L_pos D.m D.m_pos D.t
    D.ρ_pos D.J_ge D.two start D.ell_pos D.cfg_M D.loss_e.1 D.e_pos sep
    D.loss_d.1 D.loss_d.2.1 (fun i hi => (D.treasury hs i hi).1) fin hor D.loss_d.2.2.1
    D.loss_e.2.2 D.loss_p.2 tail D.loss_rho X.fee X.hθ X.hθ' X.angle X.discard X.hv X.transverse
    dim top lower inv rest loss (by simpa only [D.c_def] using fun i (_ : i < D.L) => D.long_enough i)
    width D.b_pos D.β_pos hco D.ε_pos turns D.eqr D.eqbr.le D.br_pos (fun i _ => D.jump_mesh i)
    pref center D.a_pos hvis D.B₁_pos.le D.α_pos.le axis gates

end Plan

end Excursion.Uniform
