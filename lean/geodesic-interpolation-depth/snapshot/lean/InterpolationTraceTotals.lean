import InterpolationTraceWindow

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
namespace Program

variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

variable {R} {fan h b β br r θ E₁ u₀ : ℝ}

namespace Prepared
variable (D : R.Prepared a l s A P u C fan h)
include D


/-- Signed costs are measured before any conditional normalization.
The terminal entry participates in both tests. -/
theorem stopped_law (go : G → List (Label live) → Prop) (go0 : ∀ g, go g []) :
    (∀ i, R.graph.initial (fun x => x.elim 0 fun g =>
      |R.graph.cutMean g (go g) (R.Z i) - R.Z i g.val|) ≤ 32*P^2/launchFloor fan C/s) ∧
    (∀ b i, R.graph.initial (fun x => x.elim 0 fun g =>
      |∑ m, R.graph.kernel (some g) m * R.micro (R.Z i) g b m|) ≤ 32*P^2/launchFloor fan C/s) ∧
    R.graph.initial (fun x => x.elim 0 fun g =>
      R.graph.cutMean g (go g) (fun v => R.square v g.val)) ≤ factor P*P^2/launchFloor fan C := by
  obtain ⟨z,b,q,v,t⟩ := D.tests go go0
  have up (f g : Option G → ℝ) (le : ∀ x : G, f (some x) ≤ g (some x)) :
      R.graph.initial f ≤ R.graph.initial g := by
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x)
      (div_nonneg (R.graph.pos _).le R.graph.positive.le)
  exact ⟨fun i => (up _ _ (fun g => z g i)).trans t,
    fun b' i => (up _ _ (fun g => b g b' i)).trans t,(up _ _ q).trans v⟩

theorem scaled_losses (U : R.graph.Selected b β br r)
    (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A)
    (size : U.c = allowance fan P C u A)
    {B₁ L : ℝ} (hb : 0 < B₁) (hl : 0 < L) (j : ℕ) (hj : j ≤ 2*U.n)
    (F : Law.Losses G R.graph.Mark)
    (early : ∀ x, F.early x → L < R.graph.common U.n j x)
    (box : ∀ x, F.box x →
      R.graph.escaped (fun g v => R.square v g.val) (B₁^2/4) x ∨
      R.graph.escaped (fun g v => R.square v g.val) (B₁^2/4) x.swap)
    (cost : U.c * (√(j:ℝ)+j/s)/L ≤ b*β/16)
    (width : 8*U.n*U.c/B₁^2 ≤ b*β/16) :
    (R.graph.law U.n).mass F.early ≤ b*β/16 ∧ (R.graph.law U.n).mass F.box ≤ b*β/16 := by
  have hh := D.terms hc hu ha
  rw [← size] at hh
  rw [size] at cost
  have tick := (R.graph.common_markov U.n j hj L).trans (D.early_scale U.n j)
  have esc := (D.escape U.n hb).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh.moment (by positivity)) (sq_nonneg B₁))
  exact ⟨((R.graph.law U.n).mass_le early).trans (((le_div_iff₀ hl).mpr tick).trans cost),
    ((R.graph.law U.n).mass_le box).trans (esc.trans width)⟩

end Prepared

end Program
end Excursion
