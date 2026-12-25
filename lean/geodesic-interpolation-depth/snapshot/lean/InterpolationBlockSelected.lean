import InterpolationBlockBoundary

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)
variable [Fintype V] {J m : ℕ} (hj : 0 < J) (hm : 0 < m)
    {rho M e ell p d : ℝ}
    (hr : 0 < rho) (hl : 0 < ell) (hM : 4 ≤ M) (he : e ≤ 1) (hp : 0 < e)
    (hf : 16*(M+1) ≤ (J:ℝ)*e) (hi : ∀ v, A.incoming v ≤ A.load v)
    (source : ∑ v, (A.load v-A.incoming v) ≤ 1)
    (hsq : d ≤ (p*e/(4*CM M))^2) (hlin : d ≤ p*e/(4*CM M))
    (hW : ((J*m:ℕ):ℝ)/A.totalLoad ≤ p/2)

include hi source hM he hp hf hsq hlin hW hr hl
/-- The two smallness tests on d in (F7) pay for the square root and linear terms. -/
theorem block_control (hs : A.score hj m rho ≤ d) :
    A.prefixRisk (A.atScale (J*m) (Nat.mul_pos hj hm) rho M ell hr.le hl) M e ≤ p := by
  have hc : 0 < CM M := by unfold CM L; positivity
  have nn := A.score_pos hj m rho
  have hu := nn.trans (hs.trans hlin)
  have hv : √(A.score hj m rho) ≤ p*e/(4*CM M) :=
    (sqrt_le_iff).mpr ⟨hu,hs.trans hsq⟩
  apply (A.F1 hj hm hr.le hl hM he hp hf hi source).trans
  have hv' := (le_div_iff₀ (by positivity)).mp hv
  have hu' := (le_div_iff₀ (by positivity)).mp (hs.trans hlin)
  have ha : CM M * (√(A.score hj m rho) + A.score hj m rho)/e ≤ p/2 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  linarith
/-- Assemble the actual selected scale. Only the launch score and the other budgets enter. -/
def fromBlocks (b β br r c s t : ℝ) (hs : A.score hj m rho ≤ d)
    (drift : A.initial A.full ≤ c/s)
    (tail : √((J*m:ℕ):ℝ)*(c/s) + √((J*m:ℕ):ℝ)*A.initial (A.lost (A.atScale (J*m) (Nat.mul_pos hj hm) rho M ell hr.le hl)) ≤ t)
    (accuracy : e ≤ ell*br/8)
    (prefixLoss : p ≤ b*β*(1/64)/8)
    (tailLoss : t ≤ b*β*(1/64)*ell*br/(32*rho))
    (rangeCut : rho ≤ √ell/2 * min (r^3/10^8) (min (r/4) (√br/2))) : A.Selected b β br r where
  n := J*m
  hn := Nat.mul_pos hj hm
  M := M
  rho := rho
  hr := hr
  ell := ell
  hl := hl
  e := e
  p := p
  c := c
  s := s
  t := t
  control := A.block_control hj hm hr hl hM he hp hf hi source hsq hlin hW hs
  drift := drift
  tail := tail
  accuracy := accuracy
  prefixLoss := prefixLoss
  tailLoss := tailLoss
  rangeCut := rangeCut
