import InterpolationMarkTransfer
import InterpolationMarkRoot

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)


def pastQ (n : ℕ) (rho : ℝ) (v : Option G) : Tensor :=
  ∑ i, A.kernel v i • outer (if A.jump v i ≤ rho*√(n:ℝ) then A.delta v i else 0)

def clip (M : ℝ) (B : Tensor) := if fnorm B ≤ M then B else (M/fnorm B) • B

def pastBlock (n : ℕ) (rho M : ℝ) (g : G) (w : List A.Mark) : Tensor :=
  clip M ((n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, A.pastQ n rho (A.state g (w.take j)))

def integral (n : ℕ) (f : G → List A.Mark → ℝ) := marginal (A.law n) f

/-- Ratio of the joint past integral and the middle mass. Division by zero
in the scalar field gives the stated zero extension off the support. -/
def sigma (n : ℕ) (rho M : ℝ) (g : G) : Tensor := fun a =>
  A.integral n (fun h w => if A.state h w = some g then A.pastBlock n rho M h w a else 0) /
  A.integral n (fun h w => chance (A.state h w = some g))

lemma past_symm (n : ℕ) (rho M : ℝ) (g : G) (l : List A.Mark) :
    A.pastBlock n rho M g l (true,false) = A.pastBlock n rho M g l (false,true) := by
  have step (v : Option G) : A.pastQ n rho v (true,false) = A.pastQ n rho v (false,true) := by
    simp [pastQ,outer,Finset.sum_apply,mul_comm]
  unfold pastBlock clip
  split <;> simp only [Pi.smul_apply,Finset.sum_apply,step]

lemma sigma_symm (n : ℕ) (rho M : ℝ) (g : G) :
    A.sigma n rho M g (true,false) = A.sigma n rho M g (false,true) := by
  simp only [sigma,A.past_symm]

def rankRoot (n : ℕ) (rho M ell : ℝ) (g : G) :=
  fnorm (A.sigma n rho M g) ≤ M/2 ∧ ∀ x, ell*sqr x ≤ quad (A.sigma n rho M g) x

def atScale (n : ℕ) (live : 0 < n) (rho M ell : ℝ) (hr : 0 ≤ rho) (hl : 0 < ell) :=
  freeze n live rho ell hr hl (A.sigma n rho M) (A.rankRoot n rho M ell)
    (fun g _ => A.sigma_symm _ _ _ g) (fun _ h => h.2)

lemma scale_agrees (n : ℕ) (live : 0 < n) (rho M ell : ℝ) (hr : 0 ≤ rho) (hl : 0 < ell)
    (v : Option G) : A.Q (A.atScale n live rho M ell hr hl) v = A.pastQ n rho v := rfl

/-- Data at the index furnished by the one-history selection, with
the upper bounds in Appendix A left in their original units. -/
structure Selected (A : Graph G E) (b β br r : ℝ) where
  n : ℕ
  hn : 0 < n
  M : ℝ
  rho : ℝ
  hr : 0 < rho
  ell : ℝ
  hl : 0 < ell
  e : ℝ
  p : ℝ
  c : ℝ
  s : ℝ
  t : ℝ
  control : A.prefixRisk (A.atScale n hn rho M ell hr.le hl) M e ≤ p
  drift : A.initial A.full ≤ c/s
  tail : √(n:ℝ)*(c/s) + √(n:ℝ)*A.initial (A.lost (A.atScale n hn rho M ell hr.le hl)) ≤ t
  accuracy : e ≤ ell*br/8
  prefixLoss : p ≤ b*β*(1/64)/8
  tailLoss : t ≤ b*β*(1/64)*ell*br/(32*rho)
  rangeCut : rho ≤ √ell/2 * min (r^3/10^8) (min (r/4) (√br/2))

namespace Selected
variable {A} {b β br r : ℝ} (U : A.Selected b β br r)
def level := A.atScale U.n U.hn U.rho U.M U.ell U.hr.le U.hl
def d := U.rho / √U.ell

theorem arithmetic (hb : 0 < br) :
    2*U.p + 8*U.rho*U.t/(U.ell*br) ≤ b*β/128 := by
  have he := U.hl
  have hr := U.hr
  have hc : 8*U.rho*U.t/(U.ell*br) ≤ b*β/256 := by
    rw [div_le_iff₀ (mul_pos he hb)]
    have ht := (le_div_iff₀ (by positivity)).mp U.tailLoss
    linarith only [ht]
  linarith only [U.prefixLoss,hc]

theorem halves (hb : 0 < br) :
    U.d ≤ (r^3/10^8)/2 ∧ U.d ≤ r/8 ∧ 2*U.d^2 ≤ br/2 := by
  have he := Real.sqrt_pos.mpr U.hl
  have h := U.rangeCut
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (r^3/10^8) (min (r/4) (√br/2)))
    (half_pos he).le
  have h2 := mul_le_mul_of_nonneg_left ((min_le_right (r^3/10^8) (min (r/4) (√br/2))).trans
    (min_le_left _ _)) (half_pos he).le
  have h3 := mul_le_mul_of_nonneg_left ((min_le_right (r^3/10^8) (min (r/4) (√br/2))).trans
    (min_le_right _ _)) (half_pos he).le
  have aux : U.d ≤ √br/4 := by rw [d,div_le_iff₀ he]; linarith only [h,h3]
  have nn : 0 ≤ U.d := div_nonneg U.hr.le he.le
  have hs := pow_le_pow_left₀ nn aux 2
  rw [div_pow,Real.sq_sqrt hb.le] at hs
  refine ⟨?_,?_,by linarith⟩
  · rw [d, div_le_iff₀ he]; linarith only [h,h1]
  · rw [d, div_le_iff₀ he]; linarith only [h,h2]

def calibrated (hb : 0 < br) : A.Selection U.level b β br U.d where
  M := U.M
  e := U.e
  p := U.p
  c := U.c
  s := U.s
  t := U.t
  bound g h := (show A.rankRoot U.n U.rho U.M U.ell g from h).1
  F1 := U.control
  drift := U.drift
  tail := U.tail
  raw := by
    change 2*U.e/U.ell ≤ br/4
    rw [div_le_iff₀ U.hl]
    linarith only [U.accuracy]
  jump := le_rfl
  omitted := (U.halves hb).2.2
  allocation := U.arithmetic hb
