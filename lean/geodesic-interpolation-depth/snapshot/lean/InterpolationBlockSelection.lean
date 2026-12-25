import InterpolationBlockWhole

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

/-- F7 inputs for all candidate horizons suffice. The index, tail, truncation
and prefix control are simultaneous, without a second pigeonhole. -/
theorem select_blocks [Fintype V] {J P : ℕ} (hj : 0 < J) (hP : 0 < P) (m : ℕ → ℕ)
    (hm : ∀ i, 0 < m i) {rho C d M e ell p : ℝ} (b β br r c s t : ℝ)
    (hr : 0 < rho) (hc : A.jumpLaw.E (fun x => x^2) ≤ C)
    (hJ : 2 ≤ J) (next : ∀ i, m (i+1) = J*m i+J*m i)
    (budget : 2*(1+C+(1+2/rho^2+2/rho)*C) ≤ (P:ℝ)*d)
    (hl : 0 < ell) (hM : 4 ≤ M) (he : e ≤ 1) (hp : 0 < e)
    (hf : 16*(M+1) ≤ (J:ℝ)*e) (hi : ∀ v, A.incoming v ≤ A.load v)
    (source : ∑ v, (A.load v-A.incoming v) ≤ 1)
    (hsq : d ≤ (p*e/(4*CM M))^2) (hlin : d ≤ p*e/(4*CM M))
    (hW : ∀ i < P, ((J*m i:ℕ):ℝ)/A.totalLoad ≤ p/2)
    (drift : A.initial A.full ≤ c/s)
    (horizon : ∀ i < P, √((J*m i:ℕ):ℝ)*(c/s) ≤ t/2)
    (hd : d ≤ t/2)
    (accuracy : e ≤ ell*br/8)
    (prefixLoss : p ≤ b*β*(1/64)/8)
    (tailLoss : t ≤ b*β*(1/64)*ell*br/(32*rho))
    (rangeCut : rho ≤ √ell/2 * min (r^3/10^8) (min (r/4) (√br/2))) :
    ∃ i < P, ∃ U : A.Selected b β br r, U.n = J*m i ∧ U.M = M ∧ U.rho = rho ∧
      U.ell = ell ∧ U.e = e ∧ U.p = p ∧ U.c = c ∧ U.s = s ∧ U.t = t ∧
      U.level.target = A.sigma (J*m i) rho M ∧ A.prefixRisk U.level M e ≤ p ∧
      A.score hj (m i) rho + A.largeCost J (m i) rho + A.adverse J (m i) rho ≤ d := by
  have hd' := A.subinvariant hi
  have first := A.first_cost hd' (hm 0) (J*m 0) hr hc
  have last : 0 ≤ A.heightAvg (m P) (J*m P) rho :=
    Avg.nnE _ (fun _ => (pp _).le)
  have geom (i : ℕ) : 4*(J*m i) ≤ J*m (i+1) := by
    rw [next]
    have u := Nat.mul_le_mul_right (J*m i + J*m i) hJ
    omega
  have stepBound (i : ℕ) (_ : i < P) := A.score_step hj (hm i) hr hd'
  have hn : 0 ≤ d := by
    have := A.jumpLaw.nnE (f := fun x => x^2) (fun x => sq_nonneg x)
    exact nonneg_of_mul_nonneg_right
      ((show 0 ≤ 2*(1+C+(1+2/rho^2+2/rho)*C) by have : 0 ≤ C := this.trans hc; positivity).trans budget)
      (by positivity : 0 < (P:ℝ))
  obtain ⟨i,hi',U,h1,h2,h3,h4,h5,h6,h7,h8,h9,hcost⟩ :=
    A.selected_index hj hP m hm b β br r c s t hr hc geom first last
      (by intro i hi'; rw [next]; exact (stepBound i hi').trans (le_add_of_nonneg_right (by positivity)))
      budget hl hM he hp hf hi source hsq hlin hW drift horizon hd
        accuracy prefixLoss tailLoss rangeCut
  refine ⟨i,hi',U,h1,h2,h3,h4,h5,h6,h7,h8,h9,?_,?_,hcost⟩
  · change A.sigma U.n U.rho U.M = _
    rw [h1,h2,h3]
  · rw [← h2,← h5,← h6]
    exact U.control
