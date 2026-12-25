import InterpolationBlockPick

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

/-- At the index selected by the score, keep the two tail controls and freeze
the root conditional matrix of that very horizon. -/
theorem selected_index [Fintype V] {J P : ℕ} (hj : 0 < J) (hP : 0 < P) (m : ℕ → ℕ)
    (hm : ∀ i, 0 < m i) {rho C d M e ell p : ℝ} (b β br r c s t : ℝ)
    (hr : 0 < rho) (hc : A.jumpLaw.E (fun x => x^2) ≤ C)
    (hg : ∀ i, 4*(J*m i) ≤ J*m (i+1))
    (first : A.heightAvg (m 0) (J*m 0) rho ≤ 1+C)
    (last : 0 ≤ A.heightAvg (m P) (J*m P) rho)
    (stepBound : ∀ i < P, A.score hj (m i) rho ≤
      A.heightAvg (m i) (J*m i) rho - A.heightAvg (m (i+1)) (J*m (i+1)) rho +
        A.costBand J (m i) (m (i+1)) rho + d/2)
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
      A.score hj (m i) rho + A.largeCost J (m i) rho + A.adverse J (m i) rho ≤ d := by
  obtain ⟨i,hi',cost⟩ := A.pick hj hP m hr hc hg first last stepBound budget
  obtain ⟨_,hu,hv⟩ := A.charges_nn rho √((J*m i:ℕ):ℝ) √((J*m (i+1):ℕ):ℝ) (by positivity)
  change 0 ≤ A.largeCost J (m i) rho at hu
  change 0 ≤ A.adverse J (m i) rho at hv
  have hs : A.score hj (m i) rho ≤ d := by linarith
  have ht : √((J*m i:ℕ):ℝ)*(c/s) + A.adverse J (m i) rho ≤ t := by
    linarith [A.score_pos hj (m i) rho, horizon i hi']
  rw [A.adverse_eq hj (hm i) hr hl M] at ht
  exact ⟨i,hi', A.fromBlocks hj (hm i) hr hl hM he hp hf hi source hsq hlin (hW i hi')
    b β br r c s t hs drift ht accuracy prefixLoss tailLoss rangeCut,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,cost⟩
