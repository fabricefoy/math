import InterpolationBlockWindow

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

def heightAvg (m n : ℕ) (rho : ℝ) :=
  (A.history m).E fun z => psi (piece (A.seqQ n rho (some z.1) z.2) m 0)

def costBand (J m m' : ℕ) (rho : ℝ) :=
  A.jumpLaw.E (band rho √((J*m:ℕ):ℝ) √((J*m':ℕ):ℝ))

/-- One pigeonhole for all three costs. The input comparison concerns only
single-path averages, before any choice of a good root. -/
theorem pick {J P : ℕ} (hj : 0 < J) (hP : 0 < P) (m : ℕ → ℕ)
    {rho C d : ℝ} (hr : 0 < rho) (hc : A.jumpLaw.E (fun x => x^2) ≤ C)
    (hg : ∀ i, 4*(J*m i) ≤ J*m (i+1))
    (first : A.heightAvg (m 0) (J*m 0) rho ≤ 1+C)
    (last : 0 ≤ A.heightAvg (m P) (J*m P) rho)
    (stepBound : ∀ i < P, A.score hj (m i) rho ≤
      A.heightAvg (m i) (J*m i) rho - A.heightAvg (m (i+1)) (J*m (i+1)) rho +
        A.costBand J (m i) (m (i+1)) rho + d/2)
    (budget : 2*(1+C+(1+2/rho^2+2/rho)*C) ≤ (P:ℝ)*d) :
    ∃ i < P, A.score hj (m i) rho + A.largeCost J (m i) rho + A.adverse J (m i) rho ≤ d := by
  let a := fun j => √((J*m j:ℕ):ℝ)
  have ha (j : ℕ) : 0 ≤ a j := Real.sqrt_nonneg _
  have growth (i : ℕ) : 2*a i ≤ a (i+1) := by
    apply le_of_sq_le_sq _ (ha _)
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    norm_num; exact_mod_cast hg i
  have h := A.total_charge a rho C P hr hc growth ha
  let V := fun i => A.heightAvg (m i) (J*m i) rho
  let D := fun i => A.score hj (m i) rho + A.largeCost J (m i) rho + A.adverse J (m i) rho
  let U := fun i => A.jumpLaw.E (charges rho (a i) (a (i+1))) + d/2
  obtain ⟨i,hi,hi'⟩ := finite_scale_budget_pigeonhole V D U hP (by
    intro i hi
    dsimp only [V,D,U,a,charges,largeCost,adverse,costBand]
    unfold charges
    rw [Avg.add,Avg.add]
    have hh := stepBound i hi
    unfold costBand at hh
    linarith)
  refine ⟨i,hi,hi'.trans ((div_le_iff₀ (by positivity : 0 < (P:ℝ))).mpr ?_)⟩
  unfold V U
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith
