import InterpolationRankTransverse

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

open Launch
namespace Graph
variable (A : Graph G E)

variable {b β br r : ℝ} (U : A.Selected b β br r)

lemma root_moment (hd : A.dominated) {C : ℝ}
    (hc : A.jumpLaw.E (fun x => x^2) ≤ C) (hm : 4 ≤ U.M) :
    (A.history U.n).E (fun x => fnorm (A.rootMatrix U.n U.rho U.M (A.mid x))) ≤ C := by
  have jp (f : A.Past → ℝ) :
      (A.joined U.n).E (fun z => f z.1) = (A.history U.n).E f :=
    congrArg (A.history U.n).E (funext fun x => (A.words U.n (A.mid x)).scalar (f x))
  have h := A.conditional_loss U.n U.rho U.M (fun _ _ => 0)
  have hv (v : Option G) : (if v = none then (0:ℝ) else fnorm (A.rootMatrix U.n U.rho U.M v)) =
      fnorm (A.rootMatrix U.n U.rho U.M v) := by cases v <;> simp [rootMatrix,fnorm]
  simp only [sub_zero,hv] at h
  rw [jp (fun x => fnorm (A.rootMatrix U.n U.rho U.M (A.mid x))),
    jp (fun x => fnorm (A.pastClip U.n U.rho U.M x))] at h
  exact h.trans (A.control_prior hd U.hn hm hc)

lemma root_cost (hd : A.dominated) (hx : A.exitFlow ≤ 1)
    {C : ℝ} (hc : A.jumpLaw.E (fun x => x^2) ≤ C) (hm : 4 ≤ U.M) :
    A.launch.E (fun g => chance (¬ A.thinRoot U g)) ≤
      A.yesMass U.level + 2*C/U.M + (U.n:ℝ)/A.totalLoad := by
  have hu := A.high_fee U hd hx hc hm
  have hyes : A.launch.E (fun g => chance (U.level.good g)) = A.yesMass U.level := by
    change (∑ g : G, A.load g.val / A.totalLoad * chance (U.level.good g)) = _
    simp [yesMass,chance,mul_ite]
  rw [add_assoc,← hyes]
  apply le_trans _ (add_le_add (le_refl (A.launch.E (fun g => chance (U.level.good g)))) hu)
  rw [← Avg.add]
  apply Avg.mono
  intro g
  unfold heavy thinRoot chance
  by_cases hh : fnorm (A.sigma U.n U.rho U.M g) ≤ U.M/2
  · by_cases hg : U.level.good g <;> simp [hh,hg,not_lt.mpr hh]
  · have hn := lt_of_not_ge hh
    simp [hh,hn]; split <;> norm_num
