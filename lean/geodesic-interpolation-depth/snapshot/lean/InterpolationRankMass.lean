import InterpolationRankLarge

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

variable (S : Signal (G := G)) {b β br r : ℝ} (U : A.Selected b β br r)

def thinRoot (g : G) :=
  fnorm (A.sigma U.n U.rho U.M g) ≤ U.M/2 ∧ ¬ U.level.good g

lemma choose_axes : ∃ q : G → Pt, (∀ g, sqr (q g) = 1) ∧
    ∀ g, A.thinRoot U g → quad (U.level.target g) (q g) < U.ell := by
  have aux (g : G) : ∃ q : Pt, sqr q = 1 ∧
      (A.thinRoot U g → quad (U.level.target g) q < U.ell) := by
    by_cases h : A.thinRoot U g
    · have hh : ¬ ∀ z, U.ell * sqr z ≤ quad (U.level.target g) z :=
        fun hw => h.2 ⟨h.1,hw⟩
      obtain ⟨q,hq,hv⟩ := normalized hh
      exact ⟨q,hq,fun _ => hv⟩
    · exact ⟨fun i => if i then 1 else 0,by simp [sqr],fun h' => (h h').elim⟩
  choose q h1 h2 using aux
  exact ⟨q,h1,h2⟩

lemma root_bounds (g : G) (q : Pt) (hq : sqr q = 1) (hl : A.thinRoot U g)
    (h : quad (U.level.target g) q < U.ell) (w : List A.Mark) (hw : w.length = U.n)
    (hok : ¬ A.flag U.n U.rho U.M U.e (some g) w) :
    A.tick U.n (fun v => quad (A.Q U.level v) q) (g,w) ≤ U.ell + U.e := by
  let D := (U.n:ℝ)⁻¹ • ∑ i ∈ range U.n, A.Q U.level (A.state g (w.take i))
  have he : fnorm (D-U.level.target g) ≤ U.e := by
    by_contra! hc
    apply hok
    refine ⟨by simp,hl.1,w,List.prefix_rfl,?_⟩
    rw [hw,div_self (by have := U.hn; positivity : (U.n:ℝ) ≠ 0),one_smul]
    exact hc
  have ht := (quad_norm hq _).trans he
  rw [quad_diff] at ht
  have hid : quad D q = A.tick U.n (fun v => quad (A.Q U.level v) q) (g,w) := by
    unfold D
    rw [quad_mul,quad_sum]
    rfl
  linarith

lemma high_fee (hd : A.dominated) (hx : A.exitFlow ≤ 1)
    {C : ℝ} (hc : A.jumpLaw.E (fun x => x^2) ≤ C) (hm : 4 ≤ U.M) :
    A.launch.E (A.heavy U) ≤ 2*C/U.M + (U.n:ℝ)/A.totalLoad := by
  exact A.heavy_cost U hd hx hc hm

lemma live_energy (hd : A.dominated) (h : ∀ g, 0 ≤ A.energyV S g) :
    A.liveTick U.n (A.energyV S) ≤ A.launch.E (A.energyV S) := by
  exact A.tick_le hd U.hn _ rfl (fun v => by cases v; exact le_rfl; exact h _)

lemma paid_cost (hd : A.dominated)
    (he : A.launch.E (A.mismatch S) ≤ U.c/U.s) :
    A.liveTick U.n (A.costQ S U) ≤ U.t := by
  apply (A.tick_le hd U.hn (ext0 (A.costQ S U)) rfl
    (fun v => by cases v;exact le_rfl;exact A.cost_pos _ _ _)).trans
  change A.launch.E (fun g => A.mismatch S g + A.lost U.level (some g)) ≤ _
  rw [Avg.add]
  have hh : 1 ≤ √(U.n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast U.hn)
  have he' : 0 ≤ U.c/U.s := (A.launch.nnE (f := A.mismatch S)
    (fun g => sum_nonneg fun _ _ => sqrt_nonneg _)).trans he
  have hq : 0 ≤ A.initial (A.lost U.level) := by
    apply A.launch.nnE
    intro g
    change 0 ≤ A.lost U.level (some g)
    exact sum_nonneg fun i _ => mul_nonneg (A.kernel_pos _ _) (by split; exact le_rfl; exact A.jump_nn _ _)
  exact (add_le_add (he.trans (le_mul_of_one_le_left he' hh))
    (le_mul_of_one_le_left hq hh)).trans U.tail
