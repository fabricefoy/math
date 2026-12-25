import InterpolationRankBranch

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

def retained (v : Option G) (i : A.Mark) :=
  if A.jump v i ≤ U.rho*√(U.n:ℝ) then A.delta v i else 0

lemma moment (v : Option G) (q : Pt) :
    quad (A.Q U.level v) q =
      (A.nextLaw v).E (fun i => (Launch.proj q (A.retained U v i))^2) := by
  change quad (∑ i, A.kernel v i • outer (A.retained U v i)) q = _
  rw [quad_sum]
  simp_rw [quad_mul,sq_proj]
  rfl

lemma branch_exact (g : G) (q : Pt) (a : Bool) :
    Launch.proj q (A.firstVec g a) = (A.nextLaw (some g)).E
      (fun i => if A.tag g (some i) = a then Launch.proj q (A.delta (some g) i) else 0) := by
  unfold firstVec Launch.proj
  change _ = ∑ i, A.kernel (some g) i * _
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hb : A.tag g (some i) = a <;> simp [hb]; ring

def sample (g : G) (q : Pt) (a : Bool) (i : A.Mark) :=
  if A.tag g (some i) = a then Launch.proj q (A.retained U (some g) i) else 0
def removed (g : G) (a : Bool) (i : A.Mark) :=
  if A.tag g (some i) = a then
    (if A.jump (some g) i ≤ U.rho*√(U.n:ℝ) then 0 else A.jump (some g) i) else 0

lemma branch_error (g : G) (q : Pt) (hq : sqr q = 1) (a : Bool) :
    |A.prob g a * Launch.proj q (S.xi g a) - (A.nextLaw (some g)).E (A.sample U g q a)| ≤
      size (A.prob g a • S.xi g a - A.firstVec g a) +
        (A.nextLaw (some g)).E (A.removed U g a) := by
  let P := A.nextLaw (some g)
  have h := proj_bound hq (A.prob g a • S.xi g a - A.firstVec g a)
  rw [show Launch.proj q (A.prob g a • S.xi g a - A.firstVec g a) =
      A.prob g a * Launch.proj q (S.xi g a) - Launch.proj q (A.firstVec g a)
        by simp [Launch.proj];ring] at h
  apply (abs_sub_le _ (Launch.proj q (A.firstVec g a)) _).trans
  apply add_le_add h
  rw [branch_exact,← Avg.sub]
  have hx (i : A.Mark) := (proj_bound hq (A.delta (some g) i)).trans (A.base_le _ _)
  have hz : Launch.proj q 0 = 0 := by simp [Launch.proj]
  apply abs_le.mpr
  constructor
  · rw [← neg_one_mul,← Avg.mul]
    apply P.mono
    intro i
    dsimp only [sample,retained,removed]
    split_ifs <;> simp [hz]; linarith [(abs_le.mp (hx i)).1]
  · apply P.mono
    intro i
    dsimp only [sample,retained,removed]
    split_ifs <;> simp [hz]; linarith [(abs_le.mp (hx i)).2]

lemma one_bit (g : G) (q : Pt) (hq : sqr q = 1) (a : Bool) {C : ℝ}
    (hc : size (S.xi g a) ≤ C) :
    A.prob g a * Launch.proj q (S.xi g a)^2 ≤
      (A.nextLaw (some g)).E (fun i => A.sample U g q a i ^ 2) +
        2*C*(size (A.prob g a • S.xi g a - A.firstVec g a) +
          (A.nextLaw (some g)).E (A.removed U g a)) := by
  have e := A.branch_error S U g q hq a
  have u := mul_le_mul (mul_le_mul_of_nonneg_left ((proj_bound hq _).trans hc)
    (by norm_num : (0:ℝ) ≤ 2)) e (abs_nonneg _)
    (by have := (show 0 ≤ size (S.xi g a) from sqrt_nonneg _).trans hc; positivity)
  have h' := truncated_branch_mean_bound (univ.filter (fun i : A.Mark => A.tag g (some i) = a))
    (A.kernel (some g)) (A.sample U g q a) (Launch.proj q (S.xi g a)) (fun i _ => A.kernel_pos _ i)
  simp only [sum_filter] at h'
  have p' : A.prob g a = ∑ i, if A.tag g (some i) = a then A.kernel (some g) i else 0 := by
    simp [prob,nextLaw,Avg.finite,mul_ite]
  rw [← p'] at h'
  apply h'.trans
  have h2 (i : A.Mark) : (if A.tag g (some i) = a then A.kernel (some g) i * A.sample U g q a i else 0) =
      A.kernel (some g) i * A.sample U g q a i := by unfold sample; split <;> simp
  have h3 (i : A.Mark) : (if A.tag g (some i) = a then A.kernel (some g) i * A.sample U g q a i ^ 2 else 0) =
      A.kernel (some g) i * A.sample U g q a i ^ 2 := by unfold sample; split <;> simp
  simp only [h2,h3]
  exact add_le_add le_rfl u
