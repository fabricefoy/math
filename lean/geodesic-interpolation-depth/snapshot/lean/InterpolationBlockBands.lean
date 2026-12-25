import InterpolationBlockSelected

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

def band (rho a b x : ℝ) := if rho*a < x ∧ x ≤ rho*b then x^2 else 0
def miss (rho a x : ℝ) := if rho*a < x then a^2 else 0
def excess (rho a x : ℝ) := if x ≤ rho*a then 0 else a*x
def charges (rho a b x : ℝ) := band rho a b x + miss rho a x + excess rho a x

lemma band_sum (a : ℕ → ℝ) (rho x : ℝ) (P : ℕ) (hr : 0 < rho)
    (hg : ∀ j, 2*a j ≤ a (j+1)) (ha : ∀ j, 0 ≤ a j) :
    ∑ i ∈ range P, band rho (a i) (a (i+1)) x ≤ x^2 := by
  suffices hh : ∑ i ∈ range P, band rho (a i) (a (i+1)) x ≤
      (if x ≤ rho*a P then x^2 else 0) by
    exact hh.trans (by split <;> simp [sq_nonneg])
  induction P with
  | zero => simp; split <;> positivity
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left (show a k ≤ a (k+1) by linarith [hg k,ha k]) hr.le
    rw [sum_range_succ]
    rw [band]
    by_cases hl : x ≤ rho*a k
    · rw [if_pos (hl.trans h),if_neg (fun hh => (not_lt.mpr hl) hh.1),add_zero]
      rwa [if_pos hl] at ih
    · rw [if_neg hl] at ih
      split <;> split <;> linarith [sq_nonneg x]

lemma charges_sum (a : ℕ → ℝ) (rho x : ℝ) (P : ℕ) (hr : 0 < rho)
    (hx : 0 ≤ x) (hg : ∀ j, 2*a j ≤ a (j+1)) (ha : ∀ j, 0 ≤ a j) :
    ∑ i ∈ range P, charges rho (a i) (a (i+1)) x ≤
      (1+2/rho^2+2/rho)*x^2 := by
  obtain ⟨h,k⟩ := geometric_jump_charges a P hr hx ha hg
  have b := band_sum a rho x P hr hg ha
  have he (i : ℕ) : excess rho (a i) x = if rho*a i < x then a i*x else 0 := by
    unfold excess; split <;> rename_i h
    · rw [if_neg (not_lt.mpr h)]
    · rw [if_pos (not_le.mp h)]
  simp only [charges,miss,he,sum_add_distrib]
  exact (add_le_add (add_le_add b h) k).trans (by apply le_of_eq; ring)

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
namespace Graph
variable (A : Graph G E)

def jumpLaw := A.launch.bind fun g => (A.nextLaw (some g)).map (A.jump (some g))

lemma jump_nn (v : Option G) (i : A.Mark) : 0 ≤ A.jump v i :=
  (show 0 ≤ size _ from Real.sqrt_nonneg _).trans (A.base_le v i)

lemma initial_sum (f : ℝ → ℝ) :
    A.jumpLaw.E f = A.initial (fun v => ∑ i, A.kernel v i * f (A.jump v i)) := rfl

lemma total_charge (a : ℕ → ℝ) (rho C : ℝ) (P : ℕ) (hr : 0 < rho)
    (hc : A.jumpLaw.E (fun x => x^2) ≤ C)
    (hg : ∀ j, 2*a j ≤ a (j+1)) (ha : ∀ j, 0 ≤ a j) :
    ∑ i ∈ range P, A.jumpLaw.E (charges rho (a i) (a (i+1))) ≤
      (1+2/rho^2+2/rho)*C := by
  rw [← Avg.sum A.jumpLaw (range P) (fun x i => charges rho (a i) (a (i+1)) x)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+2/rho^2+2/rho))
  rw [← Avg.mul]
  exact A.launch.mono (fun g => (A.nextLaw (some g)).mono
    (fun i => charges_sum a rho _ P hr (A.jump_nn (some g) i) hg ha))
