import InterpolationGainData
import InterpolationGateBudget

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open ReplayFlow JoinInstruction
open scoped unitInterval
variable {N : ℕ} {L : Finset (Fin N)}

/-- Each original join has one vertex. Indices increase towards the generators. -/
structure Tape (N : ℕ) (L : Finset (Fin N)) where
  op : ↥L → JoinInstruction (Fin N)
  left : ∀ i, i.val < (op i).left
  right : ∀ i, i.val < (op i).right

namespace Tape
variable (D : Tape N L)
def mean (f : Fin N → ℝ) (i : ↥L) := Program.mix (D.op i).fraction
  (f (D.op i).left) (f (D.op i).right)
def kernel (i : ↥L) (j : Fin N) := D.mean (fun v => if v=j then 1 else 0) i
def tau (i : ↥L) := (1-((D.op i).fraction:ℝ))*(D.op i).fraction

lemma forward (i : ↥L) (j : Fin N) (hj : j ≤ i.val) : D.kernel i j = 0 := by
  simp [kernel, mean, Program.mix, (hj.trans_lt (D.left i)).ne', (hj.trans_lt (D.right i)).ne']

lemma kernel_nn (g : ↥L) (j : Fin N) : 0 ≤ D.kernel g j := by
  unfold kernel mean Program.mix
  have := (D.op g).fraction.property
  dsimp only
  split_ifs <;> exact add_nonneg (mul_nonneg (sub_nonneg.mpr this.2) (by norm_num))
    (mul_nonneg this.1 (by norm_num))

def Balance (out : Fin N) (w : Fin N → ℝ) :=
  ∀ v, w v = (if v=out then 1 else 0) + ∑ g : L, w g.val * D.kernel g v

def pullOne (D : Tape N L) (g : L) (i : Fin N) : JoinInstruction (Fin N) :=
  if i = g.val then D.op g else ⟨i,i,⟨0,le_rfl,zero_le_one⟩⟩

lemma pull_eq (g : L) (w : Fin N → ℝ) (i : Fin N) :
    pull (D.pullOne g) w i = (if i = g.val then 0 else w i)+w g.val*D.kernel g i := by
  have ht := sum_pull_mul (D.pullOne g) w (fun v => if v=i then 1 else 0)
  rw [show (∑ k, pull (D.pullOne g) w k * (if k=i then 1 else 0)) = pull (D.pullOne g) w i by simp] at ht
  rw [ht]
  trans ∑ k : Fin N, ((if k = i ∧ i ≠ g.val then w i else 0)+
    (if k=g.val then w g.val*D.kernel g i else 0))
  · apply sum_congr rfl
    intro k _
    by_cases h : k = g.val
    · subst k; simp [pullOne, kernel,mean,Program.mix]
      exact fun he hn => False.elim (hn he.symm)
    · simp [pullOne,h]
      split_ifs <;> simp_all
  rw [sum_add_distrib]
  by_cases h : i = g.val <;> simp [h]

def frontier (S : Finset ↥L) (w : Fin N → ℝ) (i : Fin N) :=
  if ∃ j ∈ S, j.val = i then 0 else w i

def atCut (out : Fin N) (S : Finset ↥L) (w : Fin N → ℝ) :=
  ∀ v, w v = (if v=out then 1 else 0) + ∑ g ∈ S, w g.val*D.kernel g v

def push (g : L) (w : Fin N → ℝ) (i : Fin N) := w i + w g.val*D.kernel g i

lemma before (w : Fin N → ℝ) (g : L) (v : Fin N) (hv : v ≤ g.val) :
    D.push g w v = w v := by simp [push,D.forward _ _ hv]

lemma extend (out : Fin N) (S : Finset ↥L) (w : Fin N → ℝ)
    (g : L) (hg : ∀ i ∈ S, i < g) (h : D.atCut out S w) :
    D.atCut out (insert g S) (D.push g w) := by
  intro v
  have hn : g ∉ S := fun e => lt_irrefl _ (hg g e)
  rw [sum_insert hn,D.before w g g.val le_rfl]
  have hsum : (∑ i ∈ S, D.push g w i.val*D.kernel i v) =
      ∑ i ∈ S, w i.val * D.kernel i v := by
    exact sum_congr rfl fun i hi => by rw [D.before w g i.val (hg i hi).le]
  rw [hsum, push]
  linarith only [h v]

lemma across (S : Finset ↥L) (w : Fin N → ℝ)
    (g : L) (hg : ∀ i ∈ S, i < g) :
    frontier (insert g S) (D.push g w) = pull (D.pullOne g) (frontier S w) := by
  funext v
  have hn : frontier S w g.val = w g.val := if_neg (by
    rintro ⟨i,hi,h⟩; exact (ne_of_lt (hg i hi)) (Subtype.ext h))
  rw [D.pull_eq,hn]
  by_cases h : v = g.val
  · subst v; simp [frontier,D.forward g g.val le_rfl]
  by_cases k : ∃ i ∈ S, i.val=v
  · obtain ⟨i,hi,rfl⟩ := k
    have h0 : D.kernel g i.val = 0 := D.forward g i.val (hg i hi).le
    have ht : frontier S w i.val = 0 := if_pos ⟨i,hi,rfl⟩
    rw [if_neg h,ht,h0,frontier,if_pos ⟨i,mem_insert_of_mem hi,rfl⟩,mul_zero,add_zero]
  · have he : ¬∃ i ∈ insert g S, i.val=v := by
      rintro ⟨i,hi,rfl⟩
      rcases mem_insert.mp hi with eq|hs
      · exact h (congrArg Subtype.val eq)
      exact k ⟨i,hs,rfl⟩
    rw [if_neg h,frontier,if_neg he,frontier,if_neg k]
    rfl

end Tape
end Witness
end Excursion
