import InterpolationBlockCompare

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

def readBlock (n m : ℕ) (rho : ℝ) (v : Option G) (w : List A.Mark) (k : ℕ) :=
  ((m:ℝ)⁻¹) • ∑ j ∈ range m, A.seqQ n rho v w (k+j)

lemma split_words (v : Option G) (k l : ℕ) (f : List A.Mark → ℝ) :
    (A.words (k+l) v).E f =
      (A.words k v).E fun w => (A.words l (w.foldl A.advance v)).E
        fun u => f (w++u) := by
  induction k generalizing v f with
  | zero => simp [words,Avg.unit]
  | succ k ih =>
    rw [Nat.succ_add,draw_eq,draw_eq]
    simp only [ih,List.foldl_cons,List.cons_append]

lemma crop (n m : ℕ) (rho : ℝ) (v : Option G) (w u : List A.Mark)
    (k : ℕ) (hk : k + m ≤ w.length) :
    A.readBlock n m rho v (w++u) k = A.readBlock n m rho v w k := by
  unfold readBlock seqQ
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [List.take_append_of_le_length (by have := mem_range.mp hj;omega)]

lemma shift_block (n m : ℕ) (rho : ℝ) (v : Option G) (w u : List A.Mark) :
    A.readBlock n m rho v (w++u) w.length =
      A.readBlock n m rho (w.foldl A.advance v) u 0 := by
  simp [readBlock,seqQ,List.take_append,List.foldl_append]

def testB (n m : ℕ) (rho : ℝ) (v : Option G) :=
  (A.words m v).E fun w => psi (A.readBlock n m rho v w 0)

lemma read_shift (n m : ℕ) (rho : ℝ) (v : Option G) (k t : ℕ) (ht : k+m ≤ t) :
    (A.words t v).E (fun w => psi (A.readBlock n m rho v w k)) =
      A.after k (A.testB n m rho) v := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_assoc,A.split_words]
  apply A.word_length
  intro w hw
  rw [← hw,A.split_words]
  change (A.words m (w.foldl A.advance v)).E (fun u =>
    (A.words l (u.foldl A.advance (w.foldl A.advance v))).E
    (fun y => psi (A.readBlock n m rho v (w++(u++y)) w.length))) = _
  apply A.word_length
  intro u hu
  simp_rw [shift_block]
  have eq (y : List A.Mark) := A.crop n m rho (w.foldl A.advance v) u y 0 (by omega)
  simp_rw [eq, Avg.scalar]

lemma decrease_block (hd : A.dominated) (n m : ℕ) (rho : ℝ) (k : ℕ) :
    A.inLaw (A.after k (A.testB n m rho)) ≤ A.heightAvg m n rho := by
  let f := A.testB n m rho
  have hp (v : Option G) : 1 ≤ f v := by
    rw [← (A.words m v).scalar 1]
    apply Avg.mono
    intro w
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h0 : f none = 1 := by
    have h (w : List A.Mark) : w.foldl A.advance none = none := by
      induction w with
      | nil => rfl
      | cons a w ih => exact ih
    have hz : A.pastQ n rho none = 0 := by
      apply sum_eq_zero;intro i _
      ext; simp [outer,delta]
    simp [f,testB,readBlock,seqQ,h,hz,psi,fnorm,Avg.scalar]
  have u := A.decrease hd k (fun v => f v-1) (by simp [h0]) (fun v => sub_nonneg.mpr (hp v))
  have eq (v : Option G) : A.after k (fun v => f v-1) v = A.after k f v-1 := by
    unfold after
    rw [Avg.sub,Avg.scalar]
  simp only [eq,inLaw,Avg.sub,Avg.scalar] at u
  apply le_trans ((sub_le_sub_iff_right 1).mp u)
  unfold f testB readBlock heightAvg piece
  simp only [zero_mul]
  exact le_rfl
