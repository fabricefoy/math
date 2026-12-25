import InterpolationBlockCharge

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

lemma raw_psd (n : ℕ) (rho : ℝ) (v : Option G) :
    fnorm (A.pastQ n rho v) ≤ tr (A.pastQ n rho v) := by
  unfold pastQ
  apply (total_norm _ _).trans
  rw [trace_add]
  refine sum_le_sum fun i _ => ?_
  rw [scale_norm,abs_of_nonneg (A.kernel_pos _ _),outer_size]
  simp [tr,outer,sqr,mul_add,pow_two]

def seqQ (n : ℕ) (rho : ℝ) (v : Option G) (w : List A.Mark) (i : ℕ) :=
  A.pastQ n rho ((w.take i).foldl A.advance v)
def blk (m J : ℕ) (rho : ℝ) (v : Option G) (w : List A.Mark) (i : Fin J) :=
  piece (A.seqQ (J*m) rho v w) m i.val

lemma unif_tensor {J : ℕ} (hj : 0 < J) (X : ℕ → Tensor) (m : ℕ) :
    (Avg.uniform J hj).mat (fun i => piece X m i.val) = meanB X m J := by
  ext a
  simp [Avg.mat,Avg.uniform,Avg.finite,meanB,sum_apply,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => piece X m i a)]
  exact Or.inl rfl

lemma unif_err {J : ℕ} (hj : 0 < J) (X : ℕ → Tensor) (m : ℕ) (S : Tensor) :
    (Avg.uniform J hj).E (fun i => fnorm (piece X m i.val-S)) = errB X m J S := by
  simp [Avg.uniform,Avg.finite,errB,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => fnorm (piece X m i-S))]
  exact Or.inl rfl

lemma past_eq {J : ℕ} (hj : 0 < J) (m : ℕ) (rho M : ℝ) (x : A.Past) :
    A.pastClip (J*m) rho M x =
      clip M ((Avg.uniform J hj).mat (A.blk m J rho (some x.1) x.2)) := by
  unfold blk
  rw [unif_tensor,packed]
  rfl

def flag (n : ℕ) (rho M e : ℝ) (v : Option G) (w : List A.Mark) : Prop :=
  v ≠ none ∧ fnorm (A.rootMatrix n rho M v) ≤ M/2 ∧
  ∃ l : List A.Mark, l <+: w ∧
    e < fnorm (((n:ℝ)⁻¹ • (∑ i ∈ range l.length, A.seqQ n rho v w i)) -
      (l.length / (n:ℝ)) • A.rootMatrix n rho M v)

lemma live_flag (H : Level (G := G)) (M e : ℝ) (g : G) (w : List A.Mark)
    (ht : H.target = A.sigma H.n H.rho M) :
    A.flag H.n H.rho M e (some g) w ↔ A.failWord H M e g w := by
  simp only [flag,failWord,ne_eq,reduceCtorEq,not_false_eq_true,true_and,rootMatrix,ht]
  apply and_congr_right
  intro _
  refine exists_congr fun l => and_congr_right fun hl => ?_
  have h (i : ℕ) (hi : i ∈ range l.length) :
      A.seqQ H.n H.rho (some g) w i = A.Q H (A.state g (l.take i)) := by
    obtain ⟨u,rfl⟩ := hl
    rw [seqQ,List.take_append_of_le_length (mem_range.mp hi).le]
    rfl
  rw [sum_congr rfl h]

def riskAt (n : ℕ) (rho M e : ℝ) (v : Option G) :=
  (A.words n v).E fun w => chance (A.flag n rho M e v w)
lemma start_risk (H : Level (G := G)) (M e : ℝ)
    (ht : H.target = A.sigma H.n H.rho M) :
    A.prefixRisk H M e = A.inLaw (A.riskAt H.n H.rho M e) := by
  unfold prefixRisk
  simp only [grow_eq,List.nil_append]
  change (∑ g : G, A.load g.val / A.totalLoad * (A.words H.n (some g)).E
    (fun w => chance (A.failWord H M e g w))) = _
  simp_rw [← A.live_flag H M e _ _ ht]
  rfl

theorem launch_once (hd : A.dominated) (hf : A.exitFlow ≤ 1) (H : Level (G := G)) (M e : ℝ)
    (ht : H.target = A.sigma H.n H.rho M) :
    A.prefixRisk H M e ≤ (A.joined H.n).E (fun z =>
      chance (A.flag H.n H.rho M e (A.mid z.1) z.2)) + (H.n:ℝ)/A.totalLoad := by
  rw [A.start_risk _ _ _ ht]
  apply (A.relaunch hd H.n (A.riskAt H.n H.rho M e) _ _).trans
  · exact add_le_add le_rfl (A.exit_rate hf H.n hd)
  · simp [riskAt,flag,chance,Avg.scalar]
  · intro v
    unfold riskAt
    conv_rhs => rw [← (A.words H.n v).scalar 1]
    exact Avg.mono _ fun _ => by unfold chance;split <;> norm_num

def priorB (m J : ℕ) (rho : ℝ) (x : A.Past) := A.blk m J rho (some x.1) x.2
abbrev Run := A.Past × List A.Mark
def lateB (m J : ℕ) (rho : ℝ) (z : A.Run) := A.blk m J rho (A.mid z.1) z.2

theorem mean_consistency {J : ℕ} (hj : 0 < J) (m : ℕ) (rho M : ℝ) (hm : 0 < M) :
    let P := Avg.uniform J hj
    let H := A.joined (J*m)
    H.E (fun z => if A.mid z.1 = none then 0 else
      drift P (A.lateB m J rho z) M ((P.mat (A.priorB m J rho z.1)))
        (A.rootMatrix (J*m) rho M (A.mid z.1))) ≤
    H.E (fun z => 4*L M^3 * √(energy P (A.lateB m J rho z) (P.mat (A.priorB m J rho z.1)))) := by
  intro P H
  have h := fun i : Fin J => A.conditional_loss (J*m) rho M
    (fun v w => clip M (A.blk m J rho v w i))
  let ca := fun i (z : A.Run) => if A.mid z.1 = none then 0 else
    fnorm (A.rootMatrix (J*m) rho M (A.mid z.1) - clip M (A.lateB m J rho z i))
  let cb := fun i (z : A.Run) => fnorm (A.pastClip (J*m) rho M z.1 - clip M (A.lateB m J rho z i))
  have move (f : Fin J → A.Run → ℝ) :
      H.E (fun z => P.E (fun i => f i z)) = P.E (fun i => H.E (f i)) := by
    simp only [P,Avg.uniform,Avg.finite,H.sum,H.mul]
  have step := P.mono (f := fun i => H.E (ca i)) (g := fun i => H.E (cb i)) h
  rw [← move,← move] at step
  refine le_trans ?_ (step.trans ?_)
  · apply H.mono
    intro z
    unfold ca drift
    split
    · simp [*,P.scalar]
    · simp [*]
  · apply H.mono
    intro z
    simp only [cb,past_eq A hj]
    exact between _ _ _ hm
