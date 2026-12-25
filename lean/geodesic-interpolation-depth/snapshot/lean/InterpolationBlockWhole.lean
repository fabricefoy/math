import InterpolationBlockHalves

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

lemma joint_mean {J m : ℕ} (hj : 0 < J) (rho : ℝ)
    (x : A.Past) (u : List A.Mark) (hw : x.2.length = J*m) :
    let P := Avg.uniform J hj
    Z P (A.lateB m J rho (x,u)) (P.mat (A.priorB m J rho x)) =
      piece (A.seqQ (J*m) rho (some x.1) (x.2 ++ u)) (J*m + J*m) 0 := by
  have he (v : Option G) (w : List A.Mark) :
      (Avg.uniform J hj).mat (A.blk m J rho v w) =
        ((J*m:ℕ):ℝ)⁻¹ • ∑ i ∈ range (J*m), A.seqQ (J*m) rho v w i :=
    (unif_tensor hj (A.seqQ (J*m) rho v w) m).trans (packed _ _ _)
  simp only [Z,lateB,priorB,he,piece,zero_mul]
  let n := J*m
  have a := A.crop n n rho (some x.1) x.2 u 0 (by omega)
  have b := A.shift_block n n rho (some x.1) x.2 u
  rw [hw] at b
  unfold readBlock at a b
  simp only [zero_add] at a b ⊢
  have hb : ((n:ℝ)⁻¹ • ∑ j ∈ range n, A.seqQ n rho (some x.1) (x.2 ++ u) (n+j)) =
      ((n:ℝ)⁻¹ • ∑ j ∈ range n, A.seqQ n rho (A.mid x) u j) := b
  rw [← a,← hb]
  simp only [sum_range_add,Nat.cast_add,← smul_add,smul_smul]
  rw [← two_mul,mul_inv_rev,mul_comm (2:ℝ)⁻¹]

lemma to_whole {J m : ℕ} (hj : 0 < J) (rho : ℝ) :
    let P := Avg.uniform J hj
    (A.joined (J*m)).E (fun z => psi (Z P (A.lateB m J rho z)
      (P.mat (A.priorB m J rho z.1)))) = A.heightAvg (J*m + J*m) (J*m) rho := by
  let n := J*m
  let P := Avg.uniform J hj
  let R := fun z : A.Run => psi (Z P (A.lateB m J rho z) (P.mat (A.priorB m J rho z.1)))
  change A.launch.E (fun g => (A.words n (some g)).E (fun w =>
    (A.words n (A.mid (g,w))).E fun u => R ((g,w),u))) =
    A.launch.E (fun g => (A.words (n+n) (some g)).E
      fun w => psi (piece (A.seqQ n rho (some g) w) (n+n) 0))
  apply congrArg A.launch.E
  funext g
  rw [split_words]
  apply A.word_length
  intro w hw
  exact congrArg ((A.words n (A.mid (g,w))).E) (funext fun u =>
    congrArg psi (A.joint_mean hj rho (g,w) u hw))

theorem score_step {J m : ℕ} (hj : 0 < J) (hm : 0 < m) {rho : ℝ}
    (hr : 0 < rho) (hd : A.dominated) :
    A.score hj m rho ≤ A.heightAvg m (J*m) rho -
      A.heightAvg (J*m+J*m) (J*(J*m+J*m)) rho +
      A.costBand J m (J*m+J*m) rho := by
  have hj' : J*m ≤ J*(J*m+J*m) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hj)
  let n := J*m
  have h : A.heightAvg (n+n) (J*(n+n)) rho ≤ A.heightAvg (n+n) n rho +
      A.jumpLaw.E (band rho √(n:ℝ) √((J*(n+n):ℕ):ℝ)) := by
    have q := A.path_charge hd (Nat.add_pos_left (Nat.mul_pos hj hm) (J*m))
      (J*(n+n)) n rho (band rho √(n:ℝ) √((J*(n+n):ℕ):ℝ))
      (by simp [band]) (fun _ _ => by unfold band; split <;> positivity)
      (fun v => (Block.flip _ _).le.trans (A.tensor_cost rho n _ hr hj' v))
    exact ((A.history (n+n)).mono fun z => lip
      (piece (A.seqQ (J*(n+n)) rho (some z.1) z.2) (n+n) 0)
      (piece (A.seqQ n rho (some z.1) z.2) (n+n) 0)).trans
        ((Avg.add _ _ _).le.trans (add_le_add le_rfl q))
  unfold n at h
  unfold score jGap
  simp only [Avg.sub]
  rw [A.to_whole hj rho]
  unfold costBand
  have est := A.both_halves hj m rho hd
  dsimp only at est
  apply le_trans (sub_le_sub est (le_refl _))
  linarith only [h]
