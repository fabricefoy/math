import InterpolationBlockShift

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

lemma one_block (hd : A.dominated) (n m : ℕ) (rho : ℝ) (k : ℕ) (hk : k+m ≤ n) :
    (A.history n).E (fun x => psi (A.readBlock n m rho (some x.1) x.2 k)) ≤
      A.heightAvg m n rho := by
  change A.launch.E (fun g => (A.words n (some g)).E
    (fun w => psi (A.readBlock n m rho (some g) w k))) ≤ _
  simp_rw [A.read_shift n m rho _ k n hk]
  exact A.decrease_block hd n m rho k

lemma late_block (hd : A.dominated) (n m : ℕ) (rho : ℝ) (k : ℕ) (hk : k+m ≤ n) :
    (A.joined n).E (fun z => psi (A.readBlock n m rho (A.mid z.1) z.2 k)) ≤
      A.heightAvg m n rho := by
  change (A.history n).E (fun x => (A.words n (A.mid x)).E
    (fun w => psi (A.readBlock n m rho (A.mid x) w k))) ≤ _
  simp_rw [A.read_shift n m rho _ k n hk]
  rw [middle]
  have eq (v : Option G) (f : Option G → ℝ) (q : ℕ) :
      A.after q (A.after k f) v = A.after (k+q) f v := by
    induction q generalizing v with
    | zero => rfl
    | succ i ih => simp only [Nat.add_succ,after_succ,step,ih]
  simp only [inLaw,eq]
  exact A.decrease_block hd n m rho (k+n)

lemma both_halves {J : ℕ} (hj : 0 < J) (m : ℕ) (rho : ℝ) (hd : A.dominated) :
    let P := Avg.uniform J hj
    (A.joined (J*m)).E (fun z => (P.E (fun i => psi (A.priorB m J rho z.1 i)) +
      P.E (fun i => psi (A.lateB m J rho z i))) / 2) ≤ A.heightAvg m (J*m) rho := by
  let H := A.joined (J*m)
  let P := Avg.uniform J hj
  have mean (f : A.Run → Fin J → ℝ)
      (h : ∀ i, H.E (fun z => f z i) ≤ A.heightAvg m (J*m) rho) :
      H.E (fun z => P.E (f z)) ≤ A.heightAvg m (J*m) rho := by
    have hu := P.mono (g := fun _ => A.heightAvg m (J*m) rho) h
    rw [P.scalar] at hu
    simpa only [P,Avg.uniform,Avg.finite,H.sum,H.mul] using hu
  have hk (i : Fin J) : i.val*m + m ≤ J*m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
  have ha := mean (fun z i => psi (A.priorB m J rho z.1 i)) (by
    intro i
    change (A.history (J*m)).E (fun x => (A.words (J*m) (A.mid x)).E
      (fun _ => psi (A.priorB m J rho x i))) ≤ _
    simp_rw [Avg.scalar]
    exact A.one_block hd _ _ rho _ (hk i))
  have hb := mean (fun z i => psi (A.lateB m J rho z i))
    (fun i => A.late_block hd _ _ rho _ (hk i))
  change H.E (fun z => (P.E (fun i => psi (A.priorB m J rho z.1 i)) +
      P.E (fun i => psi (A.lateB m J rho z i))) / 2) ≤ _
  simp only [div_eq_mul_inv,H.mulR,H.add]
  linarith
