import InterpolationBlockWord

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

/-- The Jensen gap at the selected scale, measured under the original launch. -/
def jGap {J : ℕ} (hj : 0 < J) (m : ℕ) (rho : ℝ) (z : A.Run) :=
  let P := Avg.uniform J hj
  let X := A.priorB m J rho z.1
  let Y := A.lateB m J rho z
  (P.E (fun i => psi (X i)) + P.E (fun i => psi (Y i))) / 2 -
    psi (Z P Y (P.mat X))

def score {J : ℕ} (hj : 0 < J) (m : ℕ) (rho : ℝ) :=
  (A.joined (J*m)).E (A.jGap hj m rho)

lemma by_half {J : ℕ} (hj : 0 < J) (m : ℕ) (rho : ℝ) (z : A.Run) :
    energy (Avg.uniform J hj) (A.lateB m J rho z)
      ((Avg.uniform J hj).mat (A.priorB m J rho z.1)) ≤ 2*A.jGap hj m rho z := by
  let P := Avg.uniform J hj
  let X := A.priorB m J rho z.1
  let Y := A.lateB m J rho z
  let a := P.mat X
  have h := P.nnE (fun i => gap_pos (X i) (P.mat X))
  rw [P.divergence,sub_self,show dot 0 (grad (P.mat X)) = 0 by simp [dot]] at h
  have hc := gap_control P Y a
  dsimp only [jGap]
  unfold a P X Y at hc
  linarith only [hc,h]

lemma score_pos {J : ℕ} (hj : 0 < J) (m : ℕ) (rho : ℝ) : 0 ≤ A.score hj m rho := by
  apply Avg.nnE
  intro z
  linarith only [A.by_half hj m rho z,
    epos (Avg.uniform J hj) (A.lateB m J rho z) ((Avg.uniform J hj).mat (A.priorB m J rho z.1))]

lemma join_mono (n : ℕ) (f g : A.Run → ℝ) (h : ∀ z, z.2.length = n → f z ≤ g z) :
    (A.joined n).E f ≤ (A.joined n).E g := by
  let d := fun z => min (f z) (g z)
  have he : (A.joined n).E f = (A.joined n).E d := by
    change (A.history n).E (fun x => (A.words n (A.mid x)).E (fun w => f (x,w))) =
      (A.history n).E (fun x => (A.words n (A.mid x)).E (fun w => d (x,w)))
    exact congrArg _ (funext fun x => A.word_length _ _ _ _ fun w hw =>
      (min_eq_left (h (x,w) hw)).symm)
  exact he.le.trans ((A.joined n).mono fun _ => min_le_right _ _)

def weightedLoss {J : ℕ} (hj : 0 < J) (m : ℕ) (rho M : ℝ) (z : A.Run) :=
  let P := Avg.uniform J hj
  let B := A.lateB m J rho z
  let a := P.mat (A.priorB m J rho z.1)
  let S := A.rootMatrix (J*m) rho M (A.mid z.1)
  30 * L M^3*(√(energy P B a)+energy P B a) +
    6*(if A.mid z.1 = none then 0 else drift P B M a S)

theorem word_charge {J m : ℕ} (hj : 0 < J) (hm : 0 < m) (rho M e : ℝ)
    (hM : 4 ≤ M) (he : e ≤ 1) (hf : 16*(M+1) ≤ (J:ℝ)*e)
    (z : A.Run) (hw : z.2.length = J*m) :
    e*chance (A.flag (J*m) rho M e (A.mid z.1) z.2) ≤ A.weightedLoss hj m rho M z := by
  let P := Avg.uniform J hj
  let B := A.lateB m J rho z
  let a := P.mat (A.priorB m J rho z.1)
  let S := A.rootMatrix (J*m) rho M (A.mid z.1)
  rw [chance]
  split
  · rename_i hb
    obtain ⟨hv,hs,u,hu,hu'⟩ := hb
    rw [mul_one]
    simp only [weightedLoss,if_neg hv]
    apply certificate P B a S hM he hs _ hf hj
    change e ≤ √2 * (Avg.uniform J hj).E (fun i => fnorm (piece
      (A.seqQ (J*m) rho (A.mid z.1) z.2) m i.val-S)) + _
    rw [unif_err]
    exact hu'.le.trans (prefix_psd _ _ hm hj (fun i => A.raw_psd _ _ _)
      (by rw [← hw]; exact hu.length_le))
  · rw [mul_zero]
    have := Lpos M
    have he' := epos P B a
    have hn : 0 ≤ drift P B M a S := P.nnE fun _ => nn _
    change 0 ≤ 30*L M^3*(√(energy P B a)+energy P B a)+6*(if _ then 0 else drift P B M a S)
    split <;> positivity

def CM (M : ℝ) := 1000 * (1 + √2*L M^3 + L (M+1)^3)

lemma estimate_E {J : ℕ} (hj : 0 < J) (m : ℕ) (rho M : ℝ) (hm : 0 < M) :
    (A.joined (J*m)).E (A.weightedLoss hj m rho M) ≤
      CM M * (√(A.score hj m rho) + A.score hj m rho) := by
  let D := A.joined (J*m)
  let P := Avg.uniform J hj
  let f := fun z : A.Run => energy P (A.lateB m J rho z) (P.mat (A.priorB m J rho z.1))
  have fp : ∀ z, 0 ≤ f z := fun _ => epos _ _ _
  have bound : D.E f ≤ 2*A.score hj m rho :=
    (D.mono (g := fun z => 2*A.jGap hj m rho z) (A.by_half hj m rho)).trans (D.mul _ _).le
  let g := fun z : A.Run => if A.mid z.1 = none then (0:ℝ) else drift P (A.lateB m J rho z) M
      (P.mat (A.priorB m J rho z.1)) (A.rootMatrix (J*m) rho M (A.mid z.1))
  have comp : D.E g ≤ 4*L M^3 * D.E (fun z => √(f z)) := by
    rw [← D.mul]
    exact A.mean_consistency hj m rho M hm
  change D.E (fun z => 30*L M^3*(√(f z)+f z)+6*g z) ≤ _
  rw [D.add,D.mul,D.add,D.mul]
  have ha := A.score_pos hj m rho
  have hp := Lpos M
  have good := (D.sqrt_avg _ fp).trans (sqrt_le_sqrt bound)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at good
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have ll : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have cc : 120*L M^3 ≤ CM M := by
    unfold CM
    linarith only [mul_le_mul_of_nonneg_right ll (show 0 ≤ L M^3 by positivity),
      pow_nonneg (Lpos (M+1)).le 3, pow_nonneg hp.le 3]
  have h' := good.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  linarith only [comp, mul_le_mul_of_nonneg_left h' (show 0 ≤ L M^3 by positivity),
    mul_le_mul_of_nonneg_left bound (show 0 ≤ L M^3 by positivity),
    mul_le_mul_of_nonneg_right cc (show 0 ≤ √(A.score hj m rho)+A.score hj m rho by positivity),
    mul_nonneg (show 0 ≤ L M^3 by positivity) ha,
    mul_nonneg (show 0 ≤ L M^3 by positivity) (Real.sqrt_nonneg (A.score hj m rho))]

theorem F1_local {J m : ℕ} (hj : 0 < J) (hm : 0 < m) (rho M e : ℝ)
    (hM : 4 ≤ M) (he : e ≤ 1) (hp : 0 < e) (hf : 16*(M+1) ≤ (J:ℝ)*e) :
    (A.history (J*m)).E (fun x => A.riskAt (J*m) rho M e (A.mid x)) ≤
      CM M * (√(A.score hj m rho) + A.score hj m rho)/e := by
  rw [le_div_iff₀ hp]
  change (A.joined (J*m)).E (fun z => chance (A.flag (J*m) rho M e (A.mid z.1) z.2)) * _ ≤ _
  rw [mul_comm, ← Avg.mul]
  apply le_trans _ (A.estimate_E hj m rho M (by linarith))
  exact A.join_mono _ _ _ (A.word_charge hj hm rho M e hM he hf)
