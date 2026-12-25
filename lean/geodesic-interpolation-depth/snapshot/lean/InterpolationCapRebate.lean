import InterpolationCapLayer

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

def width (C B : ℝ) := B + (8*C+1)
def refund (R : Program N live G) (B C : ℝ) (l : live → ℝ) (j : live) :=
  6*width C B*(32*R.unit*(R.variance j*l j^2))
def prize (R : Program N live G) (B u P A : ℝ) (j : live) (v : Fin N) :=
  if j.val ∈ G ∧ nearby R B j.val v then margin u P A ^ 2 else 0

variable (D : R.Prepared a l s A P u C fan h)
include D
lemma split_view {B : ℝ} (hB : 0 ≤ B) (j : live) (v : Fin N) (i : Fin 3) {g : ℝ}
    (hg : 0 ≤ g)
    (hd : g ≤ R.frac j*(1-R.frac j)*|R.Z i (R.parent j true)-R.Z i (R.parent j false)|)
    (hit : 0 < g → g = margin u P A ∧ j.val ∈ G ∧ nearby R B j.val v) :
    let F := fun w => lensAt (width C B) (R.Z i w-R.Z i v) - lensAt (width C B) 0
    R.defect F j + g^2 ≤ 2*width C B*(32*R.unit*(R.variance j*l j^2)) := by
  have hc := D.budget.cap
  have M : 0 ≤ width C B := by unfold width;positivity
  have hi := lens_split (R.lo j) (R.hi j) M hg hd (c:=R.Z i j.val) (y:=R.Z i v)
    (by
      intro p
      obtain ⟨e,m,x⟩ := hit p
      rw [e]
      exact D.center_inside j m v x i)
  have he := mul_le_mul_of_nonneg_left (D.chart.center i j) (by positivity : 0 ≤ 2*width C B)
  dsimp only [defect] at he ⊢
  linarith only [hi,he]

lemma gain3 {B : ℝ} (hB : 0 ≤ B) (j : live) (v : Fin N) :
    R.defect (fun w => imageCost R (width C B) w v) j +
      prize R B u P A j v ≤ refund R B C l j := by
  let c := fun i w => lensAt (width C B) (R.Z i w-R.Z i v) - lensAt (width C B) 0
  let bill := 2*width C B*(32*R.unit*(R.variance j*l j^2))
  let due := fun i => bill - R.defect (c i) j
  have pos (i : Fin 3) : 0 ≤ due i := by
    refine sub_nonneg.mpr ?_
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using
      D.split_view hB j v i (g:=0) le_rfl
        (mul_nonneg (mul_nonneg (R.lo j) (sub_nonneg.mpr (R.hi j))) (abs_nonneg _))
        (fun bad => (lt_irrefl _ bad).elim)
  have gg : prize R B u P A j v ≤ ∑ i, due i := by
    unfold prize
    split
    · rename_i ht
      obtain ⟨i,hi⟩ := D.gapped j ht.1
      have hg := margin_pos D.budget.fee D.chart.radius D.budget.mult
      refine le_trans ?_ (single_le_sum (fun i _ => pos i) (mem_univ i))
      exact le_sub_iff_add_le'.mpr (D.split_view hB j v i hg.le hi (fun _ => ⟨rfl,ht⟩))
    exact sum_nonneg fun i _ => pos i
  unfold due bill c defect at gg
  simp only [imageCost,defect,refund,sum_sub_distrib,sum_add_distrib,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at gg ⊢
  linarith only [gg]

end Excursion.Program.Prepared
