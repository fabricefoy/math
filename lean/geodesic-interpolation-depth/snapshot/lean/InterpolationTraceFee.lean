import InterpolationTraceBranch

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)
variable {l : ↥live → ℝ} {a s A P E u C : ℝ}

def ticket (l : ↥live → ℝ) (L : ℝ) (e : Label live) := L * (R.variance e.1*l e.1^2)
lemma ticket_nn {L : ℝ} (h : 0 ≤ L) (e : Label live) : 0 ≤ R.ticket l L e :=
  mul_nonneg h (mul_nonneg (R.variance_nn _) (sq_nonneg _))

lemma split_label (j : live) (f : Label live → ℝ) :
    (∑ i ∈ R.graph.out j.val, R.graph.flow i*f i) =
      R.visits j.val * mix (R.frac j) (f (j,false)) (f (j,true)) := by
  simp [Graph.out,graph,sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,Subtype.val_inj,edgeLoad,mix]
  ring

lemma check_step (F : Fin N → ℝ) {L : ℝ}
    (localFee : ∀ j : live, - R.defect F j ≤ L*(R.variance j * l j^2)) (v : Fin N) :
    R.graph.stepBound F (R.ticket l L) v := by
  unfold Graph.stepBound
  by_cases hv : v ∈ live
  · let i : live := ⟨v,hv⟩
    change (∑ e ∈ R.graph.out i.val, R.graph.flow e * (F (R.graph.head e)-F i.val)) ≤
      ∑ e ∈ R.graph.out i.val, R.graph.flow e * R.ticket l L e
    rw [split_label,split_label]
    apply mul_le_mul_of_nonneg_left _ (R.positive _).le
    have h := localFee i
    unfold defect at h
    change mix (R.frac i) (F (R.parent i false)-F i.val) (F (R.parent i true)-F i.val)
      ≤ mix (R.frac i) (L*(R.variance i*l i^2)) (L*(R.variance i*l i^2))
    unfold mix at *
    linarith only [h]
  have hh : R.graph.out v = ∅ := by
    ext e
    apply iff_of_false _ (by simp)
    intro h
    have hh : R.graph.tail e = v := by simpa only [Graph.out,mem_filter,mem_univ,true_and] using h
    rw [← hh] at hv
    exact hv e.1.property
  rw [hh,sum_empty,sum_empty]

lemma exact_ticket (L : ℝ) :
    ∑ i, R.graph.flow i * R.ticket l L i = L * ∑ g : live, R.cost l g := by
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool,graph,edgeLoad,ticket,cost,linear,if_true,Bool.false_eq_true,if_false]
  ring

lemma mean_charge (B : R.Band l s A P E u C) (hi : ∀ v, R.graph.incoming v ≤ R.graph.load v)
    {L : ℝ} (hp : 0 ≤ L) :
    R.graph.totalLoad * R.graph.initial (R.graph.costAt (R.ticket l L)) ≤ L*(E*s^2) := by
  apply (R.graph.launch_charge hi _ (R.ticket_nn hp)).trans
  rw [R.exact_ticket]
  exact mul_le_mul_of_nonneg_left B.energy hp

def micro (x : Fin N → ℝ) (g : G) (b : Bool) (i : R.graph.Mark) :=
  if R.graph.tag g (some i) = b then x (R.graph.tip g i)-x (R.parent (R.selectedGate g) b) else 0

lemma signed_fee (x : Fin N → ℝ) {L : ℝ} (hp : 0 ≤ L)
    (loc : ∀ j : live, |R.defect x j| ≤ L*(R.variance j*l j^2))
    (g : G) (b : Bool) :
    |∑ i, R.graph.kernel (some g) i * R.micro x g b i| ≤ R.graph.bill (R.ticket l L) g := by
  let y := x (R.parent (R.selectedGate g) b)
  have h (σ : ℝ) (hs : |σ|=1) :
      σ*(∑ i, R.graph.kernel (some g) i * R.micro x g b i) ≤ R.graph.bill (R.ticket l L) g := by
    let F := fun v => σ*(x v-y)
    have st : ∀ v, R.graph.stepBound F (R.ticket l L) v := by
      apply R.check_step
      intro i
      rw [show -R.defect F i = -σ*R.defect x i by simp only [F,defect]; ring]
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_neg,hs,one_mul]
      exact loc i
    have h0 (e) (he : e ∈ R.graph.out g.val) (he' : R.graph.bit e = b) : F (R.graph.head e)=0 := by
      have hh : R.graph.tail e = g.val := by simpa [Graph.out] using he
      have heq : e.1 = R.selectedGate g := Subtype.ext hh
      change e.2 = b at he'
      change σ*(x (R.parent e.1 e.2)-y) = 0
      rw [he',heq,sub_self,mul_zero]
    apply le_trans _ (R.graph.branch_affine g b F _ (R.ticket_nn hp) st h0)
    rw [mul_sum,Graph.labelledMean]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold micro F y; split <;> ring)
  exact abs_le.mpr ⟨by linarith only [h (-1) (by norm_num)], by linarith only [h 1 (by norm_num)]⟩

end Program
end Excursion
