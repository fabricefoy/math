import InterpolationTraceSpan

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

variable {R}
def loadFloor (h C : ℝ) := min 1 (2*h/C)
def buffer (P : ℝ) := 10^6*(1+P)^4

lemma relaunch {t : ℝ} (B : R.Band l s A P E u C) (f : G → ℝ)
    (hf : ∀ g, f g ≤ t*R.variance (R.selectedGate g)*l (R.selectedGate g)^2) (ht : 0 ≤ t) :
    (R.graph.totalLoad/s^2)*R.graph.launch.E f ≤ t*E := by
  have hn : (∑ g : G, R.graph.load g.val*f g) ≤ t*∑ i : live, R.cost l i := by
    have eqn : (∑ g : G, R.graph.load g.val*f g) ≤ ∑ i : live, t*R.cost l i := by
      let J := univ.image (fun g : G => R.selectedGate g)
      have he := sum_image (g := R.selectedGate) (s := (univ : Finset ↥G)) (f := fun i => t*R.cost l i)
        (fun i _ j _ h => Subtype.ext (show i.val = j.val from congrArg (fun k : ↥live => k.val) h))
      apply le_trans (b := ∑ i ∈ J, t*R.cost l i)
      · unfold J
        rw [he]
        exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hf i) (R.positive i.val).le).trans_eq
          (by change R.visits (R.selectedGate i).val * _ = _; unfold cost linear; ring)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
        mul_nonneg ht (by
          unfold cost linear
          convert mul_nonneg (mul_nonneg (R.positive i.val).le (R.variance_nn i)) (sq_nonneg (l i)) using 1
          ring))
    rwa [← mul_sum] at eqn
  have hp := R.graph.positive
  have hs := B.scale
  change _*(∑ g : G, R.graph.load g.val / R.graph.totalLoad*f g) ≤ _
  rw [div_mul_eq_mul_div,mul_sum]
  simp_rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
  rw [div_le_iff₀ (by positivity)]
  linarith only [hn,mul_le_mul_of_nonneg_left B.energy ht]

namespace Bounds
variable (H : R.Bounds l s P) (B : R.Band l s A P E u C)
include H

lemma delta_sq (g : G) :
    sqr (Graph.diffV (R.witnessSignal R.Kgood) g) ≤ 64*l (R.selectedGate g)^2 := by
  let j := R.selectedGate g
  have hh : Graph.diffV (R.witnessSignal R.Kgood) g =
      R.graph.base (R.parent j true) - R.graph.base (R.parent j false) := by
    simp [Graph.diffV,witnessSignal,graph,j,smul_sub]
  rw [hh]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans ((R.square_formula _ _).symm.le.trans (H.step j))

lemma planar (S : Witness.Segments R a l) (g : G) :
    sqr (Graph.diffV (R.witnessSignal R.Kgood) g) ≤ 8*l (R.selectedGate g)^2 := by
  let j := R.selectedGate g
  have hy : |R.dy j| ≤ 2*l j := by
    obtain ⟨_,_,_,h0⟩ := S.link j
    rw [h0,abs_div,abs_of_pos R.hu,div_le_iff₀ R.hu]
    have h := (S.arc j).endpoint_speed 1 (.inr rfl) 1 ⟨zero_le_one,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
    simpa only [sub_zero,abs_one,mul_one,one_mul,mul_left_comm,mul_comm,mul_assoc] using h
  rw [sqr,(R.delta_at g).1,(R.delta_at g).2]
  change R.dx j ^2 + R.dy j ^2 ≤ _
  linarith only [sq_le_sq.mpr ((S.speed j).trans (le_abs_self _)),
    sq_le_sq.mpr (hy.trans (le_abs_self _))]

lemma signal_cap (S : Witness.Segments R a l) (g : G) :
    |Graph.signalY (R.witnessSignal R.Kgood) g| ≤
    2*R.variance (R.selectedGate g)*l (R.selectedGate g)^2 := by
  let d := Graph.diffV (R.witnessSignal R.Kgood) g
  have k := R.phase_coeff g
  have h := H.planar S g
  rw [Graph.signalY,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right k (abs_nonneg _)) ?_
  rw [R.parent_factor]
  have hv := R.variance_nn (R.selectedGate g)
  change R.variance _ * |d false|/2 * |d true| ≤ _
  have hx : |d false| * |d true| ≤ 4*l (R.selectedGate g)^2 := by
    change sqr d ≤ _ at h
    unfold sqr at h
    linarith only [h,sq_nonneg (|d false|-|d true|),sq_abs (d true),sq_abs (d false)]
  linarith only [mul_le_mul_of_nonneg_left hx hv]

include B

omit H B in
lemma coeff_range (x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |coeff t x y| ≤ 2*((1-t)*t) := by
  have hv := mul_nonneg (sub_nonneg.mpr ht') ht
  by_cases hxy : y=x
  · subst y; rw [coeff_zero,abs_zero]; positivity
  rw [coeff,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
  have hx := cos_lip (mix t x y) x
  have hy := cos_lip (mix t x y) y
  rw [show mix t x y-x = t*(y-x) by unfold mix; ring,abs_mul,abs_of_nonneg ht] at hx
  rw [show mix t x y-y = -((1-t)*(y-x)) by unfold mix; ring,abs_neg,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ht')] at hy
  rw [show Real.cos (mix t x y)-mix t (Real.cos x) (Real.cos y) =
      (1-t)*(Real.cos (mix t x y)-Real.cos x)+t*(Real.cos (mix t x y)-Real.cos y) by
        unfold mix; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hy ht]

omit H in
lemma mass_floor (S : Witness.Segments R a l) {h : ℝ}
    (gain : 2*h ≤ (R.graph.totalLoad/s^2)*R.graph.launch.E (Graph.signalY (R.witnessSignal R.Kgood)))
    (hc : ∀ j : ↥live, j.val ∈ G → l j ≤ C) :
    loadFloor h C*s^2 ≤ R.graph.totalLoad := by
  have hs := B.scale
  have hC' := B.cap
  have upper (g : G) : Graph.signalY (R.witnessSignal R.Kgood) g ≤ C := by
    let j := R.selectedGate g
    have hy : |R.dy j| ≤ 2*l j := by
      obtain ⟨_,_,_,h0⟩ := S.link j
      rw [h0,abs_div,abs_of_pos R.hu,div_le_iff₀ R.hu]
      have h := (S.arc j).endpoint_speed 1 (.inr rfl) 1 ⟨zero_le_one,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
      simpa only [sub_zero,abs_one,mul_one,one_mul,mul_left_comm,mul_comm,mul_assoc] using h
    have k : |R.Kgood g| ≤ 2*R.variance j := coeff_range _ _ _ (R.lo j) (R.hi j)
    have kc : |R.Kgood g| ≤ 1/2 := by linarith [R.variance_cap j]
    rw [Graph.signalY,(R.delta_at g).2]
    apply (le_abs_self _).trans
    rw [abs_mul]
    change |R.Kgood g| * |R.dy j| ≤ C
    linarith only [mul_le_mul kc hy (abs_nonneg _) (by norm_num),hc j g.property]
  have ub : R.graph.launch.E (Graph.signalY (R.witnessSignal R.Kgood)) ≤ C := by
    exact (R.graph.launch.mono upper).trans_eq (R.graph.launch.scalar _)
  have ht := R.graph.positive
  have hi := gain.trans (mul_le_mul_of_nonneg_left ub (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg s)) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hC']
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hi
  linarith only [hi]

end Bounds

end Program
end Excursion
