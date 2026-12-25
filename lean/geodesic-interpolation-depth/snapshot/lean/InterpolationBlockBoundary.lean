import InterpolationBlockRisk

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

variable [Fintype V]
/-- Total load lost before the next live visit. The program has unit source mass. -/
theorem exit_one (hi : ∀ v, A.incoming v ≤ A.load v)
    (source : ∑ v, (A.load v-A.incoming v) ≤ 1) : A.exitFlow ≤ 1 := by
  let f := fun v : Option G => chance (v ≠ none)
  have hf : f none = 0 := by simp [f,chance]
  have hp (v) : 0 ≤ f v := by simp [f,chance];split <;> norm_num
  let t := A.pot f
  let fee := fun v => ∑ i ∈ A.out v, A.flow i * t (A.head i)
  have nt (v : V) : 0 ≤ t v := by
    refine Finset.sum_nonneg fun l _ => mul_nonneg (A.weight_nonneg _) ?_
    unfold value
    split
    · apply hp
    · exact le_rfl
  have he (v : V) : fee v = A.load v * ∑ i ∈ A.out v, (A.flow i/A.load v) * t (A.head i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by have := A.pos v; field_simp
  have hflow : ∑ v, fee v = ∑ v, A.incoming v * t v := by
    unfold fee out
    rw [group_at A.tail,← group_at A.head]
    exact Finset.sum_congr rfl fun v _ => by
      unfold incoming
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i h => by rw [(Finset.mem_filter.mp h).2]
  have ht (v : V) : t v ≤ 1 := by
    apply le_trans _ (A.mass_onward v A.stop).le
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (A.weight_nonneg _)
      (by unfold value; split <;> simp [f,chance])
  let margin := fun v => A.load v * t v - fee v
  have hzero (v : V) (hv : v ∉ G) (hvout : ∃ i, A.tail i = v) : margin v = 0 := by
    unfold margin
    apply sub_eq_zero.mpr
    rw [he]
    unfold t
    rw [potential_eq A f v, if_neg (by simp [halt,hv,hvout])]

  have charge (g : G) : A.load g.val * A.step (fun v => chance (v = none)) (some g) = margin g.val := by
    have hc : A.step (fun v => chance (v = none)) (some g) + A.step f (some g) = 1 := by
      rw [step,step,← Finset.sum_add_distrib,← A.kernel_total (some g)]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp [f,chance];split <;> simp [*]
    have gt : t g.val = 1 := by
      dsimp [t]
      rw [potential_eq,if_pos (show A.halt g.val from .inl g.property)]
      simp [value,g.property,f,chance]
    unfold margin
    rw [gt,he,← A.next_val f hf]
    unfold step at hc ⊢
    linear_combination A.load g.val * hc
  have hz (v : V) (hv : v ∉ G) : 0 ≤ margin v := by
    by_cases hh : ∃ i, A.tail i = v
    · exact (hzero v hv hh).symm.le
    have ho : A.out v = ∅ := by ext; simp [out,not_exists.mp hh]
    simp [margin,fee,ho,mul_nonneg (A.pos v).le (nt v)]
  unfold exitFlow
  simp_rw [charge]
  rw [← Finset.sum_subtype G (fun _ => Iff.rfl) margin]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
    (fun v _ h => hz v h)).trans
  unfold margin
  rw [Finset.sum_sub_distrib,hflow,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun v _ => ?_).trans source
  rw [← sub_mul]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hi v)) (ht v)

/-- F1 for the exact cost in the finite program. -/
theorem F1 {J m : ℕ} (hj : 0 < J) (hm : 0 < m) {rho M e ell : ℝ}
    (hr : 0 ≤ rho) (hl : 0 < ell) (hM : 4 ≤ M) (he : e ≤ 1) (hp : 0 < e)
    (hf : 16*(M+1) ≤ (J:ℝ)*e) (hi : ∀ v, A.incoming v ≤ A.load v)
    (source : ∑ v, (A.load v-A.incoming v) ≤ 1) :
    A.prefixRisk (A.atScale (J*m) (Nat.mul_pos hj hm) rho M ell hr hl) M e ≤
      CM M * (√(A.score hj m rho) + A.score hj m rho)/e + ((J*m:ℕ):ℝ)/A.totalLoad :=
  (A.launch_once (A.subinvariant hi) (A.exit_one hi source)
    (A.atScale (J*m) (Nat.mul_pos hj hm) rho M ell hr hl) M e rfl).trans
      (add_le_add (A.F1_local hj hm rho M e hM he hp hf) le_rfl)
