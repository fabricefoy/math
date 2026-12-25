import InterpolationTraceMeet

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

def levy (R : Program N live G) (l : live → ℝ) (P t : ℝ) (x : Option G) :=
  R.graph.costAt (R.squareFee l P) x + 2*t*(2*√3*R.graph.costAt (R.branchFee l) x)

def lift3 (R : Program N live G) (t : ℝ) (v w : Fin N) := R.square v w - 2*t*R.d3 v w

lemma lift_swap (R : Program N live G) (t v w) : R.lift3 t v w = R.lift3 t w v := by
  simp only [lift3,←d3_sq,d3_comm R v w]

lemma square_step (H : R.Bounds l s P) (hr : R.unit*s ≤ 1) (o : Fin N) (g : G) :
    ∑ i, R.graph.kernel (some g) i*(R.square (R.graph.tip g i) o - R.square g.val o) ≤
    R.graph.costAt (R.squareFee l P) (some g) := by
  have hp := H.radius
  have hh := R.graph.book_lim g (fun v => R.square v o) (fun i => R.square (R.graph.tip g i) o)
    (R.squareFee l P) (fun _ _ => rfl) (R.ticket_nn (by unfold factor; positivity))
    (R.check_step _ (H.local_square hr o))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,Graph.kernel_total,one_mul]
  exact sub_le_iff_le_add'.mpr hh

lemma tilt_step (H : R.Bounds l s P) (hr : R.unit*s ≤ 1) (nn : 0 ≤ probFloor u P E A)
    (T : R.Tests l s A P E u C) {t : ℝ} (ht : 0 ≤ t)
    (v w : Fin N) (y : Option G) (hit : Prop) [Decidable hit]
    (hv : ∀ g, y = some g → v = g.val)
    (hw : hit → ∃ g, y = some g ∧ w = g.val) :
    (∑ i, R.graph.kernel y i*R.lift3 t (R.graph.arrive y i v) w) +
       2*t*rent u P E A*(if hit then 1 else 0) ≤ R.lift3 t v w + R.levy l P t y := by
  cases y with
  | none =>
    have hf : ¬hit := by rintro hh;obtain ⟨_,h,_⟩ := hw hh;contradiction
    simp only [Graph.arrive,Option.elim_none,←sum_mul,Graph.kernel_total,hf,if_false,levy,Graph.costAt]
    simp
  | some g =>
    rw [hv g rfl]
    have h : R.d3 g.val w + rent u P E A*(if hit then 1 else 0) ≤
        (∑ i, R.graph.kernel (some g) i*R.d3 (R.graph.tip g i) w) +
          2*√3*R.graph.bill (R.branchFee l) g := by
      split
      · rename_i hh
        obtain ⟨z,hz,e⟩ := hw hh
        cases Option.some.inj hz
        rw [e,d3_zero,zero_add,mul_one]
        exact departure H nn T g
      rw [mul_zero,add_zero]
      have huu := R.hu
      have hb : 0 ≤ R.graph.bill (R.branchFee l) g :=
        R.graph.pay_pos _ (R.ticket_nn (by positivity)) (some g)
      linarith only [H.flight g w,mul_nonneg (sqrt_nonneg (3:ℝ)) hb]
    have sq := square_step H hr w g
    simp only [mul_sub,sum_sub_distrib,←sum_mul,Graph.kernel_total,one_mul] at sq
    simp only [lift3,Graph.arrive,Option.elim_some,mul_sub,sum_sub_distrib,
      mul_left_comm (R.graph.kernel _ _) (2*t),←mul_sum,levy,Graph.costAt] at sq ⊢
    linarith only [sq,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t)]

end Program
end Excursion
