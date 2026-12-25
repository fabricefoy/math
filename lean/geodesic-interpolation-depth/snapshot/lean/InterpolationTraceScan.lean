import InterpolationTraceTilt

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

def lens (R : Program N live G) (t : ℝ) (x : R.graph.Team) :=
  R.lift3 t (R.graph.leftPos x) (R.graph.rightPos x)

lemma scan_step (H : R.Bounds l s P) (hr : R.unit*s ≤ 1) (nn : 0 ≤ probFloor u P E A)
    (T : R.Tests l s A P E u C) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : R.graph.Team) :
    (R.graph.law n).next x (R.lens t) + 2*t*rent u P E A*R.graph.tickMass x ≤
      R.lens t x + R.levy l P t (R.graph.state x.root ((R.graph.law n).front x)) := by
  let M := R.graph
  have hl := M.last_live x.root x.left
  have hd := M.last_live x.root x.right
  by_cases h : (M.law n).pick x
  · have hw (hh : M.sameGate x) : ∃ g, M.active x = some g ∧ M.rightPos x = g.val := by
      obtain ⟨g,hg,hh'⟩ := hh
      exact ⟨g,hg,hd _ hh'⟩
    have z := tilt_step H hr nn T ht (M.leftPos x) (M.rightPos x) (M.active x) (M.sameGate x) hl hw
    simp only [Law.next,Law.front,Law.push,show (R.graph.law n).pick x=true from h,if_true,
      lens,Graph.leftPos,Graph.rightPos,Graph.after_one]
    exact z
  have hw (hh : M.sameGate x) : ∃ g, M.other x = some g ∧ M.leftPos x = g.val := by
    obtain ⟨g,hg,hh'⟩ := hh
    exact ⟨g,hh',hl _ hg⟩
  have z := tilt_step H hr nn T ht (M.rightPos x) (M.leftPos x) (M.other x) (M.sameGate x) hd hw
  simp only [Law.next,Law.front,Law.push,show (R.graph.law n).pick x≠true from h,Bool.false_eq_true,if_false,
    lens,Graph.leftPos,Graph.rightPos,Graph.after_one]
  simp only [Graph.leftPos,Graph.rightPos,M, lift_swap R t (R.graph.coordEnd x.root x.left)]
  exact z

lemma lens_floor (R : Program N live G) (n j : ℕ) (t : ℝ) :
    -(t^2) ≤ (R.graph.law n).mean j (R.lens t) := by
  let Q := R.graph.law n
  have z := Q.mean_le j (f:=fun _ => -(t^2)) (h:=R.lens t) (by
    intro x
    unfold lens lift3
    rw [← d3_sq]
    dsimp only
    linarith only [sq_nonneg (t-R.d3 (R.graph.leftPos x) (R.graph.rightPos x))])
  simpa only [Law.mean,Q.run_const,←sum_mul,Q.total,one_mul] using z

lemma levy_pos (R : Program N live G) (l : live → ℝ) (P t : ℝ) (hp : 1 ≤ P)
    (ht : 0 ≤ t) (v) : 0 ≤ R.levy l P t v := by
  have hu := R.hu
  exact add_nonneg (R.graph.pay_pos _ (R.ticket_nn (by unfold factor; positivity)) v)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (R.graph.pay_pos _ (R.ticket_nn (by positivity)) v)))

end Program
end Excursion
