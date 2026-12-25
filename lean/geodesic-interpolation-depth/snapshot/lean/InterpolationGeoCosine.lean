import InterpolationGainData

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

def expect (f : Fin N → ℝ) (g : live) :=
  mix (R.frac g) (f (R.parent g false)) (f (R.parent g true))

lemma expect_mono (g : live) {f k : Fin N → ℝ} (hl : f (R.parent g false) ≤ k (R.parent g false))
    (hr : f (R.parent g true) ≤ k (R.parent g true)) : R.expect f g ≤ R.expect k g :=
  add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (R.hi g)))
    (mul_le_mul_of_nonneg_left hr (R.lo g))

def traceValue (v : Fin N) :=
  R.graph.pot (Graph.ext0 (R.witnessSignal R.Kgood).phase) v

lemma trace_stop (v : Fin N) (hv : v ∈ G ∨ v ∉ live) :
    R.traceValue v = if v ∈ G then Real.cos (R.X v) else 0 := by
  have hh : R.graph.halt v := by
    rcases hv with h|h
    · exact Or.inl h
    · exact Or.inr (by rintro ⟨⟨g,i⟩,rfl⟩; exact h g.property)
  unfold traceValue
  rw [Graph.potential_eq,if_pos hh]
  by_cases h : v ∈ G <;> simp [Graph.value,Graph.ext0,h,phase_at]

lemma split_mean (g : live) (f : Fin N → ℝ) :
    (∑ i ∈ R.graph.out g.val, (R.graph.flow i / R.graph.load g.val) * f (R.graph.head i)) =
      R.expect f g := by
  have iden (x : ↥live) : x.val = g.val ↔ x = g := Subtype.val_inj
  simp [Graph.out,graph,sum_filter,Fintype.sum_prod_type,iden,sum_ite_eq',
    mem_univ,ite_true,Fintype.sum_bool,edgeLoad,child,Bool.false_eq_true,if_false]
  unfold expect mix
  field_simp [(R.positive g.val).ne']
  ring

lemma trace_continue (g : live) (hg : g.val ∉ G) :
    R.traceValue g.val = R.expect R.traceValue g := by
  rw [← R.split_mean]
  have h : ¬R.graph.halt g.val := fun h => h.elim hg (fun z => z ⟨(g,true),rfl⟩)
  conv_lhs => rw [traceValue,Graph.potential_eq,if_neg h]
  rfl

lemma trace_launch (g : G) :
    R.graph.step (Graph.ext0 (R.witnessSignal R.Kgood).phase) (some g) =
      R.expect R.traceValue (R.selectedGate g) := by
  rw [Graph.step,Graph.next_val _ _ rfl]
  exact R.split_mean (R.selectedGate g) R.traceValue

def unpaid (v : Fin N) := |Real.cos (R.X v) - R.traceValue v|

lemma unpaid_zero (g : G) : R.unpaid g.val = 0 := by
  rw [unpaid,trace_stop R _ (Or.inl g.property),if_pos g.property,sub_self,abs_zero]

lemma cos_lip (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| :=
  lip_unit Real.cos (fun z => -Real.sin z) Real.hasDerivAt_cos
    (fun z => by rw [abs_neg]; exact Real.abs_sin_le_one _) x y

lemma osc_mix (g : live) (x y d e : ℝ) :
    |mix (R.frac g) x y - mix (R.frac g) d e| ≤
      mix (R.frac g) |x-d| |y-e| := by
  unfold mix
  rw [← sub_add_sub_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (R.lo _),abs_of_nonneg (sub_nonneg.mpr (R.hi _))]

lemma short_fee (g : live) (hg : g.val ∉ G) (d : ℝ)
    (speed : |R.dx g| ≤ 2*d)
    (center : |R.X g.val-mix (R.frac g) (R.X (R.parent g false)) (R.X (R.parent g true))| ≤
      32*R.unit*R.variance g*d^2) :
    R.defect R.unpaid g ≤ 32*R.unit*R.variance g*d^2 + 4*R.variance g*d := by
  let m := mix (R.frac g) (R.X (R.parent g false)) (R.X (R.parent g true))
  have hi : |(Real.cos (R.X g.val)-R.traceValue g.val)| ≤
      32*R.unit*R.variance g*d^2 + |Real.cos m-R.expect R.traceValue g| := by
    rw [R.trace_continue g hg]
    exact (abs_sub_le _ _ _).trans (add_le_add ((cos_lip _ _).trans center) le_rfl)
  let C := fun i => Real.cos (R.X i)
  have hp : |Real.cos m-R.expect C g| ≤ 4*R.variance g*d := by
    have hh := R.osc_mix g (Real.cos m) (Real.cos m) (C (R.parent g false)) (C (R.parent g true))
    rw [show mix (R.frac g) (Real.cos m) (Real.cos m) = Real.cos m by unfold mix; ring] at hh
    apply hh.trans
    have hl := cos_lip m (R.X (R.parent g false))
    have hr := cos_lip m (R.X (R.parent g true))
    rw [show m-R.X (R.parent g false) = R.frac g*R.dx g by unfold m mix dx; ring] at hl
    rw [show m-R.X (R.parent g true) = -((1-R.frac g)*R.dx g) by unfold m mix dx; ring,abs_neg] at hr
    exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (R.hi g)))
      (mul_le_mul_of_nonneg_left hr (R.lo g))).trans (R.skipped_move (l := fun _ => d) g speed)
  have hm : |R.expect C g-R.expect R.traceValue g| ≤ R.expect R.unpaid g :=
    R.osc_mix g _ _ _ _
  change |Real.cos (R.X g.val)-R.traceValue g.val|-R.expect R.unpaid g ≤ _
  linarith only [hi,hp,hm,abs_sub_le (Real.cos m) (R.expect C g) (R.expect R.traceValue g)]

lemma chosen_fee (g : G) (d : ℝ)
    (center : |R.X g.val-mix (R.frac (R.selectedGate g)) (R.X (R.parent (R.selectedGate g) false))
      (R.X (R.parent (R.selectedGate g) true))| ≤ 32*R.unit*R.variance (R.selectedGate g)*d^2) :
    R.graph.phaseErr (R.witnessSignal R.Kgood) g + R.defect R.unpaid (R.selectedGate g) ≤
      32*R.unit*R.variance (R.selectedGate g)*d^2 := by
  let j := R.selectedGate g
  let C := fun i => Real.cos (R.X i)
  let m := mix (R.frac j) (R.X (R.parent j false)) (R.X (R.parent j true))
  have hm : |R.expect C j-R.expect R.traceValue j| ≤ R.expect R.unpaid j :=
    R.osc_mix j _ _ _ _
  have ht := le_trans (cos_lip _ _) center
  rw [Graph.phaseErr,(R.delta_at g).1,R.phase_at,R.trace_launch]
  change |R.Kgate j*R.dx j - (Real.cos (R.X g.val) - R.expect R.traceValue j)| +
    (R.unpaid g.val - R.expect R.unpaid j) ≤ _
  rw [R.unpaid_zero g, R.coeff_identity]
  change |Real.cos m - R.expect C j - (Real.cos (R.X g.val) - R.expect R.traceValue j)| + _ ≤ _
  rw [show Real.cos m - R.expect C j - (Real.cos (R.X g.val) - R.expect R.traceValue j) =
    -(Real.cos (R.X g.val)-Real.cos m) - (R.expect C j-R.expect R.traceValue j) by ring]
  linarith only [(abs_sub (-(Real.cos (R.X g.val)-Real.cos m)) (R.expect C j-R.expect R.traceValue j)).trans
    (add_le_add (by simpa only [abs_neg] using ht) hm)]
def invoice (g : live) :=
  if h : g.val ∈ G then R.visits g.val * R.graph.phaseErr (R.witnessSignal R.Kgood) ⟨g.val,h⟩ else 0

lemma exact_invoice (s : ℝ) :
    (R.graph.totalLoad/s^2)*R.graph.launch.E (R.graph.phaseErr (R.witnessSignal R.Kgood)) =
      (∑ g : live, R.invoice g) / s^2 := by
  have eqn : (∑ g : live, R.invoice g) =
      ∑ g : G, R.graph.load g.val * R.graph.phaseErr (R.witnessSignal R.Kgood) g := by
    rw [← sum_filter_of_ne (s := univ) (p := fun g : ↥live => g.val ∈ G) (f := R.invoice)
      (by intro g _ hh; by_contra h; exact hh (by simp [invoice,h]))]
    symm
    apply sum_bij (fun g _ => R.selectedGate g)
    · intro g _
      exact mem_filter.mpr ⟨mem_univ _,g.property⟩
    · intro i _ j _ h; exact Subtype.ext (congrArg (fun g : ↥live => g.val) h)
    · intro g hg
      exact ⟨⟨g.val,(mem_filter.mp hg).2⟩,mem_univ _,rfl⟩
    · intro g _
      simp only [invoice,selectedGate,dif_pos g.property]; rfl

  rw [eqn]
  change _*(∑ g : G, R.graph.load g.val / R.graph.totalLoad *
    R.graph.phaseErr (R.witnessSignal R.Kgood) g) = _
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro g _
  have hw := R.graph.positive
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel₀ _ hw.ne']

namespace Source
variable {R} {a s A P E u C : ℝ} {l : ↥live → ℝ}
variable (D : R.Source a l) (B : R.Band l s A P E u C)
include D

/-- All original excursions stop at the first selected gate or a generator.
Subtracting the absolute continuation gap makes consecutive visits cancel. -/
lemma terminal_fee :
    -2 ≤ ∑ g : live, R.visits g.val * R.defect R.unpaid g := by
  rw [R.edge_balance D.out D.balance]
  have one := R.edge_balance D.out D.balance (fun _ => 1)
  simp [defect] at one
  have ht := sum_le_sum (s := liveᶜ) (f := fun v => R.visits v*R.unpaid v)
    (g := fun v => R.visits v*1) (by
      intro v hv
      have h := mem_compl.mp hv
      have hg : v ∉ G := fun k => h (R.selected k)
      dsimp only
      rw [unpaid,trace_stop R _ (Or.inr h),if_neg hg,sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (R.positive v).le)
  simp only [mul_one] at ht
  have hh : 0 ≤ R.unpaid D.out := abs_nonneg _
  linarith only [one,ht,hh]

include B
theorem launch_cosine
    (speed : ∀ g, |R.dx g| ≤ 2*l g)
    (center : ∀ g, |R.X g.val-mix (R.frac g) (R.X (R.parent g false)) (R.X (R.parent g true))| ≤
      32*R.unit*R.variance g*l g^2)
    (hr : R.unit*s ≤ 1) :
    (R.graph.totalLoad/s^2)*R.graph.launch.E (R.graph.phaseErr (R.witnessSignal R.Kgood)) ≤
      4*(5*u)+64*E/s+2/s^2 := by
  have hw (g : live) := R.positive g.val
  have H := sum_le_sum (s := univ) (f := fun g : ↥live =>
    R.invoice g+R.visits g.val*R.defect R.unpaid g)
    (g := fun g : ↥live => 32*R.unit*R.cost l g+
      4*(if g.val ∈ G then 0 else R.linear l g)) (by
        intro g _
        dsimp only [invoice]
        by_cases hg : g.val ∈ G
        · rw [dif_pos hg,if_pos hg]
          have hc := R.chosen_fee ⟨g.val,hg⟩ (l g) (center g)
          change R.graph.phaseErr _ _ + R.defect R.unpaid g ≤ _ at hc
          dsimp only [selectedGate] at hc
          unfold cost linear
          linarith only [mul_le_mul_of_nonneg_left hc (hw g).le]
        · rw [dif_neg hg,if_neg hg]
          unfold cost linear
          linarith only [mul_le_mul_of_nonneg_left (R.short_fee g hg _ (speed g) (center g)) (hw g).le])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at H
  have hs := B.scale
  have he := B.energyPos
  have hu := R.hu
  rw [R.exact_invoice,div_le_iff₀ (by positivity)]
  have hs' : R.unit*s^2 ≤ s := by nlinarith
  have hb : 32*R.unit*(E*s^2) ≤ 64*E*s := by
    linarith only [mul_le_mul_of_nonneg_left hs' he.le, mul_pos he hs]
  have div : (4*(5*u)+64*E/s+2/s^2)*s^2 = 4*(5*u)*s^2 + 64*E*s + 2 := by
    field_simp; ring
  rw [div]
  linarith only [H,D.terminal_fee,B.discarded,hb,mul_le_mul_of_nonneg_left B.energy
    (show 0 ≤ 32*R.unit by positivity)]
end Source
end Program
end Excursion
