import InterpolationTraceFlat
import InterpolationTraceAverages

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
lemma displacement_sq (R : Program N live G) (v z : Fin N) :
    size (R.graph.base v - R.graph.base z)^2 ≤ R.square v z := by
  rw [size_sq,square_formula]
  exact le_add_of_nonneg_right (sq_nonneg _)

def probFloor (u P E A : ℝ) := min (1/4) (u^3/(P*E*A))
def lengthFloor (u P A : ℝ) := min 1 (u^2/(P*A))

structure Tests (l : live → ℝ) (s A P E u C : ℝ) : Prop where
  upper : ∀ j : live, j.val ∈ G → l j ≤ C
  load : ∀ j : live, j.val ∈ G → R.visits j.val*s ≤ 1+P/u
  lower : ∀ j : live, j.val ∈ G → lengthFloor u P A ≤ l j
  coins : ∀ j : live, j.val ∈ G → probFloor u P E A ≤ R.frac j ∧ probFloor u P E A ≤ 1-R.frac j

lemma signal_energy (S : Witness.Segments R a l) (g : G) :
    R.graph.energyV (R.witnessSignal R.Kgood) g ≤ 4 * R.variance (R.selectedGate g) * l (R.selectedGate g)^2 := by
  have he : R.graph.tau g = R.variance (R.selectedGate g) := R.parent_factor g
  rw [Graph.energyV,he]
  have nn := R.variance_nn (R.selectedGate g)
  let j := R.selectedGate g
  have cp (i : Fin 3) (hi : i=0 ∨ i=1) :
      |S.point (R.parent j true) i/R.unit - S.point (R.parent j false) i/R.unit| ≤ 5/4*l j := by
    rw [← S.right,← S.left,←sub_div,abs_div,abs_of_pos R.hu,div_le_iff₀ R.hu]
    linarith only [(S.arc j).planar_step i hi]
  have hs : sqr (Graph.diffV (R.witnessSignal R.Kgood) g) ≤ 4*l j^2 := by
    rw [sqr,(R.delta_at g).1,(R.delta_at g).2]
    change R.dx j ^2 + R.dy j ^2 ≤ _
    simp only [dx,dy,X,Y,S.base,Bool.false_eq_true,if_true,if_false]
    linarith only [sq_le_sq.mpr ((cp 0 (.inl rfl)).trans (le_abs_self _)),
      sq_le_sq.mpr ((cp 1 (.inr rfl)).trans (le_abs_self _)),sq_nonneg (l j)]
  have h := mul_le_mul_of_nonneg_left hs nn
  unfold j at h
  linarith only [h]

lemma peak (H : R.Bounds l s P) (S : Witness.Segments R a l) (B : R.Band l s A P E u C)
    (T : R.Tests l s A P E u C) (g : G) :
    R.graph.energyV (R.witnessSignal R.Kgood) g ≤ C^2 ∧
    |Graph.signalY (R.witnessSignal R.Kgood) g| ≤ C^2 := by
  let i := R.selectedGate g
  have hh : l i ^2 ≤ C^2 := pow_le_pow_left₀ (B.length i) (T.upper i g.property) 2
  have hq : R.variance i*l i^2 ≤ 1/4*l i^2 :=
    mul_le_mul_of_nonneg_right (R.variance_cap _) (sq_nonneg _)
  constructor
  · linarith only [signal_energy S g,hh,hq]
  linarith only [H.signal_cap S g,hh,hq,sq_nonneg C]

lemma parent_size (S : Witness.Segments R a l) (B : R.Band l s A P E u C)
    (T : R.Tests l s A P E u C) (g : G) (b : Bool) :
    size ((R.witnessSignal R.Kgood).xi g b) ≤ 8*C := by
  let j := R.selectedGate g
  have h (i : Fin 3) (hi : i=0 ∨ i=1) :
      |S.point (R.parent j b) i - S.point j.val i| ≤ 2*(R.unit*l j) := by
    have ht := Set.mem_Icc.mpr ⟨R.lo j,R.hi j⟩
    rw [← S.gate]
    have hl := (S.arc j).len
    cases b
    · rw [← S.left]
      have h := (S.arc j).endpoint_speed i hi 0 ⟨le_rfl,zero_le_one⟩ _ ht
      rw [zero_sub,abs_neg,abs_of_nonneg (R.lo j)] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (R.hi _))
    rw [← S.right]
    have h := (S.arc j).endpoint_speed i hi 1 ⟨zero_le_one,le_rfl⟩ _ ht
    rw [abs_of_nonneg (sub_nonneg.mpr (R.hi j))] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (R.lo _)))
  apply le_trans (b:=2*(2*C)) _ (by linarith [B.cap])
  apply size_rect _ (by have := B.cap; positivity)
  intro i
  have hd := R.hu
  simp only [witnessSignal,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← div_eq_inv_mul,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hi := mul_le_mul_of_nonneg_left (T.upper j g.property) hd.le
  change |R.coord (R.parent j b) i-R.coord j.val i| ≤ _
  rw [S.base,S.base]
  cases i
  · change |S.point _ 0-S.point _ 0| ≤ _
    linarith only [h 0 (.inl rfl),hi]
  change |S.point _ 1-S.point _ 1| ≤ _
  linarith only [h 1 (.inr rfl),hi]

lemma gap_size (H : R.Bounds l s P)
    (T : R.Tests l s A P E u C) (g : G) :
    lengthFloor u P A /8 ≤ √(R.square (R.parent (R.selectedGate g) true) (R.parent (R.selectedGate g) false)) := by
  let j := R.selectedGate g
  apply le_trans (div_le_div_of_nonneg_right (T.lower j g.property) (by norm_num : (0:ℝ)≤8))
  apply Real.le_sqrt_of_sq_le
  linarith only [H.gap j]


end Program
end Excursion
