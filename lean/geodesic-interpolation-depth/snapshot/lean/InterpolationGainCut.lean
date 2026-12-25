import Mathlib.Analysis.MeanInequalities
import InterpolationGainFlow

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

/-- Physical chord length is T times len. The two moment sums run over
all live gates, including gates that fail several tests. -/
def linear (l : ↥live → ℝ) (g : live) := R.visits g.val * R.variance g * l g
def pairCost (l : ↥live → ℝ) (g : live) := R.visits g.val * R.linear l g
def cost (l : ↥live → ℝ) (g : live) := R.linear l g * l g

structure Band (l : ↥live → ℝ) (s A P E u C : ℝ) : Prop where
  scale : 0 < s
  mult : 0 < A
  pairPos : 0 < P
  energyPos : 0 < E
  fee : 0 < u
  cap : 0 < C
  length : ∀ g, 0 ≤ l g
  count : (live.card : ℝ) ≤ A*s^3
  pair : ∑ g, R.pairCost l g ≤ P*s
  energy : ∑ g, R.cost l g ≤ E*s^2
  long : E/C ≤ u
  keep : ∀ g : ↥live, l g ≤ C → R.visits g.val*s ≤ 1+P/u →
    min 1 (u^2/(P*A)) ≤ l g →
    min (1/4) (u^3/(P*E*A)) ≤ R.frac g →
    min (1/4) (u^3/(P*E*A)) ≤ 1-R.frac g →
    min 1 (4*u/(C*A)) ≤ s*R.visits g.val → g.val ∈ G

lemma cubic_fee {x y z v u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 < u) (hv : 0 ≤ v) (h : v^3 ≤ u^3*(x*y*z)) :
    v ≤ u*((x+y+z)/3) := by
  have H := Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num)
    (by norm_num) hx hy hz (add_thirds 1)
  rw [← Real.mul_rpow hx hy, ← Real.mul_rpow (mul_nonneg hx hy) hz] at H
  have h' : (v/u)^3 ≤ x*y*z := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    rwa [mul_comm (x*y*z)]
  have hh := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast _ 3,← Real.rpow_mul (by positivity),
    show ((3 : ℕ)*((1:ℝ)/3)) = 1 by norm_num,Real.rpow_one] at hh
  rw [mul_comm, ← div_le_iff₀ hu]
  linarith

/-- The five pointwise charges in order: length, load, short chords,
small fractions, small load. -/
lemma five {w t l P E A s u C : ℝ}
    (hw : 0 < w) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hl : 0 ≤ l)
    (hp : 0 < P) (he : 0 < E) (ha : 0 < A) (hs : 0 < s) (hu : 0 < u)
    (hc : 0 < C) (hlong : E/C ≤ u)
    (bad : ¬(l ≤ C ∧ w*s ≤ 1+P/u ∧ min 1 (u^2/(P*A)) ≤ l ∧
      min (1/4) (u^3/(P*E*A)) ≤ t ∧ min 1 (4*u/(C*A)) ≤ s*w)) :
    let v := w*t*l
    let x := w*v*s/P
    let y := v*l/E
    let z := 1/(A*s)
    v ≤ u*y + u*x + u*((x+z)/2) + u*((x+y+z)/3) + u*z := by
  intro v x y z
  have hn : 0 ≤ v := by unfold v; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  suffices v ≤ u*y ∨ v ≤ u*x ∨ v ≤ u*((x+z)/2) ∨ v ≤ u*((x+y+z)/3) ∨ v ≤ u*z by
    have h1 := mul_nonneg hu.le hx
    have h2 := mul_nonneg hu.le hy
    have h3 := mul_nonneg hu.le hz
    rcases this with h|h|h|h|h <;> linarith
  by_cases h : l ≤ C
  case neg =>
    left
    have h₁ : E ≤ u*l := ((div_le_iff₀ hc).mp hlong).trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) hu.le)
    unfold y
    rw [← mul_div_assoc, le_div_iff₀ he]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hn]
  right
  by_cases j : w*s ≤ 1+P/u
  case neg =>
    left
    have h₁ : P ≤ w*s*u := by linarith [(div_lt_iff₀ hu).mp (show P/u < w*s-1 by linarith)]
    unfold x
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hn]
  right
  by_cases k : min 1 (u^2/(P*A)) ≤ l
  case neg =>
    left
    have hc' := (lt_min_iff.mp (lt_of_not_ge k)).2
    have hl' := (lt_div_iff₀ (by positivity : 0 < P*A)).mp hc'
    have h₁ : v^2 ≤ u^2*x*z := by
      have h₂ : t*l*(P*A) ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_right ht' (show 0 ≤ l*(P*A) by positivity)]
      unfold x z v
      field_simp
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ w^2*t*l*s by positivity)]
    have hh : 0 ≤ u*((x+z)/2) := by positivity
    nlinarith only [h₁, mul_nonneg (sq_nonneg u) (sq_nonneg (x-z)),hh,hn]
  right
  by_cases m : min (1/4) (u^3/(P*E*A)) ≤ t
  case neg =>
    left
    have hh := (lt_div_iff₀ (by positivity : 0 < P*E*A)).mp
      (lt_min_iff.mp (lt_of_not_ge m)).2
    apply cubic_fee hx hy hz hu hn
    unfold x y z v
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh.le (show 0 ≤ w^3*t^2*l^3*s by positivity)]
  right
  have hh : s*w < 4*u/(C*A) :=
    (lt_min_iff.mp (lt_of_not_ge (fun n => bad ⟨h,j,k,m,n⟩))).2
  have hh' := (lt_div_iff₀ (by positivity : 0 < C*A)).mp hh
  have h₁ : w*t*l ≤ w*(1/4)*C := by gcongr
  unfold v z
  apply h₁.trans
  rw [mul_one_div u, le_div_iff₀ (by positivity : 0 < A*s)]
  linarith

variable {R} {l : ↥live → ℝ} {s A P E u C : ℝ}

theorem Band.discarded (B : R.Band l s A P E u C) :
    (∑ g : live, if g.val ∈ G then 0 else R.linear l g) ≤ 5*u*s^2 := by
  have hp := B.pairPos
  have he := B.energyPos
  have ha := B.mult
  have hs := B.scale
  have hu := B.fee
  let x := fun g => R.pairCost l g*s/P
  let y := fun g => R.cost l g/E
  let z := fun _ : ↥live => 1/(A*s)
  have hx : ∑ g, x g ≤ s^2 := by
    unfold x
    rw [← sum_div, ← sum_mul,div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right B.pair hs.le]
  have hy : ∑ g, y g ≤ s^2 := by
    unfold y
    rw [← sum_div, div_le_iff₀ he,mul_comm]
    exact B.energy
  have hz : ∑ g, z g ≤ s^2 := by
    simp only [z,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [B.count]
  apply le_trans (b := ∑ g : live,
    (u*y g + u*x g + u*((x g+z g)/2) + u*((x g+y g+z g)/3) + u*z g))
  · apply sum_le_sum
    intro g _
    have hw := R.positive g.val
    have ht := R.variance_nn g
    have hl := B.length g
    split
    · unfold x y z pairCost cost linear
      positivity
    · rename_i hg
      apply five hw ht (R.variance_cap g) hl hp he ha hs hu B.cap B.long
      rintro ⟨i,j,k,m,n⟩
      have left : R.variance g ≤ R.frac g := by
        unfold variance
        nlinarith [sq_nonneg (R.frac g)]
      have right : R.variance g ≤ 1-R.frac g := by
        unfold variance
        nlinarith [sq_nonneg (1-R.frac g)]
      exact hg (B.keep g i j k (m.trans left) (m.trans right) n)
  simp only [sum_add_distrib,← mul_sum,← sum_div]
  linarith only [mul_le_mul_of_nonneg_left hx hu.le,mul_le_mul_of_nonneg_left hy hu.le,
    mul_le_mul_of_nonneg_left hz hu.le]

end Program
end Excursion
