import InterpolationGeoVertex
open scoped Classical
open Real Filter
open scoped Topology
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open Set MeasureTheory
open scoped Interval
local notation "I₀" => Set.Icc (0:ℝ) 1

open KKM KKM.OscillatoryMetric KKM.OscillatoryCollarSplit KKM.OscillatorySplitMinimization
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.GaussLemma KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.OscillatoryChordHeight KKM.ClippedChordHeight


open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open scoped unitInterval
private abbrev J := Set.Icc (0:ℝ) 1
variable {M : Type} [MetricSpace M] {a δ : ℝ}



open Program
namespace Tape
variable {N : ℕ} {L : Finset (Fin N)} {M : Type} [MetricSpace M]
variable {D : Tape N L} {z : Fin N → M} {w : Fin N → ℝ}
variable {s A P E u C fan h : ℝ}

lemma marked_sub : D.marked z w δ s A P E u C ⊆ L := filter_subset _ _

lemma marked_cap (i : ↥L) (hi : i.val ∈ D.marked z w δ s A P E u C) :
    D.span z δ i ≤ C := ((mem_filter.mp hi).2 i rfl).2.1

end Tape
namespace AntiEmpty
variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {s A P E u C fan h : ℝ} {l : ↥live → ℝ}
variable (B : R.Band l s A P E u C)
include B

lemma no_test (bad : ∀ g, ¬(l g ≤ C ∧ R.visits g.val*s ≤ 1+P/u ∧ min 1 (u^2/(P*A)) ≤ l g ∧
    min (1/4) (u^3/(P*E*A)) ≤ R.frac g ∧ min (1/4) (u^3/(P*E*A)) ≤ 1-R.frac g ∧
    min 1 (4*u/(C*A)) ≤ s*R.visits g.val)) :
    (∑ g : live, R.linear l g) ≤ 5*u*s^2 := by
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
    apply five hw ht (R.variance_cap g) hl hp he ha hs hu B.cap B.long
    rintro ⟨i,j,k,m,n⟩
    apply bad g
    refine ⟨i,j,k,m.trans ?_,m.trans ?_,n⟩
    · unfold variance; nlinarith [sq_nonneg (R.frac g)]
    · unfold variance; nlinarith [sq_nonneg (1-R.frac g)]
  simp only [sum_add_distrib,← mul_sum,← sum_div]
  linarith only [mul_le_mul_of_nonneg_left hx hu.le,mul_le_mul_of_nonneg_left hy hu.le,
    mul_le_mul_of_nonneg_left hz hu.le]

theorem some_test (S : R.Source a l) (hP : 1 ≤ P) (hE : E = P^2)
    (hr : R.unit*s ≤ 1) (ht : 1 ≤ s)
    (hF : ∀ v, |R.corrected a v| ≤ (100*E+1)*s^2)
    (hl : ∀ g : ↥live, R.unit*l g ≤ 1)
    (output : fan*s^2/2 ≤ R.height S.out / (a*R.unit^3))
    (hsmall : 8 ≤ fan*s^2)
    (radius : 16*P*(32*P+2)*(100*E+1)*(R.unit*s) ≤ fan/16)
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) :
    ∃ g, l g ≤ C ∧ R.visits g.val*s ≤ 1+P/u ∧ min 1 (u^2/(P*A)) ≤ l g ∧
    min (1/4) (u^3/(P*E*A)) ≤ R.frac g ∧ min (1/4) (u^3/(P*E*A)) ≤ 1-R.frac g ∧
    min 1 (4*u/(C*A)) ≤ s*R.visits g.val := by
  by_contra he
  have hcut := no_test B (fun g hg => he ⟨g,hg⟩)
  have large := S.height_floor
  have hmo := S.global_momentum B hP hE hr hF ht
  have hs : (∑ g : live, R.visits g.val * R.defect (R.corrected a) g) ≤
      (∑ g, R.momentum a l g) + 64*(5*u*s^2) := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ) ≤ 64)))
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro g _
    have hw := (R.positive g.val).le
    have hh := ((S.chord g).coarse (B.length g) (hl g))
    unfold linear
    linarith only [S.locate g,mul_le_mul_of_nonneg_left hh hw,
      mul_le_mul_of_nonneg_left (le_abs_self (R.defect (R.corrected a) g)) hw]
  linarith only [large,hmo,hs,output,hsmall,mul_le_mul_of_nonneg_right radius (sq_nonneg s),
    mul_le_mul_of_nonneg_right fee (sq_nonneg s),mul_le_mul_of_nonneg_right target (sq_nonneg s)]
end AntiEmpty
end Witness
end Excursion
