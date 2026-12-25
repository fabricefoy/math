import InterpolationUniformExclude
import InterpolationUniformSeven
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan}

open KKM KKM.OscillatoryChordHeight Excursion.Witness.Tape
open KKM.OscillatoryDepthLowerBound KKM.HullStageDescent Program
open KKM.OscillatorySharpStability Metric KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open Witness

/-- S and y are fixed before the gate multiplier and before the tape. -/
def Hard (X : Fixed fan) {M : Type} [MetricSpace M] (g : Interpolation M) (S : Set M) (y : M)
    (s tol R : ℝ) (o : M) : Prop :=
  S.ncard = 3 ∧ S ⊆ Metric.closedBall o (600*R) ∧
  (∃ j, y ∈ stage g.interp S j) ∧
  ∀ {N : ℕ} {L : Finset (Fin N)} {z : Fin N → M} {T : Tape N L} {out : Fin N},
    T.Realizes g z → (∀ i ∉ L, z i ∈ S) → dist (z out) y ≤ tol →
    ∀ A : ℝ, 1 ≤ A → (∃ D : Plan X A, D.S ≤ s) → A*s^3 < (L.card:ℝ)

/-- A single multiplier allowance works for every later scale, even when all
fractions and references in the tape depend on that scale. -/
theorem unrestricted :
    ∃ a₁ > (0:ℝ), ∃ fan > (0:ℝ), ∃ R₁ > (0:ℝ), ∃ G : ℝ, 0 ≤ G ∧
    let K := 3*(10000+1000*G+exp (500*G))^2
    1 ≤ K ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ ha : a ∈ Set.Icc (0:ℝ) 1,
    ∀ R : ℝ, 0 < R → R ≤ R₁ → ∀ s : ℝ, exp K ≤ s →
    ∃ hδ : R/s ∈ Set.Icc (0:ℝ) 1,
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, ∃ S : Set Domain, S = KKM.OscillatoryKleinFan.seeds R ∧ S.ncard = 3 ∧
    S ⊆ closedBall center (600*R) ∧ ∃ j : ℕ, ∃ y ∈ stage g.interp S j,
    ∀ {N : ℕ} {L : Finset (Fin N)} {z : Fin N → Domain} {T : Tape N L} {out : Fin N},
      T.Realizes g z → (∀ i ∉ L, z i ∈ S) → dist (z out) y ≤ fan/64*(a*(R/s)*R^2) →
      (log s / K)^((5000:ℝ)⁻¹) * s^3 < (L.card:ℝ) := by
  obtain ⟨a₀,h₀,fan,hf,R₀,hr,metric⟩ := Witness.metric_launch
  obtain ⟨X⟩ := Fixed.exists_fixed hf
  obtain ⟨H,T⟩ := overhead X
  let G := 100*H
  have hg : 0 ≤ G := by unfold G; linarith only [T.one]
  let coeff : ℝ := 16*600*(32*600+2)*(100*600^2+1)
  let R₁ := min R₀ (min (1/100000) (min (1/fan) ((fan/16)/coeff)))
  have hcoeff : 0 < coeff := by unfold coeff; positivity
  have hR₁ : 0 < R₁ := by unfold R₁; positivity
  refine ⟨min 1 a₀, by positivity,fan,hf,R₁,hR₁,G,hg,fixedK_ge hg,?_⟩
  intro a hp admissible
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,admissible.trans (min_le_left ..)⟩
  have hsmall : a ≤ a₀ := admissible.trans (min_le_right ..)
  refine ⟨ha,?_⟩
  intro R hR hr₁ s big
  change exp (fixedK G) ≤ s at big
  have hs := (exp_pos _).trans_le big
  have sg : X.geo ≤ s := by
    have hi : H ≤ fixedK G := by
      have zz : 1 ≤ 10000+1000*G+exp (500*G) := by linarith only [hg,exp_pos (500*G)]
      unfold fixedK
      nlinarith only [zz,exp_pos (500*G),show G=100*H from rfl,T.one]
    exact ((log_le_iff_le_exp (zero_lt_one.trans_le X.hg)).mp (T.geo.trans hi)).trans big
  have hs₁ := X.hg.trans sg
  obtain ⟨p,q,w,z⟩ := show R ≤ R₀ ∧ R ≤ 1/100000 ∧ R ≤ 1/fan ∧ R ≤ (fan/16)/coeff from
    by simpa only [R₁,le_min_iff] using hr₁
  have hδ : R/s ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,
    (div_le_self hR.le hs₁).trans (q.trans (by norm_num))⟩
  have hdp : 0 < R/s := by positivity
  have unit : R/s ≤ 1/2 := (div_le_self hR.le hs₁).trans (q.trans (by norm_num))
  have norm := div_mul_cancel₀ R hs.ne'
  have W := metric a (R/s) s ha hδ hsmall hp hdp unit hs₁
    (by rw [norm]; exact p) (by rw [norm]; exact q) (by rw [norm,mul_comm]; exact (le_div_iff₀ hf).mp w)
    (X.init.trans (mul_le_mul_of_nonneg_left sg hf.le))
  have rad : coeff*(R/s*s) ≤ fan/16 := by rw [norm,mul_comm]; exact (le_div_iff₀ hcoeff).mp z
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  obtain ⟨g,S,named,hcard,hball,j,y,hy,all⟩ := W
  have Y : Hard X g S y s (fan/64*(a*(R/s)*(R/s*s)^2)) (R/s*s) center := by
    refine ⟨hcard,hball,⟨j,hy⟩,?_⟩
    intro N L z T out hz inp close A ha' plan
    obtain ⟨U,reach⟩ := plan
    by_contra! short
    have hr : T.Recipe (R/s) s A 600 X.u X.C :=
      ⟨by norm_num,hdp,X.hg.trans sg,zero_lt_one.trans_le ha',X.hu,short,X.hc⟩
    have growth := X.big.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans X.hg) sg 2) hf.le)
    obtain ⟨w,_,_,V,_,hn,Q,_,_⟩ := all hz inp hr close growth rad
      (X.chord.trans (mul_le_mul_of_nonneg_left sg hf.le)) X.target X.hi X.hh
    apply U.exclude reach Q
    intro v hv
    rw [U.eqa₀]
    exact Prepared.chosen_load V.tape (z ∘ V.idV) (w ∘ V.idV) (R/s) s A 600 X.u X.C v hv
  refine ⟨hδ,g,S,by simpa only [norm] using named,Y.1,by simpa only [norm] using Y.2.1,j,y,hy,?_⟩
  intro N L z T' out eval inputs close
  have exclude (A : ℝ) (ha' : 1 ≤ A) : Seven G A (fun F => F ≤ s → A*s^3 < (L.card:ℝ)) := by
    obtain ⟨U⟩ := Plan.make X ha'
    apply U.seven T
    intro reach
    exact Y.2.2.2 eval inputs (by simpa only [norm] using close) A ha' ⟨U,reach⟩
  simpa only [power,Nat.cast_ofNat] using through_seven_fixed hg hs exclude big

end Plan

end Excursion.Uniform
