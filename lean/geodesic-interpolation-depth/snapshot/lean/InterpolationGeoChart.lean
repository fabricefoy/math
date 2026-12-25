import InterpolationGeoHeight
import InterpolationGeoReplay
import OscillatoryAffineSegments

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
open private eq_at_zero_of_deriv_zero from GaussLemma
open private conn from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private affine_speed sumSq speed_eq verticalSum from OscillatorySplitMinimization


open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open scoped unitInterval
private abbrev J := Set.Icc (0:ℝ) 1
variable {M : Type} [MetricSpace M] {a δ B : ℝ}

structure Plateau (e : Domain ≃ M) (g : Interpolation M) (a δ B : ℝ) : Prop where
  amp : 0 < a
  upper : a ≤ 1
  period : 0 < δ
  tiny : δ ≤ 1/2
  trap : B < 1/64
  speed : EndpointSpeed g
  cat : LowerSquareComparison g
  distance : ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
      (lengthConnection a δ).g (lengthConnection a δ).domain p q
  chords : HasMinimizingChartChords a δ e g

namespace Plateau
variable {e : Domain ≃ M} {g : Interpolation M} (H : Plateau e g a δ B)
include H

lemma trap_at (w : Domain) (hw : dist (e w) (e center) ≤ B) :
    radiusSq (toCoordinates w) < 1/16 ∧ toCoordinates w 1 ≤ 9/8 := by
  obtain ⟨γ,_,_,_⟩ := H.chords center w
  obtain ⟨P,_⟩ := PiecewiseCurve.exists_one_piece γ (lengthConnection a δ).g
  apply metric_ball_in_plateau H.amp.le H.upper H.period.le (by linarith [H.tiny]) w ⟨P⟩
  rw [← H.distance,dist_comm]
  exact hw.trans_lt H.trap

/-- A minimizing chord in the actual metric supplies the affine equations
and the speed, also for a constant chord and either endpoint fraction. -/
theorem chart {x y : M} (hx : dist x (e center) ≤ B) (hy : dist y (e center) ≤ B) :
    ∃ q v, ArcData a δ (dist x y) q v ∧
      q 0 = toCoordinates (e.symm x) ∧ q 1 = toCoordinates (e.symm y) ∧
      ∀ t : I, q t = toCoordinates (e.symm (g.interp x y t)) := by
  let x' := e.symm x
  let y' := e.symm y
  obtain ⟨γ,hγ,hlen,hpoints⟩ := H.chords x' y'
  have ex : e x' = x := e.apply_symm_apply x
  have ey : e y' = y := e.apply_symm_apply y
  simp only [ex,ey] at hlen hpoints
  have bound (r : ℝ) (hr : r ∈ J) :=
    H.trap_at ⟨γ.pos r,γ.mem hr⟩ (by
      rw [hpoints ⟨r,hr⟩]
      exact mem_closedBall.mp (g.mem_closedBall (mem_closedBall.mpr hx) (mem_closedBall.mpr hy) ⟨r,hr⟩))
  have hlen' : dist x y ≤ 1 := by
    have hh := dist_triangle x (e center) y
    rw [dist_comm (e center)] at hh
    linarith [H.trap]
  let γq := toCoordinates ∘ γ.pos
  let γv := toCoordinates ∘ γ.vel
  let m := lengthConnection a δ
  have hq (s) (hs : s ∈ J) : HasDerivWithinAt γq (γv s) J s :=
    toCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (γ.deriv s hs)
  have hv (s) (hs : s ∈ J) :
      HasDerivWithinAt γv (-(conn a δ).Γ (γq s) (γv s) (γv s)) J s := by
    have H := toCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs)
    change HasDerivWithinAt γv (toCoordinates (-(toCoordinates.symm
      ((conn a δ).Γ (γq s) (γv s) (γv s))))) J s at H
    simpa only [map_neg,toCoordinates.apply_symm_apply] using H
  have hspeed (s) (hs : s ∈ J) : (conn a δ).g (γq s) (γv s) (γv s) = (γ.length m.g)^2 := by
    have H := affine_speed γ hγ hs
    change √((conn a δ).g (γq s) (γv s) (γv s)) = γ.length m.g at H
    rw [← H,Real.sq_sqrt]
    rw [show (conn a δ).g (γq s) (γv s) (γv s) =
      metricPairing (metric 1 a δ) (γq s) (γv s) (γv s) from rfl,metric_bilinear]
    have hp : 0 < γq s 1 := γ.mem hs
    exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))
  refine ⟨γq,γv,⟨H.amp, H.period, by linarith [H.tiny],dist_nonneg,hlen',
    (fun r hr => (bound r hr).1),?_,hq,hv,?_⟩,?_,?_,?_⟩
  · intro r hr
    have hh := mul_le_mul (bound r hr).2 H.upper H.amp.le (by norm_num : (0:ℝ) ≤ 9/8)
    exact (mul_le_mul hh H.tiny H.period.le (by norm_num : (0:ℝ) ≤ 9/8*1)).trans (by norm_num)
  · intro r hr
    rw [← hlen]
    exact hspeed r hr
  · simp only [γq,Function.comp_apply,γ.start,x']
  · simp only [γq,Function.comp_apply,γ.finish,y']
  intro t
  rw [← hpoints t,e.symm_apply_apply]
  rfl

end Plateau
end Witness
end Excursion
