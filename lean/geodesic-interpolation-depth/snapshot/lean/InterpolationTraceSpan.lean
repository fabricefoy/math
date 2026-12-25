import InterpolationTraceLine
import InterpolationTraceJet
import InterpolationTraceLabels
import OscillatorySharpStability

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

open private coord_norm_sq from OscillatorySplitMinimization
open KKM.OscillatorySharpStability Metric KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open private small_ball_coordinates coordinate_dist_upper_local from OscillatorySharpStability

open private ycoord from OscillatoryHadamard
open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open scoped unitInterval
private abbrev J := Set.Icc (0:ℝ) 1
variable {M : Type} [MetricSpace M] {a δ B : ℝ}
open Excursion.Witness.Tape
variable {N : ℕ} {L G : Finset (Fin N)} {e : Domain ≃ M} {g : Interpolation M}
variable {z : Fin N → M} {D : Tape N L} {out : Fin N} {w : Fin N → ℝ}
variable {s A P E u C : ℝ}

namespace Plateau
variable (H : Plateau e g a δ B) (hb : ∀ i, dist (z i) (e center) ≤ B)
include H hb
lemma compare_three (i j : Fin N) :
    (dist (z i) (z j))^2/64 ≤ ∑ k : Fin 3, (coords e z i k - coords e z j k)^2 ∧
    (∑ k : Fin 3, (coords e z i k - coords e z j k)^2) ≤ 64*(dist (z i) (z j))^2 := by
  let x := e.symm (z i)
  let y := e.symm (z j)
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨H.amp.le,H.upper⟩
  have hd : δ ∈ Set.Icc (0:ℝ) 1 := ⟨H.period.le,by linarith [H.tiny]⟩
  have hx : 1/2 ≤ ycoord x := (H.vertex hb i).1
  have hy : 1/2 ≤ ycoord y := (H.vertex hb j).1
  have eq : dist (z i) (z j) = lengthDist a δ x y := by
    have h := H.distance x y
    rw [show e x = z i from e.apply_symm_apply _,show e y = z j from e.apply_symm_apply _] at h
    exact h
  have h (v) : lengthDist a δ center (e.symm (z v)) ≤ B := by
    change piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain _ _ ≤ _
    rw [← H.distance,e.apply_symm_apply,dist_comm]
    exact hb v
  have lo := quick_line ha hd x y hx hy
  have hi := coordinate_dist_upper_local ha hd H.trap (h i) (h j)
  rw [←eq] at lo
  change dist (x : XE) y ≤ 8*lengthDist a δ x y at hi
  rw [←eq] at hi
  have sq : (dist (x : XE) y)^2 = ∑ k : Fin 3, (coords e z i k - coords e z j k)^2 := by
    rw [dist_eq_norm,coord_norm_sq,Fin.sum_univ_three]
    simp only [map_sub,Pi.sub_apply,coords,x,y]
  rw [← sq]
  constructor
  · linarith only [pow_le_pow_left₀ dist_nonneg lo 2]
  linarith only [pow_le_pow_left₀ dist_nonneg hi 2]

theorem estimates (hz : D.Realizes g z) (hs : 1 ≤ s) (hp : 1 ≤ P) (he : B = P*(δ*s))
    (hw : ∀ v, 0 < w v) (hG : G ⊆ L) (hn : G.Nonempty) :
    (D.replay (coords e z) w H.period hw hG hn).Bounds (D.span z δ) s P := by
  let R := D.replay (coords e z) w H.period hw hG hn
  have hu := H.period
  have eq (i : Fin 3) v : R.Z i v = coords e z v i / δ := by
    fin_cases i <;> simp [Program.Z,R,replay,Program.graph,div_eq_inv_mul]
  have sd (v x) : R.square v x =
      (∑ k : Fin 3, (coords e z v k - coords e z x k)^2)/δ^2 := by
    simp only [Program.square,eq,← sub_div,div_pow,sum_div]
  refine ⟨hs,hp,?_,?_,?_,?_⟩
  · intro v x
    rw [sd,div_le_iff₀ (by positivity)]
    have hh := dist_triangle_right (z v) (z x) (e center)
    have h : dist (z v) (z x) ≤ 2*(P*(δ*s)) := by linarith only [hh,hb v,hb x,he]
    linarith only [(H.compare_three hb v x).2,pow_le_pow_left₀ dist_nonneg h 2]
  · intro i j
    obtain ⟨q,v,T,h0,h1,hg⟩ := H.arc_at hz hb j
    have t := T.all_center H.upper H.tiny i (D.op j).fraction (D.op j).fraction.property
    rw [h0,h1,hg] at t
    change |R.defect (R.Z i) j| ≤ _
    unfold Program.defect
    simp only [eq]
    simp only [R,replay,Program.variance,Bool.false_eq_true,if_false,if_true]
    unfold Program.mix at *
    simp only [← mul_div_assoc,← add_div,← sub_div,abs_div,abs_of_pos hu,div_le_iff₀ hu]
    linarith only [t]
  · intro j
    rw [sd,div_le_iff₀ (by positivity),span,div_pow]
    change _ ≤ 64*(D.chord z j ^2/δ^2)*δ^2
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    simpa [R,replay,chord,dist_comm (z (D.op j).right) (z (D.op j).left)] using (H.compare_three hb (D.op j).right (D.op j).left).2
  · intro j
    rw [sd,span,div_pow,div_right_comm]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa [R,replay,chord,dist_comm (z (D.op j).right) (z (D.op j).left)] using (H.compare_three hb (D.op j).right (D.op j).left).1

end Plateau
end Witness
end Excursion
