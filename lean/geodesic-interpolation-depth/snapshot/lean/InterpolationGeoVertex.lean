import InterpolationGeoChart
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
variable {M : Type} [MetricSpace M] {a δ B : ℝ}


open Excursion.Witness.Tape
variable {N : ℕ} {L G : Finset (Fin N)} {e : Domain ≃ M} {g : Interpolation M}
variable {z : Fin N → M} {D : Tape N L} {out : Fin N} {w : Fin N → ℝ}
variable {s A P E u C : ℝ}

def coords (e : Domain ≃ M) (z : Fin N → M) (i : Fin N) := toCoordinates (e.symm (z i))
def sizeY (p : X) := |p 2/p 1|

namespace Plateau
variable (H : Plateau e g a δ B) (hz : D.Realizes g z)
variable (hb : ∀ i, dist (z i) (e center) ≤ B)
include H hb
lemma length_one (D : Tape N L) (i : L) : D.chord z i ≤ 1 := by
  unfold Tape.chord
  have h := dist_triangle_right (z (D.op i).left) (z (D.op i).right) (e center)
  linarith only [h,hb (D.op i).left,hb (D.op i).right,H.trap]

lemma vertex (i) :
    1/2 ≤ coords e z i 1 ∧ coords e z i 1 ≤ 2 := by
  have h := (H.trap_at (e.symm (z i)) (by simpa using hb i)).1
  unfold coords
  unfold radiusSq at h
  constructor <;> nlinarith [sq_nonneg (toCoordinates (e.symm (z i)) 0)]

include hz

theorem arc_at (i : ↥L) : ∃ q v, ArcData a δ (δ*D.span z δ i) q v ∧
    q 0 = coords e z (D.op i).left ∧ q 1 = coords e z (D.op i).right ∧
    q (D.op i).fraction = coords e z i.val := by
  rw [Tape.span,mul_div_cancel₀ _ H.period.ne']
  obtain ⟨q,v,h,left,right,gate⟩ := H.chart (hb (D.op i).left) (hb (D.op i).right)
  refine ⟨q,v,h,left,right,?_⟩
  rw [gate,← hz i];rfl

theorem normalized_vertex (seed : ∀ i ∉ L, coords e z i 2 = 0) (i : Fin N) :
    sizeY (coords e z i) ≤ (49*a*δ/2)*B^2 := by
  have ha := H.amp
  have ht := H.period
  refine D.reroot H.cat H.speed hz (e center) hb (fun j => sizeY (coords e z j)) (by intro j hj; simp [sizeY,seed j hj])
    (by positivity) ?_ i
  · intro j
    obtain ⟨q,v,Q,h₀,h₁,hj⟩ := H.arc_at hz hb j
    have hh := Q.both_signs _ (D.op j).fraction.property
    rw [hj,h₀,h₁,Tape.span,mul_div_cancel₀ _ ht.ne'] at hh
    unfold Tape.mean Tape.tau sizeY
    linarith only [hh]

theorem corrected_cap (hs : 1 ≤ s) (hB : B = P*(δ*s))
    (seed : ∀ i ∉ L, coords e z i 2 = 0) (i : Fin N) :
    |ArcData.adjusted a δ (coords e z i)| ≤ (100*P^2+1)*s^2 := by
  have ha := H.amp
  have ht := H.period
  have hf := H.normalized_vertex hz hb seed i
  let p := coords e z i
  have hy := H.vertex hb i
  have hy' : 0 < p 1 := by linarith [show 1/2 ≤ p 1 from hy.1]
  have hh : |p 2| ≤ 2*((49*a*δ/2)*B^2) := by
    rw [show |p 2| = |p 2/p 1| *p 1 by
      rw [abs_div,abs_of_pos hy',div_mul_cancel₀ _ hy'.ne'] ]
    exact (mul_le_mul hf hy.2 hy'.le (by positivity)).trans_eq (mul_comm _ _)
  rw [hB] at hh
  have hn : |p 2/(a*δ^3)| ≤ 49*P^2*s^2 := by
    rw [abs_div,abs_of_pos (mul_pos ha (pow_pos ht 3)),div_le_iff₀ (by positivity)]
    linarith only [hh]
  unfold ArcData.adjusted
  apply (abs_add_le _ _).trans
  rw [abs_div _ 4,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [hn,Real.abs_cos_le_one (2*(p 0/δ)),show 1 ≤ s^2 by nlinarith,sq_nonneg (P*s)]

theorem gates (hw : ∀ v, 0 < w v) (hG : G ⊆ L) (hn : G.Nonempty) :
    ∃ S : Segments (D.replay (coords e z) w H.period hw hG hn) a (D.span z δ),
      S.point = coords e z := by
  choose q v arc left right gate using H.arc_at hz hb
  exact ⟨⟨coords e z,fun _ => rfl,fun _ => rfl,q,v,arc,left,right,gate⟩,rfl⟩

end Plateau
end Witness
end Excursion
