import InterpolationGeoOutput
import OscillatoryGlobalFlow
import OscillatoryDepthLowerBound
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
open Excursion.Witness.Tape
open KKM.OscillatoryDepthLowerBound KKM.HullStageDescent
open private apex apex_coordinates apex_distance_le replay_from_apex exists_barrier_split
  from OscillatoryDepthLowerBound
open private flatLift_height from OscillatoryChordHeight
open KKM.OscillatoryKleinFan (flatLift)

/-- Choose the actual flat triple and a reachable target first. The same
interpolation and target work for every qualifying evaluated program. -/
theorem metric_witness :
    ∃ a₀ > (0 : ℝ), ∃ fan > (0 : ℝ), ∃ R₀ > (0 : ℝ),
    ∀ (a δ s : ℝ) (ha : a ∈ J) (hδ : δ ∈ J), a ≤ a₀ → 0 < a →
    ∀ _hdp : 0 < δ, δ ≤ 1/2 → 1 ≤ s → δ*s ≤ R₀ → δ*s ≤ 1/100000 →
    fan*(δ*s) ≤ 1 → 128*(1+670) ≤ fan*s →
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, ∃ S : Set Domain, S.ncard = 3 ∧
    S ⊆ closedBall center (600*(δ*s)) ∧
    ∃ m : ℕ, ∃ y ∈ stage g.interp S m,
    ∀ {N : ℕ} {L : Finset (Fin N)} {z : Fin N → Domain} {D : Tape N L}
      {out : Fin N} {A u C h : ℝ},
    ∀ (_hz : D.Realizes g z)
    (_inputs : ∀ i ∉ L, z i ∈ S)
    (_F : D.Recipe δ s A 600 u C)
    (_close : dist (z out) y ≤ fan/64*(a*δ*(δ*s)^2))
    (_small : 8 ≤ fan*s^2)
    (_radius : 16*600*(32*600+2)*(100*600^2+1)*(δ*s) ≤ fan/16)
    (_scale : 1600*(1+C)*600^2 ≤ fan*s)
    (_fee : 64*(5*u) ≤ h) (_target : h ≤ fan/8),
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ D.Balance out w ∧
    ∃ V : D.Trim out w, V.L'.card ≤ L.card ∧
    ∃ hn : (Plateau.chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A 600 u C).Nonempty,
    let R := V.tape.replay (coords (Equiv.refl Domain) (z ∘ V.idV)) (w ∘ V.idV) _hdp V.inside (show Plateau.chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A 600 u C ⊆ V.L' from marked_sub) hn
    let S := R.witnessSignal R.Kgood
    (∃ src : R.Source a (V.tape.span (z ∘ V.idV) δ), src.out = V.root) ∧
    R.Band (V.tape.span (z ∘ V.idV) δ) s A 600 (600^2) u C ∧
    h ≤ (R.graph.totalLoad/s^2)*R.graph.launch.E (Graph.signalY S) ∧
    (R.graph.totalLoad/s^2)*R.graph.launch.E (R.graph.phaseErr S) ≤
      4*(5*u)+64*600^2/s+2/s^2 := by
  obtain ⟨a₀,h₀,hg⟩ := oscillatory_global_comparisons
  obtain ⟨lam,fan,R₀,hlam,hfan,hR₀,hsplit⟩ := exists_barrier_split
  refine ⟨a₀,h₀,fan,hfan,R₀,hR₀,?_⟩
  intro a δ s ha hδ ha₀ ha' hdp hδ' hs' hr hr' hfanR hrep
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  let e := Equiv.refl Domain
  obtain ⟨g,hg',hs,hcat,_,hc⟩ := hg a δ ha hδ ha₀ hdp
  have hd : HasLengthDistance a δ e := fun _ _ => rfl
  have hR := mul_pos hdp (lt_of_lt_of_le zero_lt_one hs')
  have hδR := le_mul_of_one_le_right hdp.le hs'
  obtain ⟨x,y,z,hcard,hball,hleaf,_⟩ :=
    exists_bounded_triple_with_leaf_and_stage_bounds ha'.le ha.2 hdp hδ' hR hr'
      e g hc hs hcat hd hg'
  let S : Set Domain := {flatLift x,flatLift y,flatLift z}
  obtain ⟨m,v,hv,hdv⟩ := replay_from_apex hsplit hlam hfan ha' ha.2 hdp hδR hr
    e g hc hs hd hg' (S := S) hleaf
  refine ⟨g,S,hcard,hball,m,v,hv,?_⟩
  intro N L z' D out A u C h hz inputs F close small radius scale fee target
  have H : Plateau e g a δ (600*(δ*s)) :=
    ⟨ha',ha.2,hdp,hδ',by linarith only [hr'],hs,hc.lower,fun _ _ => rfl,hg'⟩
  let p := apex (fan*a*δ*(δ*s)^2)
  have hp : dist p center ≤ 600*(δ*s) := by
    apply (apex_distance_le e hd _).trans
    rw [abs_of_nonneg (by positivity)]
    have hu := mul_le_mul_of_nonneg_left hfanR (show 0 ≤ a*δ*(δ*s) by positivity)
    have hv' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hdp.le ha.2) hR.le
    calc
      _ = a*δ*(δ*s)*(fan*(δ*s)) := by ring
      _ ≤ a*δ*(δ*s) := hu.trans_eq (mul_one _)
      _ ≤ δ*(δ*s) := hv'
      _ ≤ 600*(δ*s) := mul_le_mul_of_nonneg_right (by linarith only [hδ']) hR.le
  have high : fan*a*δ*(δ*s)^2 ≤ toCoordinates (e.symm p) 2 := by
    change _ ≤ toCoordinates (apex _) 2
    rw [apex_coordinates]
    exact le_rfl
  have prox : dist (z' out) p ≤ fan/32*(a*δ*(δ*s)^2) := by
    have hsl := mul_le_mul_of_nonneg_right hrep (show 0 ≤ a*δ^2*(δ*s) by positivity)
    change dist p v ≤ _ at hdv
    linarith only [dist_triangle_right (z' out) p v,close,hdv,hsl,show 0 ≤ a*δ^2*(δ*s) by positivity]
  have hseed : ∀ i ∉ L, coords e z' i 2 = 0 := by
    intro i hi
    obtain hx|hy|hz' := (show z' i = flatLift x ∨ z' i = flatLift y ∨ z' i = flatLift z from inputs i hi)
    all_goals
      change toCoordinates (z' i) 2 = 0
      first | rw [hx,flatLift_height] | rw [hy,flatLift_height] | rw [hz',flatLift_height]
  exact H.finite_program hz (fun i hi => mem_closedBall.mp (hball (inputs i hi))) hseed F
    (by norm_num) (by linarith only [hr']) hp high prox small radius scale fee target

end Witness
end Excursion
