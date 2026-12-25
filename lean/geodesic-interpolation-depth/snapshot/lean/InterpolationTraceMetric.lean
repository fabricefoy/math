import InterpolationTraceLine
import InterpolationTraceJet
import InterpolationTraceFields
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


open Program
namespace Plateau
variable (H : Plateau e g a δ (P*(δ*s))) (hz : D.Realizes g z)
variable (hb : ∀ i, dist (z i) (e center) ≤ P*(δ*s))
variable (seed : ∀ i ∉ L, coords e z i 2 = 0)
variable (bal : D.Balance out w)
include H hz hb seed bal

theorem prepare (F : D.Recipe δ s A P u C) (hw : ∀ i, 0 < w i)
    (hn : (chosen D z w δ s A P u C).Nonempty)
    (hd : 1 ≤ P) (hr : δ*s ≤ 1) (output : fan*s^2/2 ≤ coords e z out 2 / (a*δ^3))
    (small : 8 ≤ fan*s^2)
    (radius : 16*P*(32*P+2)*(100*P^2+1)*(δ*s) ≤ fan/16)
    (scale : 1600*(1+C)*P^2 ≤ fan*s)
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) (hp : 0 < h) :
    let R := D.replay (coords e z) w H.period hw (show chosen D z w δ s A P u C ⊆ L from marked_sub) hn
    ∃ Q : R.Prepared a (D.span z δ) s A P u C fan h, Q.S.out = out := by
  let G := chosen D z w δ s A P u C
  have keep : G ⊆ L := marked_sub
  let R := D.replay (coords e z) w H.period hw keep hn
  obtain ⟨S,hS⟩ := H.from_chart hz hb seed bal hw keep hn
  have B' : R.Band (D.span z δ) s A P (P^2) u C :=
    Tape.make_band bal H.cat H.speed hz hb F (show D.marked z w δ s A P (P^2) u C ⊆ G from fun _ h => h)
  have hlen (i) : δ*D.span z δ i ≤ 1 := by
    rw [Tape.span,mul_div_cancel₀ _ H.period.ne']
    exact H.length_one hb D i
  have hc (i : ↥L) (hi : i.val ∈ G) : D.span z δ i ≤ C := marked_cap i hi

  obtain ⟨Q,_⟩ := H.gates hz hb hw keep hn
  have qT : R.Tests (D.span z δ) s A P (P^2) u C := by
    refine ⟨hc,?_,?_,?_⟩
    · intro i hi
      exact ((mem_filter.mp hi).2 i rfl).2.2.2.1
    · intro i hi
      exact ((mem_filter.mp hi).2 i rfl).1
    intro i hi
    exact ((mem_filter.mp hi).2 i rfl).2.2.2.2
  exact ⟨⟨S,Q,H.estimates hb hz F.hs hd rfl hw keep hn,qT,B',hr,
    H.corrected_cap hz hb F.hs (P := P) rfl seed,hlen,(by rw [hS]; exact output),small,radius,scale,
    fee,target,hp⟩,hS⟩

omit H hz hb seed bal in
theorem prepare_tape (H : Plateau e g a δ (P*(δ*s))) (hz : D.Realizes g z)
    (inputs : ∀ i ∉ L, dist (z i) (e center) ≤ P*(δ*s))
    (seed : ∀ i ∉ L, coords e z i 2 = 0)
    (F : D.Recipe δ s A P u C)
    (hd : 1 ≤ P) (hr : δ*s ≤ 1) {y : M}
    (ht : dist y (e center) ≤ P*(δ*s))
    (high : fan*a*δ*(δ*s)^2 ≤ toCoordinates (e.symm y) 2)
    (close : dist (z out) y ≤ fan/32*(a*δ*(δ*s)^2))
    (small : 8 ≤ fan*s^2)
    (radius : 16*P*(32*P+2)*(100*P^2+1)*(δ*s) ≤ fan/16)
    (scale : 1600*(1+C)*P^2 ≤ fan*s)
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) (hp : 0 < h) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ D.Balance out w ∧
    ∃ V : D.Trim out w, V.L'.card ≤ L.card ∧
    ∃ hn : (chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A P u C).Nonempty,
    let R := V.tape.replay (coords e (z ∘ V.idV)) (w ∘ V.idV) H.period V.inside (show chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A P u C ⊆ V.L' from marked_sub) hn
    ∃ Q : R.Prepared a (V.tape.span (z ∘ V.idV) δ) s A P u C fan h, Q.S.out = V.root := by
  have hb := Tape.trap_inputs hz inputs
  have output : fan*s^2/2 ≤ coords e z out 2 / (a*δ^3) := by
    have ht' := (abs_le.mp (H.vertical_dist (hb out) ht)).2
    have hδ := H.period
    have ha := H.amp
    have hfan : 0 < fan := pos_of_mul_pos_left (by linarith only [small] : 0 < fan*s^2)
      (sq_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < a*δ^3)).mpr
    unfold coords
    nlinarith only [ht',high,close,show 0 ≤ fan*a*δ*(δ*s)^2 by positivity]
  obtain ⟨w,hw,hbal,_⟩ := D.expand H.cat H.speed hz out (e center) hb
  obtain ⟨V⟩ := D.compress hbal hw
  let z' := z ∘ V.idV
  have hz' := V.evaluation H.speed hz
  have hb' := fun i => hb (V.idV i)
  have seed' : ∀ i ∉ V.L', coords e z' i 2=0 :=
    fun i hi => seed _ (fun h' => hi ((V.live i).mpr h'))
  have F' : V.tape.Recipe δ s A P u C :=
    ⟨F.hp,F.ht,F.hs,F.ha,F.hu,le_trans (Nat.cast_le.mpr V.size) F.count,F.cap⟩
  have hout' : fan*s^2/2 ≤ coords e z' V.root 2 / (a*δ^3) := by
    simpa [coords,z',V.same] using output
  have hn := H.populated hz' hb' seed' V.flow F' V.inside hd hr hout' small radius fee target
  exact ⟨w,hw,hbal,V,V.size,hn,H.prepare hz' hb' seed' V.flow F' V.inside hn hd hr hout'
    small radius scale fee target hp⟩

end Plateau
open KKM.OscillatoryDepthLowerBound KKM.HullStageDescent
open private apex apex_coordinates apex_distance_le replay_from_apex exists_barrier_split
  from OscillatoryDepthLowerBound
open private flatLift_height from OscillatoryChordHeight
open KKM.OscillatoryKleinFan (flatLift)

/-- Choose the actual flat triple and a reachable target first. The same
interpolation and target work for every qualifying evaluated program. -/
theorem metric_trace :
    ∃ a₀ > (0 : ℝ), ∃ fan > (0 : ℝ), ∃ R₀ > (0 : ℝ),
    ∀ (a δ s : ℝ) (ha : a ∈ J) (hδ : δ ∈ J), a ≤ a₀ → 0 < a →
    ∀ _hdp : 0 < δ, δ ≤ 1/2 → 1 ≤ s → δ*s ≤ R₀ → δ*s ≤ 1/100000 →
    fan*(δ*s) ≤ 1 → 128*(1+670) ≤ fan*s →
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, ∃ S : Set Domain,
    S = KKM.OscillatoryKleinFan.seeds (δ*s) ∧ S.ncard = 3 ∧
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
    (_fee : 64*(5*u) ≤ h) (_target : h ≤ fan/8) (_hp : 0 < h),
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ D.Balance out w ∧
    ∃ V : D.Trim out w, V.L'.card ≤ L.card ∧
    ∃ hn : (Plateau.chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A 600 u C).Nonempty,
    let R := V.tape.replay (coords (Equiv.refl Domain) (z ∘ V.idV)) (w ∘ V.idV) _hdp V.inside (show Plateau.chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A 600 u C ⊆ V.L' from marked_sub) hn
    ∃ Q : R.Prepared a (V.tape.span (z ∘ V.idV) δ) s A 600 u C fan h, Q.S.out = V.root := by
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
  obtain ⟨x,y,z,named,hcard,hball,hleaf,_⟩ :=
    named_bounded_triple ha'.le ha.2 hdp hδ' hR hr'
      e g hc hs hcat hd hg'
  let S : Set Domain := {flatLift x,flatLift y,flatLift z}
  obtain ⟨m,v,hv,hdv⟩ := replay_from_apex hsplit hlam hfan ha' ha.2 hdp hδR hr
    e g hc hs hd hg' (S := S) hleaf
  refine ⟨g,S,named.symm,hcard,hball,m,v,hv,?_⟩
  intro N L z' D out A u C h hz inputs F close small radius scale fee target hh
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
  exact Plateau.prepare_tape H hz (fun i hi => mem_closedBall.mp (hball (inputs i hi))) hseed F
    (by norm_num) (by linarith only [hr']) hp high prox small radius scale fee target hh

end Witness
end Excursion
