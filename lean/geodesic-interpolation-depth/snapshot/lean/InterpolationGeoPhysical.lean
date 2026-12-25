import InterpolationGeoPresent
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

variable {fan h : ℝ}
namespace Plateau
variable (H : Plateau e g a δ (P*(δ*s))) (hz : D.Realizes g z)
variable (hb : ∀ i, dist (z i) (e center) ≤ P*(δ*s))
variable (seed : ∀ i ∉ L, coords e z i 2 = 0)
variable (bal : D.Balance out w)
include H hz hb seed bal

theorem from_chart (hw : ∀ v, 0 < w v) (hG : G ⊆ L) (hn : G.Nonempty) :
    ∃ S : (D.replay (coords e z) w H.period hw hG hn).Source a (D.span z δ),
      S.out = out := by
  obtain ⟨Q,_⟩ := H.gates hz hb hw hG hn
  exact ⟨⟨out,Tape.replay_flow bal,seed,fun i => Classical.choice (Q.exists_chord i)⟩,rfl⟩

/-- A nonempty good event follows from the output height. Use the full set
as an auxiliary vertex set solely to evaluate the five tests. -/
theorem populated (F : D.Recipe δ s A P u C) (hw : ∀ i, 0 < w i)
    (hd : 1 ≤ P) (hr : δ*s ≤ 1) (output : fan*s^2/2 ≤ coords e z out 2 / (a*δ^3))
    (small : 8 ≤ fan*s^2)
    (radius : 16*P*(32*P+2)*(100*P^2+1)*(δ*s) ≤ fan/16)
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) :
    (D.marked z w δ s A P (P^2) u C).Nonempty := by
  have hlive : L.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [seed out (by simp [he]),zero_div] at output
    linarith
  obtain ⟨S,hS⟩ := H.from_chart hz hb seed bal hw (show L ⊆ L from fun _ h => h) hlive
  have B' := Tape.make_band (q := coords e z) (hd := H.period) (hw := hw)
    (hG := Subset.refl L) (hn := hlive) bal H.cat H.speed hz hb F marked_sub
  have hlen (i) : δ*D.span z δ i ≤ 1 := by
    rw [Tape.span,mul_div_cancel₀ _ H.period.ne']
    exact H.length_one hb D i
  obtain ⟨i,h₁,h₂,h₃,h₄,h₅,h₆⟩ := AntiEmpty.some_test B' S hd rfl hr F.hs
    (H.corrected_cap hz hb F.hs (P := P) rfl seed) hlen
    (by rw [hS];exact output) small radius fee target
  refine ⟨i.val,mem_filter.mpr ⟨i.property,?_⟩⟩
  intro j hj
  have he : j = i := Subtype.ext hj
  subst j
  exact ⟨h₃,h₁,h₆,h₂,h₄,h₅⟩

def chosen (D : Tape N L) (z : Fin N → M) (w : Fin N → ℝ) (δ s A P u C : ℝ) :=
  D.marked z w δ s A P (P^2) u C

theorem launch (F : D.Recipe δ s A P u C) (hw : ∀ i, 0 < w i)
    (hn : (chosen D z w δ s A P u C).Nonempty)
    (hd : 1 ≤ P) (hr : δ*s ≤ 1) (output : fan*s^2/2 ≤ coords e z out 2 / (a*δ^3))
    (small : 8 ≤ fan*s^2)
    (radius : 16*P*(32*P+2)*(100*P^2+1)*(δ*s) ≤ fan/16)
    (scale : 1600*(1+C)*P^2 ≤ fan*s)
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) :
    let R := D.replay (coords e z) w H.period hw (show chosen D z w δ s A P u C ⊆ L from marked_sub) hn
    let S := R.witnessSignal R.Kgood
    (∃ src : R.Source a (D.span z δ), src.out = out) ∧
    R.Band (D.span z δ) s A P (P^2) u C ∧
    h ≤ (R.graph.totalLoad/s^2)*R.graph.launch.E (Graph.signalY S) ∧
    (R.graph.totalLoad/s^2)*R.graph.launch.E (R.graph.phaseErr S) ≤
      4*(5*u)+64*P^2/s+2/s^2 := by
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
  refine ⟨⟨S,hS⟩,B',?_,?_⟩
  · exact S.launch_gain B' hd rfl hr (H.corrected_cap hz hb F.hs (P := P) rfl seed)
      hlen hc (by rw [hS]; exact output) F.hs small radius scale fee target
  obtain ⟨Q,_⟩ := H.gates hz hb hw keep hn
  exact S.launch_cosine B' Q.speed Q.center hr

end Plateau
end Witness
end Excursion
