import InterpolationGeoPhysical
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

lemma Tape.trap_inputs {B : ℝ} {o : M} (hz : D.Realizes g z)
    (inputs : ∀ i ∉ L, dist (z i) o ≤ B) : ∀ i, dist (z i) o ≤ B := by
  suffices h : ∀ k : ℕ, ∀ i : Fin N, N ≤ i.val+k → dist (z i) o ≤ B from
    fun i => h N i (by omega)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    by_cases hv : i ∈ L
    · let j : ↥L := ⟨i,hv⟩
      have hl : i.val < (D.op j).left.val := D.left j
      have hr : i.val < (D.op j).right.val := D.right j
      rw [show z i = _ from hz j]
      exact mem_closedBall.mp (g.mem_closedBall (mem_closedBall.mpr (ih _ (by omega)))
        (mem_closedBall.mpr (ih _ (by omega))) _)
    exact inputs i hv

namespace Plateau
open private coord_norm_sq from OscillatorySplitMinimization

lemma vertical_dist (H : Plateau e g a δ B) {x y : M}
    (hx : dist x (e center) ≤ B) (hy : dist y (e center) ≤ B) :
    |toCoordinates (e.symm y) 2 - toCoordinates (e.symm x) 2| ≤ 8*dist x y := by
  let c := e.symm x
  let z' := e.symm y
  obtain ⟨γ,_,_,_⟩ := H.chords c z'
  obtain ⟨P',_⟩ := PiecewiseCurve.exists_one_piece γ (lengthConnection a δ).g
  have hc := (H.trap_at c (by simpa [c] using hx)).2
  have h := coordinate_distance_lower H.amp.le H.upper H.period.le (by linarith [H.tiny])
    c z' (show (0 : ℝ) ≤ 1/2 by norm_num) (by linarith only [hc]) ⟨P'⟩
  rw [← H.distance,show e c = x from e.apply_symm_apply _,show e z' = y from e.apply_symm_apply _] at h
  have hd : dist x y < 1/32 := by linarith only [dist_triangle_right x y (e center),hx,hy,H.trap]
  rw [min_eq_right (show dist (z' : XE) c ≤ 1/2 by
    by_contra! hh
    rw [min_eq_left hh.le] at h
    linarith only [h,hd])] at h
  apply le_trans _ (show dist (z' : XE) c ≤ 8*dist x y by linarith only [h])
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,coord_norm_sq,map_sub,Pi.sub_apply]
  exact le_add_of_nonneg_left (by positivity)

/-- Start with the original evaluations, including any unused instructions.
All scaled estimates on the support use the restriction of one visit vector. -/
theorem finite_program (H : Plateau e g a δ (P*(δ*s))) (hz : D.Realizes g z)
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
    (fee : 64*(5*u) ≤ h) (target : h ≤ fan/8) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ D.Balance out w ∧
    ∃ V : D.Trim out w, V.L'.card ≤ L.card ∧
    ∃ hn : (chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A P u C).Nonempty,
    let R := V.tape.replay (coords e (z ∘ V.idV)) (w ∘ V.idV) H.period V.inside (show chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A P u C ⊆ V.L' from marked_sub) hn
    let S := R.witnessSignal R.Kgood
    (∃ src : R.Source a (V.tape.span (z ∘ V.idV) δ), src.out = V.root) ∧
    R.Band (V.tape.span (z ∘ V.idV) δ) s A P (P^2) u C ∧
    h ≤ (R.graph.totalLoad/s^2)*R.graph.launch.E (Graph.signalY S) ∧
    (R.graph.totalLoad/s^2)*R.graph.launch.E (R.graph.phaseErr S) ≤
      4*(5*u)+64*P^2/s+2/s^2 := by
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
  exact ⟨w,hw,hbal,V,V.size,hn,H.launch hz' hb' seed' V.flow F' V.inside hn hd hr hout'
    small radius scale fee target⟩

end Plateau
end Witness
end Excursion
