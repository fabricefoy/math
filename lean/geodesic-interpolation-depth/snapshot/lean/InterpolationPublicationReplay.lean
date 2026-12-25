import InterpolationUniformRate

/- The proof of unrestricted with the finite replay and its distance estimate
   retained in the conclusion. The exclusion uses only apex proximity. -/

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
open KKM.OscillatorySharpStability Metric KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open scoped unitInterval
private abbrev J := Set.Icc (0:ℝ) 1
variable {M : Type} [MetricSpace M] {a δ B : ℝ}
open Excursion.Witness.Tape
variable {N : ℕ} {L G : Finset (Fin N)} {e : Domain ≃ M} {g : Interpolation M}
variable {z : Fin N → M} {D : Tape N L} {out : Fin N} {w : Fin N → ℝ}
variable {s A P E u C : ℝ}


open Program
open KKM.OscillatoryDepthLowerBound KKM.HullStageDescent
open private apex apex_coordinates apex_distance_le replay_from_apex exists_barrier_split
  from OscillatoryDepthLowerBound
open private flatLift_height from OscillatoryChordHeight
open KKM.OscillatoryKleinFan (flatLift)

/- Choose the actual flat triple and a reachable target first. The same
interpolation and target work for every qualifying evaluated program. -/
theorem metric_trace_replay :
    ∃ a₀ > (0 : ℝ), ∃ fan > (0 : ℝ), ∃ R₀ > (0 : ℝ),
    ∀ (a δ s : ℝ) (ha : a ∈ J) (hδ : δ ∈ J), a ≤ a₀ → 0 < a →
    ∀ _hdp : 0 < δ, δ ≤ 1/2 → 1 ≤ s → δ*s ≤ R₀ → δ*s ≤ 1/100000 →
    fan*(δ*s) ≤ 1 → 128*(1+670) ≤ fan*s →
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, CatZeroVertexComparison g ∧ ∃ S : Set Domain,
    S = KKM.OscillatoryKleinFan.seeds (δ*s) ∧ S.ncard = 3 ∧
    S ⊆ closedBall center (600*(δ*s)) ∧
    (∃ m : ℕ, ∃ v ∈ stage g.interp S m, dist (apex (fan*a*δ*(δ*s)^2)) v ≤ 670*a*δ^2*(δ*s)) ∧
    ∀ y : Domain, dist (apex (fan*a*δ*(δ*s)^2)) y ≤ 670*a*δ^2*(δ*s) →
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
  refine ⟨g,hcat,S,named.symm,hcard,hball,⟨m,v,hv,hdv⟩,?_⟩
  intro v hdv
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
end

open scoped Classical
open InterpolationOrderedPair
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

open KKM KKM.OscillatoryChordHeight Excursion.Witness.Tape
open KKM.OscillatoryDepthLowerBound KKM.HullStageDescent Program
open KKM.OscillatorySharpStability Metric KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard

/- The evaluation, visit law and stopped estimates all refer to the same trimmed program. -/
open private apex from OscillatoryDepthLowerBound
theorem metric_launch_replay :
    ∃ a₀ > (0 : ℝ), ∃ fan > (0 : ℝ), ∃ R₀ > (0 : ℝ),
    ∀ (a δ s : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : δ ∈ Set.Icc (0:ℝ) 1), a ≤ a₀ → 0 < a →
    ∀ _hdp : 0 < δ, δ ≤ 1/2 → 1 ≤ s → δ*s ≤ R₀ → δ*s ≤ 1/100000 →
    fan*(δ*s) ≤ 1 → 128*(1+670) ≤ fan*s →
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, CatZeroVertexComparison g ∧ ∃ S : Set Domain,
    S = KKM.OscillatoryKleinFan.seeds (δ*s) ∧ S.ncard = 3 ∧
    S ⊆ closedBall center (600*(δ*s)) ∧
    (∃ m : ℕ, ∃ v ∈ stage g.interp S m, dist (apex (fan*a*δ*(δ*s)^2)) v ≤ 670*a*δ^2*(δ*s)) ∧
    ∀ y : Domain, dist (apex (fan*a*δ*(δ*s)^2)) y ≤ 670*a*δ^2*(δ*s) →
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
    ∃ Q : R.Prepared a (V.tape.span (z ∘ V.idV) δ) s A 600 u C fan h, Q.S.out = V.root ∧
    launchFloor fan C ≤ R.graph.totalLoad/s^2 ∧
    ∀ {b β br r θ E₁ u₀ : ℝ} (U : R.graph.Selected b β br r) (_same : s = U.s)
    (_hc : 1+(600:ℝ)^2/u ≤ C) (_hu : u ≤ 1) (_hA : 1 ≤ A)
    (_size : U.c = allowance fan 600 C u A)
    (_feeOne : 4 ≤ E₁)
    (_theta : 0 < θ)
    (_small : θ ≤ 1/4)
    (_angle : θ*(1+4*600^2) ≤ h/16)
    (_discard : θ⁻¹*(1+E₁)*(5*u) ≤ h/32)
    (_minorPos : 0 < u₀)
    (_transverse : 4096*(θ⁻¹)^2*(1+4*600^2)*u₀ ≤ h^2)
    (_rank : 64*U.c^2*b ≤ h)
    (_ceiling : 4 ≤ U.M)
    (_ceilingFee : 128*U.c^3 ≤ h*U.M)
    (_floor : 8*U.c*U.ell ≤ u₀)
    (_epos : 0 < U.e)
    (_accuracy : U.e ≤ u₀/(8*U.c))
    (_exception : U.p ≤ u₀/(8*U.c^2))
    (_cutoff : U.t ≤ u₀/(16*U.c^2))
    (_horizon : 64*θ⁻¹*U.c ≤ (U.n:ℝ)*h)
    (_deficit : U.c^2*((U.n:ℝ)/R.graph.totalLoad) ≤ h/128)
    (_spatial : 32*θ⁻¹*U.c ≤ h*U.s),
    R.graph.LaunchData (R.witnessSignal R.Kgood) U θ h (4*600^2) E₁ (5*u) u₀ := by
  obtain ⟨a₀,ha₀,fan,hfan,R₀,hR₀,H⟩ := metric_trace_replay
  refine ⟨a₀,ha₀,fan,hfan,R₀,hR₀,?_⟩
  intro a δ s ha hδ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨g,cmp,S,named,hS,hB,reach,H'⟩ := H a δ s ha hδ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨g,cmp,S,named,hS,hB,reach,?_⟩
  intro y hy
  intro N L z D out A u C h hz inputs F close small radius scale fee target pos
  obtain ⟨w,hw,bal,V,size,hn,Q,hq⟩ := H' y hy hz inputs F close small radius scale fee target pos
  refine ⟨w,hw,bal,V,size,hn,Q,hq,Q.trace_mass.1,?_⟩
  exact fun U => Q.from_program U

end Witness
end Excursion
end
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
open private apex from OscillatoryDepthLowerBound

/- S and y are fixed before the gate multiplier and before the tape. -/
def HardNear (X : Fixed fan) {M : Type} [MetricSpace M] (g : Interpolation M) (S : Set M) (y : M)
    (s tol R : ℝ) (o : M) : Prop :=
  S.ncard = 3 ∧ S ⊆ Metric.closedBall o (600*R) ∧
  ∀ {N : ℕ} {L : Finset (Fin N)} {z : Fin N → M} {T : Tape N L} {out : Fin N},
    T.Realizes g z → (∀ i ∉ L, z i ∈ S) → dist (z out) y ≤ tol →
    ∀ A : ℝ, 1 ≤ A → (∃ D : Plan X A, D.S ≤ s) → A*s^3 < (L.card:ℝ)

/- A single multiplier allowance works for every later scale, even when all
fractions and references in the tape depend on that scale. -/
theorem unrestricted_replay :
    ∃ a₁ > (0:ℝ), ∃ fan > (0:ℝ), ∃ R₁ > (0:ℝ), ∃ G : ℝ, 0 ≤ G ∧
    let K := 3*(10000+1000*G+exp (500*G))^2
    1 ≤ K ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ ha : a ∈ Set.Icc (0:ℝ) 1,
    ∀ R : ℝ, 0 < R → R ≤ R₁ → ∀ s : ℝ, exp K ≤ s →
    ∃ hδ : R/s ∈ Set.Icc (0:ℝ) 1,
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, CatZeroVertexComparison g ∧ ∃ S : Set Domain, S = KKM.OscillatoryKleinFan.seeds R ∧ S.ncard = 3 ∧
    S ⊆ closedBall center (600*R) ∧
    (∃ j : ℕ, ∃ v ∈ stage g.interp S j, dist (apex (fan*a*(R/s)*R^2)) v ≤ 670*a*(R/s)^2*R) ∧
    ∀ y : Domain, dist (apex (fan*a*(R/s)*R^2)) y ≤ 670*a*(R/s)^2*R →
    ∀ {N : ℕ} {L : Finset (Fin N)} {z : Fin N → Domain} {T : Tape N L} {out : Fin N},
      T.Realizes g z → (∀ i ∉ L, z i ∈ S) → dist (z out) y ≤ fan/64*(a*(R/s)*R^2) →
      (log s / K)^((5000:ℝ)⁻¹) * s^3 < (L.card:ℝ) := by
  obtain ⟨a₀,h₀,fan,hf,R₀,hr,metric⟩ := Witness.metric_launch_replay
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
  obtain ⟨g,cmp,S,named,hcard,hball,reachReplay,all⟩ := W
  refine ⟨hδ,g,cmp,S,by simpa only [norm] using named,hcard,by simpa only [norm] using hball,by simpa only [norm] using reachReplay,?_⟩
  intro y hy
  have hy' : dist (apex (fan*a*(R/s)*(R/s*s)^2)) y ≤ 670*a*(R/s)^2*(R/s*s) := by simpa only [norm] using hy
  have Y : HardNear X g S y s (fan/64*(a*(R/s)*(R/s*s)^2)) (R/s*s) center := by
    refine ⟨hcard,hball,?_⟩
    intro N L z T out hz inp close A ha' plan
    obtain ⟨U,reach⟩ := plan
    by_contra! short
    have hr : T.Recipe (R/s) s A 600 X.u X.C :=
      ⟨by norm_num,hdp,X.hg.trans sg,zero_lt_one.trans_le ha',X.hu,short,X.hc⟩
    have growth := X.big.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans X.hg) sg 2) hf.le)
    obtain ⟨w,_,_,V,_,hn,Q,_,_⟩ := all y hy' hz inp hr close growth rad
      (X.chord.trans (mul_le_mul_of_nonneg_left sg hf.le)) X.target X.hi X.hh
    apply U.exclude reach Q
    intro v hv
    rw [U.eqa₀]
    exact Prepared.chosen_load V.tape (z ∘ V.idV) (w ∘ V.idV) (R/s) s A 600 X.u X.C v hv
  intro N L z T' out eval inputs close
  have exclude (A : ℝ) (ha' : 1 ≤ A) : Seven G A (fun F => F ≤ s → A*s^3 < (L.card:ℝ)) := by
    obtain ⟨U⟩ := Plan.make X ha'
    apply U.seven T
    intro reach
    exact Y.2.2 eval inputs (by simpa only [norm] using close) A ha' ⟨U,reach⟩
  simpa only [power,Nat.cast_ofNat] using through_seven_fixed hg hs exclude big

end Plan

end Excursion.Uniform
end
