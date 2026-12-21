import EinsteinRankOneDescent
import ShortChordOrdinaryTransfer

/-! Endpoint ranks and attained rank-one descent for ordinary minimizing stages. -/
open Filter Set Metric Module
open scoped Topology InnerProductSpace
namespace KKM.EinsteinRankOneOrdinary

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart ShortHullTrapping
  EinsteinFourJetChord EinsteinRadialHull EinsteinRankOneDescent EinsteinRepeatedMinimizingHull
  ShortChordOrdinaryTransfer CurvedNormalChart GaussLemma NormalChartLength
  AmbientChartDistance HullInterpolation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Coords ι
local notation "Y" => EuclideanSpace ℝ ι

/-- The length-minimizing witness and its uniqueness give exactly the
agreement needed for transfer of every finite stage. -/
theorem agreement_of_ambientMinimizer
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    {a b : X} (h : AmbientMinimizer hO hp hd g a b) :
    let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
    (a,b) ∈ g.segmentDomain ∧
      (∃ C : ChartCurve m.domain (ec a) (ec b), Minimizing m C ∧
        EqOn (fun t => ec.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ C : ChartCurve m.domain (ec a) (ec b), Minimizing m C →
        EqOn (fun t => ec.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1) := by
  let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
  dsimp only
  obtain ⟨γ,hab,hpos,hlen,huniq⟩ := h
  change ChartCurve m.domain (ec a) (ec b) at γ
  obtain ⟨P,hP⟩ := PiecewiseCurve.exists_one_piece γ m.g
  have hbdd : BddBelow {l : ℝ | ∃ P : PiecewiseCurve m.domain (ec a) (ec b),
      P.length m.g = l} := by
    refine ⟨0,?_⟩
    rintro _ ⟨P,rfl⟩
    exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => Real.sqrt_nonneg _)
  have he : γ.length m.g = piecewiseLengthDistance m.g m.domain (ec a) (ec b) := by
    apply le_antisymm
    · apply le_csInf (show ({l : ℝ | ∃ P : PiecewiseCurve m.domain (ec a) (ec b),
          P.length m.g = l} : Set ℝ).Nonempty from ⟨_,P,hP⟩)
      rintro _ ⟨P,rfl⟩
      exact hlen P
    · exact csInf_le hbdd ⟨P,hP⟩
  exact ⟨hab, minimizing_short_curve G hO hp hd ec.symm g (a,b) hab γ hpos he,
    fun C hC => huniq C hC.2 (hC.1.trans he.symm)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- Uniform small-trap version in the metric domain. It uses all minimizing
affine chords, not just the selected short chart chords. -/
theorem exists_small_trap_minimizing_endpoint_ranks_and_descent
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) (hI : G 0 = 1)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ S ⊆ coordinateBall ec (0 : X) r,
      let H := shortHull g S
      let Q := closure H
      IsCompact Q ∧ Q ⊆ coordinateBall ec (0 : X) r ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1,
        finrank ℝ (chordLineality Q a) ≤ finrank ℝ (chordLineality Q (g.segment (a,b) t)) ∧
        finrank ℝ (chordLineality Q b) ≤ finrank ℝ (chordLineality Q (g.segment (a,b) t))) ∧
      (∀ x ∈ H, x ∈ frontier Q → x ∉ S →
        0 < finrank ℝ (chordLineality Q x) ∧ finrank ℝ (chordLineality Q x) < finrank ℝ X) ∧
      (∀ n, stage m (ec '' S) n =
        ec '' HullStageDescent.stage (ShortChordOrdinaryTransfer.shortInterp g) S n) ∧
      minimizingHull m (ec '' S) = ec '' H ∧
      closure (minimizingHull m (ec '' S)) = ec '' Q ∧
      IsCompact (closure (minimizingHull m (ec '' S))) ∧
      (∀ x ∈ minimizingHull m (ec '' S), x ∈ frontier (closure (minimizingHull m (ec '' S))) →
        x ∉ ec '' S → 0 < finrank ℝ (chordLineality Q (ec.symm x)) ∧
          finrank ℝ (chordLineality Q (ec.symm x)) < finrank ℝ X) ∧
      (∀ x ∈ minimizingHull m (ec '' S),
        finrank ℝ (chordLineality Q (ec.symm x)) = 1 → x ∈ stage m (ec '' S) 1) := by
  dsimp only
  let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel G) 0 :=
    metricChristoffel_contDiffAt_succ (n := 2) (hp _ h₀) (fun i j => hG i j)
  let mc := coordinateMetricConnection G O hO hp hd
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, metricChristoffel G x u v = metricChristoffel G x v u :=
    (show ∀ᶠ x in 𝓝 (0 : X), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      mc.torsion_free x hx
  obtain ⟨R,hR,hgeo⟩ := exists_small_trap_endpoint_ranks_and_descent ec g hΓ hsym
  have htend : Tendsto (fun ab : Y × Y => (ec.symm ab.1,ec.symm ab.2))
      (𝓝 (0,0)) (𝓝 ((0 : X),0)) := by
    simpa using ((ec.symm.continuous.comp continuous_fst).prodMk
      (ec.symm.continuous.comp continuous_snd)).continuousAt (x := ((0 : Y),0)) |>.tendsto
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (htend.eventually (eventually_minimizing G hO h₀ hp hd hG hI g))
  refine ⟨min R (δ/2),lt_min hR (half_pos hδ),?_⟩
  intro r hr S hS
  obtain ⟨hc,hbound,hranks,hfront,hdes,hseg⟩ := hgeo r (hr.trans (min_le_left _ _)) S hS
  let H := shortHull g S
  let Q := closure H
  have hmin (a : X) (ha : a ∈ Q) (b : X) (hb : b ∈ Q) :
      AmbientMinimizer hO hp hd g a b := by
    have ha' : dist (ec a) (0 : Y) ≤ r := by simpa [coordinateBall,Metric.mem_closedBall] using hbound ha
    have hb' : dist (ec b) (0 : Y) ≤ r := by simpa [coordinateBall,Metric.mem_closedBall] using hbound hb
    have hab : (ec a,ec b) ∈ ball ((0 : Y),0) δ := by
      change max (dist (ec a) 0) (dist (ec b) 0) < δ
      exact (max_le ha' hb').trans_lt ((hr.trans (min_le_right _ _)).trans_lt (half_lt_self hδ))
    simpa using hball hab
  have hagree (a : X) (ha : a ∈ Q) (b : X) (hb : b ∈ Q) :=
    agreement_of_ambientMinimizer G hO hp hd g (hmin a ha b hb)
  have hStage (n : ℕ) : stage m (ec '' S) n =
      ec '' HullStageDescent.stage (ShortChordOrdinaryTransfer.shortInterp g) S n :=
    minimizing_stages_eq_short_stages m ec.symm.toHomeomorph g S hagree n
  have hHull : minimizingHull m (ec '' S) = ec '' H := by
    change (⋃ n, stage m (ec '' S) n) = ec '' ⋃ n,
      HullStageDescent.stage (ShortChordOrdinaryTransfer.shortInterp g) S n
    simp only [hStage,image_iUnion]
  have hcl : closure (minimizingHull m (ec '' S)) = ec '' Q := by
    rw [hHull]
    exact (ec.toHomeomorph.image_closure H).symm
  refine ⟨hc,hbound,hranks,hfront,hStage,hHull,hcl,?_,?_,?_⟩
  · rw [hcl]
    exact hc.image ec.continuous
  · intro x hx hf hxS
    rw [hHull] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hyf : y ∈ frontier Q := by
      have hh : ec.toHomeomorph y ∈ frontier (ec.toHomeomorph '' Q) := by
        change ec y ∈ frontier (ec '' Q)
        rwa [hcl] at hf
      rw [← ec.toHomeomorph.image_frontier] at hh
      obtain ⟨z,hz,he⟩ := hh
      have hzy : z = y := ec.injective he
      simpa only [hzy] using hz
    have hyS : y ∉ S := fun h => hxS ⟨y,h,rfl⟩
    simpa using hfront y hy hyf hyS
  · intro x hx hrank
    rw [hHull] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hrank' : finrank ℝ (chordLineality Q y) = 1 := by simpa using hrank
    obtain ⟨a,ha,b,hb,t,ht,he⟩ := hdes y hy hrank'
    have haQ : a ∈ Q := subset_closure (subset_shortHull g S ha)
    have hbQ : b ∈ Q := subset_closure (subset_shortHull g S hb)
    obtain ⟨_,⟨C,hC,hpos⟩,_⟩ := hagree a haQ b hbQ
    exact Or.inr ⟨ec a,⟨a,ha,rfl⟩,ec b,⟨b,hb,rfl⟩,C,hC,t,ht,by
      rw [← he]
      exact (ec.apply_symm_apply _).symm.trans (congrArg ec (hpos ht))⟩

#print axioms agreement_of_ambientMinimizer
#print axioms exists_small_trap_minimizing_endpoint_ranks_and_descent

end KKM.EinsteinRankOneOrdinary
