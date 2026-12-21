import EinsteinRadialHull
import MinimizingStageTransfer

open Set Filter
open scoped Topology BigOperators
open KKM.CoordinateMetricJet KKM.CoordinateRicci KKM.ShortGeodesicChart
open KKM.CurvedNormalChart KKM.GaussLemma KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.ShortRadialTriangle KKM.HullInterpolation KKM.EinsteinRepeatedMinimizingHull KKM.ShortChordOrdinaryTransfer
open KKM.EinsteinRadialHull KKM.MinimizingStageTransfer

namespace KKM.RadialContainment

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Coords ι

/-- Pairwise minimizing data, including the diagonal, puts the entire closed
    short hull in the comparison domain. -/
theorem radial_closure_subset {G : X → Matrix ι ι ℝ} {O : Set X}
    {hO : IsOpen O} {hpos : ∀ x ∈ O, (G x).PosDef}
    {hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (S : Set X)
    (hmin : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      AmbientMinimizer hO hpos hreg g a b) : closure (shortHull g S) ⊆ O := by
  intro a ha
  obtain ⟨γ, _, _, _, _⟩ := hmin a ha a ha
  have hx : ec a ∈ (euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm).domain := by
    rw [← γ.start]
    exact γ.mem ⟨le_rfl, zero_le_one⟩
  change ec.symm (ec a) ∈ O at hx
  simpa using hx

/-- The same minimizing data give ordinary stages and closure containment
    in the domain of the actual length comparison. -/
theorem stages_and_closure {G : X → Matrix ι ι ℝ} {O : Set X}
    {hO : IsOpen O} {hpos : ∀ x ∈ O, (G x).PosDef}
    {hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (S : Set X)
    (hmin : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      AmbientMinimizer hO hpos hreg g a b) :
    let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
    (∀ n, stage m (ec '' S) n = ec '' HullStageDescent.stage (shortInterp g) S n) ∧
      closure (minimizingHull m (ec '' S)) ⊆ m.domain := by
  let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
  let Q := closure (shortHull g S)
  have hagree (a : X) (ha : a ∈ Q) (b : X) (hb : b ∈ Q) :
      (a,b) ∈ g.segmentDomain ∧
      (∃ C : ChartCurve m.domain (ec a) (ec b),
        Minimizing m C ∧ EqOn (fun t => ec.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ C : ChartCurve m.domain (ec a) (ec b), Minimizing m C →
        EqOn (fun t => ec.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1) := by
    obtain ⟨γ,hab,hposγ,hlen,huniq⟩ := hmin a ha b hb
    change ChartCurve m.domain (ec a) (ec b) at γ
    obtain ⟨P,hP⟩ := PiecewiseCurve.exists_one_piece γ m.g
    have hbdd : BddBelow {l : ℝ | ∃ P : PiecewiseCurve m.domain (ec a) (ec b), P.length m.g = l} := by
      refine ⟨0,?_⟩
      rintro _ ⟨P,rfl⟩
      exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
        (fun _ _ => Real.sqrt_nonneg _)
    have hd : γ.length m.g = piecewiseLengthDistance m.g m.domain (ec a) (ec b) := by
      apply le_antisymm
      · apply le_csInf (show ({l : ℝ | ∃ P : PiecewiseCurve m.domain (ec a) (ec b),
            P.length m.g = l} : Set ℝ).Nonempty from ⟨_,P,hP⟩)
        rintro _ ⟨P,rfl⟩
        exact hlen P
      · exact csInf_le hbdd ⟨P,hP⟩
    exact ⟨hab,minimizing_short_curve G hO hpos hreg ec.symm g (a,b) hab γ hposγ hd,
      fun C hC => huniq C hC.2 (hC.1.trans hd.symm)⟩
  have hStage (n : ℕ) : stage m (ec '' S) n = ec '' HullStageDescent.stage (shortInterp g) S n :=
    minimizing_stages_eq_short_stages m ec.symm.toHomeomorph g S hagree n
  have hHull : minimizingHull m (ec '' S) = ec '' shortHull g S := by
    change (⋃ n, stage m (ec '' S) n) = ec '' ⋃ n, HullStageDescent.stage (shortInterp g) S n
    simp only [hStage,image_iUnion]
  refine ⟨hStage, ?_⟩
  have hHull : minimizingHull m (ec '' S) = ec '' shortHull g S := by
    change (⋃ n, stage m (ec '' S) n) = ec '' ⋃ n, HullStageDescent.stage (shortInterp g) S n
    simp only [hStage, image_iUnion]
  have hcl : closure (ec '' shortHull g S) = ec '' Q := (ec.toHomeomorph.image_closure _).symm
  change closure (minimizingHull m (ec '' S)) ⊆ m.domain
  rw [hHull, hcl]
  rintro _ ⟨a, ha, rfl⟩
  change ec.symm (ec a) ∈ O
  simpa using (radial_closure_subset g S hmin ha)

/-- Extract the same radial witness with its ordinary stages and domain
    containment. No change to the original predicate is needed. -/
theorem radial_stages_and_domain {G : X → Matrix ι ι ℝ} {O : Set X} {v w : X}
    (h : HasNonclosedRadialHullsIn G O v w) :
    ∃ (hO : IsOpen O) (_ : (0 : X) ∈ O)
      (hpos : ∀ x ∈ O, (G x).PosDef)
      (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
      (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
        let S := radialTriangle g r v w
        (∀ k, stage m (ec '' S) k = ec '' HullStageDescent.stage (shortInterp g) S k) ∧
          closure (minimizingHull m (ec '' S)) ⊆ m.domain := by
  obtain ⟨hO, h0, hp, hd, g, hh⟩ := h
  refine ⟨hO, h0, hp, hd, g, ?_⟩
  filter_upwards [hh] with r hr
  exact stages_and_closure g (radialTriangle g r v w) hr.2.2.2.1

/-- Transport the radial witness to a compatible coordinate image on the
    comparison domain. The chart source is precisely that domain. -/
theorem radial_compatible_image {G : X → Matrix ι ι ℝ} {O : Set X}
    (hO : IsOpen O) (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (S : Set X)
    (hmin : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      AmbientMinimizer hO hpos hreg g a b)
    (hc : IsCompact (closure (shortHull g S)))
    (hI : (interior (closure (shortHull g S))).Nonempty)
    {z : X} (hz : z ∈ closure (shortHull g S) \ shortHull g S)
    (n : MetricConnection (EuclideanSpace ℝ ι))
    (Q : PartialHomeomorph (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (hsource : Q.source = (euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm).domain)
    (htarget : Q.target = n.domain)
    (hq : ContDiffOn ℝ 2 (Q : EuclideanSpace ℝ ι → _) Q.source)
    (hq' : ContDiffOn ℝ 2 (Q.symm : EuclideanSpace ℝ ι → _) Q.target)
    (hp : ∀ x ∈ n.domain, ∀ v ≠ 0, 0 < n.g x v v)
    (hg : ∀ x ∈ Q.source, ∀ v w,
      (euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm).g x v w =
        n.g (Q x) (fderiv ℝ (Q : EuclideanSpace ℝ ι → _) x v)
          (fderiv ℝ (Q : EuclideanSpace ℝ ι → _) x w)) :
    let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
    let H := minimizingHull n (Q '' (ec '' S))
    (∀ k, Q '' stage m (ec '' S) k = stage n (Q '' (ec '' S)) k) ∧
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧
      Q (ec z) ∈ closure H \ H := by
  let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
  have hs := stages_and_closure g S hmin
  have hStage := hs.1
  have hclm := hs.2
  have hHull : minimizingHull m (ec '' S) = ec '' shortHull g S := by
    change (⋃ k, stage m (ec '' S) k) = ec '' ⋃ k, HullStageDescent.stage (shortInterp g) S k
    simp only [show ∀ k, stage m (ec '' S) k =
      ec '' HullStageDescent.stage (shortInterp g) S k from hStage, image_iUnion]
  have hcl : closure (minimizingHull m (ec '' S)) = ec '' closure (shortHull g S) := by
    rw [hHull]
    exact (ec.toHomeomorph.image_closure _).symm
  have hU : IsOpen m.domain := hsource ▸ Q.open_source
  have hV : IsOpen n.domain := htarget ▸ Q.open_target
  have hm : MapsTo (Q : EuclideanSpace ℝ ι → _) m.domain n.domain := by
    rw [← hsource, ← htarget]
    exact fun _ hx => Q.map_source hx
  have hm' : MapsTo (Q.symm : EuclideanSpace ℝ ι → _) n.domain m.domain := by
    rw [← hsource, ← htarget]
    exact fun _ hx => Q.map_target hx
  have hi : ∀ x ∈ m.domain, Q.symm (Q x) = x := fun x hx => Q.left_inv (hsource.symm ▸ hx)
  have hi' : ∀ x ∈ n.domain, Q (Q.symm x) = x := fun x hx => Q.right_inv (htarget.symm ▸ hx)
  have hg' : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (Q x) (fderiv ℝ (Q : EuclideanSpace ℝ ι → _) x v)
        (fderiv ℝ (Q : EuclideanSpace ℝ ι → _) x w) := by
    intro x hx
    exact hg x (hsource.symm ▸ hx)
  have hp0 : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v := by
    intro x hx v hv
    change ec.symm x ∈ O at hx
    change 0 < metricPairing G (ec.symm x) (ec.symm v) (ec.symm v)
    have hv' : ec.symm v ≠ 0 := fun h => hv (ec.symm.injective (by simpa using h))
    simpa only [metricPairing_eq_dotProduct, star_trivial] using (hpos _ hx).2 _ hv'
  have hS : ec '' S ⊆ m.domain := by
    rintro _ ⟨x, hx, rfl⟩
    apply hclm
    rw [hcl]
    exact ⟨x, subset_closure (subset_shortHull g S hx), rfl⟩
  have hQc : closure (minimizingHull m (ec '' S)) ⊆ Q.source :=
    hsource.symm ▸ hclm
  have hc' : IsCompact (closure (minimizingHull m (ec '' S))) := by
    rw [hcl]
    exact hc.image ec.continuous
  have he := hull_of_metric m n hU hV Q Q.symm
    (by rw [← hsource]; exact hq) (by rw [← htarget]; exact hq')
    hm hm' hi hi' hp0 hp hg' hS
  have hce : closure (minimizingHull n (Q '' (ec '' S))) =
      Q '' closure (minimizingHull m (ec '' S)) := by
    rw [← he]
    exact closure_image_chart Q hc' hQc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact stages_of_metric m n hU hV Q Q.symm
      (by rw [← hsource]; exact hq) (by rw [← htarget]; exact hq')
      hm hm' hi hi' hp0 hp hg' hS k
  · change IsCompact (closure (minimizingHull n (Q '' (ec '' S))))
    rw [hce]
    exact hc'.image_of_continuousOn (Q.continuousOn.mono hQc)
  · change (interior (closure (minimizingHull n (Q '' (ec '' S))))).Nonempty
    rw [← he, interior_closure_image_chart Q hc' hQc, hcl]
    have hi0 : (interior (ec '' closure (shortHull g S))).Nonempty := by
      have he : ec '' interior (closure (shortHull g S)) =
          interior (ec '' closure (shortHull g S)) :=
        ec.toHomeomorph.image_interior _
      rw [← he]
      exact hI.image _
    exact hi0.image _
  · change Q (ec z) ∈ closure (minimizingHull n (Q '' (ec '' S))) \ _
    rw [hce, ← he]
    refine ⟨⟨ec z, ?_, rfl⟩, ?_⟩
    · rw [hcl]
      exact ⟨z, hz.1, rfl⟩
    · rintro ⟨x, hx, heq⟩
      have hx' : x ∈ Q.source := hQc (subset_closure hx)
      have hz' : ec z ∈ Q.source := hQc (by rw [hcl]; exact ⟨z, hz.1, rfl⟩)
      have heq' : x = ec z := Q.injOn hx' hz' heq
      rw [heq', hHull] at hx
      obtain ⟨y, hy, hy'⟩ := hx
      exact hz.2 (ec.injective hy' ▸ hy)

end KKM.RadialContainment
