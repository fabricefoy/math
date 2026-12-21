import EinsteinFourHullDensity
import EinsteinRepeatedMinimizingHull

/-! The short chart stages agree with the minimizing stages in the
common domain of a four-dimensional Einstein approximant. -/

open Set Filter Metric
open scoped Topology InnerProductSpace unitInterval Matrix
open KKM.EinsteinFourJetCoordinates KKM.EinsteinFourHullDensity
open KKM.EinsteinRadialHull (ec AmbientMinimizer eventually_minimizing)
open KKM.EinsteinHullNonclosed (Noncollinear)
open KKM.EinsteinRepeatedMinimizingHull
open KKM.GaussLemma KKM.CurvedNormalChart KKM.ShortGeodesicChart
open KKM.HullInterpolation KKM.ShortHullTrapping KKM.NormalChartLength
open KKM.AmbientChartDistance KKM.CoordinateMetricJet KKM.CoordinateRicci

namespace KKM.EinsteinFourOrdinaryHull

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

local notation "J" => KKM.EinsteinFourJetCoordinates.I
local notation "X" => Coords J
local notation "E" => EuclideanSpace ℝ J
local notation "e" => (ec (ι := J))

noncomputable abbrev connection (G : X → Mat J) (O : Set X) (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) :=
  euclideanCoordinateConnectionIn G O ho hp hd (ec (ι := J)).symm

private theorem transported_gamma (G : X → Mat J) (O : Set X) (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (x u v : X) :
    (connection G O ho hp hd).Γ (e x) (e u) (e v) = e (metricChristoffel G x u v) := by
  rfl

private theorem transportedSegmentCurve_affine
    (G : X → Mat J) {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (ab : X × X) (hab : ab ∈ g.segmentDomain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => e ((g.path (g.endpointChart.symm ab) s).2))
        (-(connection G O ho hp hd).Γ (e (g.segment ab t))
          (e ((g.path (g.endpointChart.symm ab) t).2))
          (e ((g.path (g.endpointChart.symm ab) t).2))) (Icc 0 1) t := by
  intro t ht
  let z := g.endpointChart.symm ab
  have hvel := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
    (g.follows z hab.1.2 t ht)
  change HasDerivWithinAt (fun s => (g.path z s).2)
    (christoffelAcceleration (metricChristoffel G) (g.path z t)) (Icc 0 1) t at hvel
  have h := ((e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hvel)
  have hconn := transported_gamma G O ho hp hd (g.path z t).1 (g.path z t).2 (g.path z t).2
  have hacc : e (christoffelAcceleration (metricChristoffel G) (g.path z t)) =
      -(connection G O ho hp hd).Γ (e ((g.path z t).1))
        (e ((g.path z t).2)) (e ((g.path z t).2)) := by
    simp [christoffelAcceleration, hconn]
  have h' := h.congr_deriv hacc
  simpa only [z, ShortExponential.segment] using h'

private noncomputable def transportedSegmentCurve
    (G : X → Mat J) {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (ab : X × X) (hab : ab ∈ g.segmentDomain)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, e (g.segment ab t) ∈ (connection G O ho hp hd).domain) :
    ChartCurve (connection G O ho hp hd).domain (e ab.1) (e ab.2) := by
  let z := g.endpointChart.symm ab
  have hpath : ContinuousOn (fun t => g.path z t) (Icc (0 : ℝ) 1) :=
    g.continuous_path.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hab.1.2, ht⟩)
  refine ⟨fun t => e (g.segment ab t), fun t => e ((g.path z t).2), ?_, ?_, hstay, ?_, ?_⟩
  · exact congrArg e (g.segment_zero hab)
  · exact congrArg e (g.segment_one hab)
  · intro t ht
    have hpos := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
      (g.follows z hab.1.2 t ht)
    change HasDerivWithinAt (fun s => (g.path z s).1) ((g.path z t).2) (Icc 0 1) t at hpos
    exact (e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hpos
  · exact (e).continuous.comp_continuousOn (continuous_snd.comp_continuousOn hpath)

private theorem curve_length_eq {U : Set E} {a b : E}
    (m : MetricConnection E) (γ δ : ChartCurve U a b)
    (heq : EqOn γ.pos δ.pos (Icc (0 : ℝ) 1)) : γ.length m.g = δ.length m.g := by
  unfold ChartCurve.length
  apply intervalIntegral.integral_congr
  intro t ht
  have htI : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hdiff := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) t htI
  have hvel : γ.vel t = δ.vel t :=
    ((γ.deriv t htI).derivWithin hdiff).symm.trans
      ((derivWithin_congr heq (heq htI)).trans ((δ.deriv t htI).derivWithin hdiff))
  change Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t)) =
    Real.sqrt (m.g (δ.pos t) (δ.vel t) (δ.vel t))
  rw [heq htI, hvel]

/-- Recover the affine geodesic on the short segment and compare with all
piecewise smooth competitors in the entire positive metric domain. -/
theorem ambient_agreement {G : X → Mat J} {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    {a b : X} (h : AmbientMinimizer ho hp hd g a b) :
    (a,b) ∈ g.segmentDomain ∧
      (∃ γ : ChartCurve (connection G O ho hp hd).domain (e a) (e b),
        Minimizing (connection G O ho hp hd) γ ∧
        EqOn (fun t => (e).symm (γ.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ γ : ChartCurve (connection G O ho hp hd).domain (e a) (e b),
        Minimizing (connection G O ho hp hd) γ →
        EqOn (fun t => (e).symm (γ.pos t)) (g.segment (a,b)) (Icc 0 1) := by
  let m := connection G O ho hp hd
  obtain ⟨γ,hab,hpos,hlen,huniq⟩ := h
  change ChartCurve m.domain ((e) a) ((e) b) at γ
  have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (e) (g.segment (a,b) t) ∈ m.domain := by
    rw [← congrArg (e) (hpos ht)]
    exact γ.mem ht
  let W := transportedSegmentCurve G ho hp hd g (a,b) hab hstay
  have hWpos : EqOn W.pos γ.pos (Icc (0 : ℝ) 1) := by
    intro t ht
    change (e) (g.segment (a,b) t) = γ.pos t
    simpa using (congrArg (e) (hpos ht)).symm
  have hWlen := curve_length_eq m W γ hWpos
  obtain ⟨P,hP⟩ := PiecewiseCurve.exists_one_piece γ m.g
  have hbdd : BddBelow {l : ℝ | ∃ Q : PiecewiseCurve m.domain ((e) a) ((e) b), Q.length m.g = l} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q,rfl⟩
    exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => Real.sqrt_nonneg _)
  have hγdist : γ.length m.g = piecewiseLengthDistance m.g m.domain ((e) a) ((e) b) := by
    apply le_antisymm
    · apply le_csInf (show ({l : ℝ | ∃ Q : PiecewiseCurve m.domain ((e) a) ((e) b),
          Q.length m.g = l} : Set ℝ).Nonempty from ⟨_, P, hP⟩)
      rintro _ ⟨Q,rfl⟩
      exact hlen Q
    · exact csInf_le hbdd ⟨P,hP⟩
  have hWaff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
      (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t :=
    transportedSegmentCurve_affine G ho hp hd g (a,b) hab
  have hWmin : Minimizing m W := ⟨hWlen.trans hγdist, hWaff⟩
  refine ⟨hab, ⟨W, hWmin, ?_⟩, ?_⟩
  · intro t ht
    change (e).symm ((e) (g.segment (a,b) t)) = _
    exact (e).symm_apply_apply _
  · intro Z hZ t ht
    exact huniq Z hZ.2 (hZ.1.trans hγdist.symm) ht

/-- The finite stages of the short chart hull, including the generators. -/
noncomputable def shortStage {A : X × X → X} (g : ShortExponential A 0)
    (S : Set X) (n : ℕ) : Set X := by
  classical
  exact HullStageDescent.stage
    (fun a b t => if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) S n

private theorem shortStage_subset {A : X × X → X} (g : ShortExponential A 0)
    (S : Set X) (n : ℕ) : shortStage g S n ⊆ shortHull g S := by
  classical
  exact subset_iUnion (shortStage g S) n

/-- Equality at every stage, for arbitrary generators in a common comparison
neighborhood. No uniqueness or minimizing condition is imposed on the hull. -/
theorem stage_eq {G : X → Mat J} {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (S : Set X)
    (hmin : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      AmbientMinimizer ho hp hd g a b) (n : ℕ) :
    stage (connection G O ho hp hd) ((e) '' S) n = (e) '' shortStage g S n := by
  classical
  let m := connection G O ho hp hd
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Set.ext
    intro x
    constructor
    · intro hx
      rcases hx with hx | ⟨a,ha,b,hb,γ,hγ,t,ht,rfl⟩
      · obtain ⟨z,hz,rfl⟩ := ih ▸ hx
        exact ⟨z, Or.inl hz, rfl⟩
      · obtain ⟨a',ha',rfl⟩ := ih ▸ ha
        obtain ⟨b',hb',rfl⟩ := ih ▸ hb
        obtain ⟨hab,_,huniq⟩ := ambient_agreement ho hp hd g
          (hmin a' (subset_closure (shortStage_subset g S n ha'))
            b' (subset_closure (shortStage_subset g S n hb')))
        refine ⟨g.segment (a',b') t, Or.inr ⟨a',ha',b',hb',⟨t,ht⟩,?_⟩, ?_⟩
        · change (if (a',b') ∈ g.segmentDomain then _ else _) = _
          rw [if_pos hab]
        · simpa using (congrArg (e) (huniq γ hγ ht)).symm
    · rintro ⟨z,hz,rfl⟩
      rcases hz with hz | ⟨a,ha,b,hb,t,ht⟩
      · exact Or.inl (ih.symm ▸ (show (e) z ∈ (e) '' shortStage g S n from ⟨z,hz,rfl⟩))
      · obtain ⟨hab,⟨γ,hγ,hpos⟩,_⟩ := ambient_agreement ho hp hd g
          (hmin a (subset_closure (shortStage_subset g S n ha))
            b (subset_closure (shortStage_subset g S n hb)))
        have ha' : (e) a ∈ stage m ((e) '' S) n := ih.symm ▸ ⟨a,ha,rfl⟩
        have hb' : (e) b ∈ stage m ((e) '' S) n := ih.symm ▸ ⟨b,hb,rfl⟩
        apply Or.inr
        refine ⟨(e) a,ha',(e) b,hb',γ,hγ,t,t.property,?_⟩
        have ht' : (if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) = z := ht
        rw [if_pos hab] at ht'
        simpa [ht'] using congrArg (e) (hpos t.property)

/-- The ordinary hull in the full Euclidean metric domain is the image of
the short hull; the assertion holds also for infinite generator sets. -/
theorem hull_eq {G : X → Mat J} {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (S : Set X)
    (hmin : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      AmbientMinimizer ho hp hd g a b) :
    minimizingHull (connection G O ho hp hd) ((e) '' S) = (e) '' shortHull g S := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rw [stage_eq ho hp hd g S hmin n] at hn
    obtain ⟨y,hy,rfl⟩ := hn
    exact ⟨y,shortStage_subset g S n hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨n,(stage_eq ho hp hd g S hmin n).symm ▸ ⟨y,hn,rfl⟩⟩

/-- Intrinsic noncollinearity in the full metric domain: no single
minimizing geodesic between two generators contains all the generators. -/
def OrdinaryNoncollinear (m : MetricConnection E) (S : Set E) : Prop :=
  S.Nonempty ∧ ¬ ∃ a ∈ S, ∃ b ∈ S,
    ∃ γ : ChartCurve m.domain a b, Minimizing m γ ∧
      ∀ x ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, γ.pos t = x

/-- The first stage is precisely the union of generator segments if all
generator pairs are in the short chart. -/
theorem shortStage_one {A : X × X → X} (g : ShortExponential A 0)
    (S : Set X) (h : ∀ a ∈ S, ∀ b ∈ S, (a,b) ∈ g.segmentDomain) :
    shortStage g S 1 = KKM.EinsteinRankOneDescent.generatorSegments g S := by
  classical
  apply Set.ext
  intro x
  constructor
  · rintro (hx | ⟨a,ha,b,hb,t,ht⟩)
    · exact ⟨x,hx,x,hx,0,by norm_num,g.segment_zero (h x hx x hx)⟩
    · exact ⟨a,ha,b,hb,t,t.property,by
        change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) = x at ht
        simpa only [if_pos (h a ha b hb)] using ht⟩
  · rintro ⟨a,ha,b,hb,t,ht,heq⟩
    exact Or.inr ⟨a,ha,b,hb,⟨t,ht⟩,by
      change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) = x
      simpa only [if_pos (h a ha b hb)] using heq⟩

/-- Collinearity is tested on a single actual minimizing geodesic, not on
separately chosen minimizers for different generators. -/
theorem ordinaryNoncollinear_iff {G : X → Mat J} {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (S : Set X) (h : ∀ a ∈ S, ∀ b ∈ S, AmbientMinimizer ho hp hd g a b) :
    OrdinaryNoncollinear (connection G O ho hp hd) ((e) '' S) ↔ Noncollinear g S := by
  classical
  have hcol :
      (∃ a ∈ (e) '' S, ∃ b ∈ (e) '' S,
        ∃ γ : ChartCurve (connection G O ho hp hd).domain a b,
          Minimizing (connection G O ho hp hd) γ ∧
            ∀ x ∈ (e) '' S, ∃ t ∈ Icc (0 : ℝ) 1, γ.pos t = x) ↔
      ∃ a ∈ S, ∃ b ∈ S, S ⊆ g.segment (a,b) '' Icc (0 : ℝ) 1 := by
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,γ,hγ,hall⟩
      obtain ⟨_,_,hu⟩ := ambient_agreement ho hp hd g (h a ha b hb)
      refine ⟨a,ha,b,hb,?_⟩
      intro x hx
      obtain ⟨t,ht,he⟩ := hall ((e) x) ⟨x,hx,rfl⟩
      exact ⟨t,ht, (hu γ hγ ht).symm.trans (by simpa using congrArg (e).symm he)⟩
    · rintro ⟨a,ha,b,hb,hall⟩
      obtain ⟨_,⟨γ,hγ,heq⟩,_⟩ := ambient_agreement ho hp hd g (h a ha b hb)
      refine ⟨(e) a,⟨a,ha,rfl⟩,(e) b,⟨b,hb,rfl⟩,γ,hγ,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht,he⟩ := hall hx
      refine ⟨t,ht,?_⟩
      exact (e).symm.injective ((heq ht).trans he |>.trans ((e).symm_apply_apply x).symm)
  change ((e) '' S).Nonempty ∧ _ ↔ S.Nonempty ∧ _
  rw [hcol]
  exact and_congr ((image_nonempty).trans Iff.rfl) Iff.rfl

/-- All ordinary hull assertions, including the finite-stage identity and
the actual first minimizing stage. -/
def OrdinaryConclusion (G : X → Mat J) (O : Set X) (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (S : Set X) : Prop :=
  let m := connection G O ho hp hd
  let H := minimizingHull m ((e) '' S)
  let Q := closure H
  (∀ n, stage m ((e) '' S) n = (e) '' shortStage g S n) ∧
  stage m ((e) '' S) 1 = (e) '' KKM.EinsteinRankOneDescent.generatorSegments g S ∧
  H = (e) '' shortHull g S ∧
  Q = (e) '' closure (shortHull g S) ∧
  Q ⊆ m.domain ∧ IsCompact Q ∧ (interior Q).Nonempty ∧ dimH Q = 4 ∧
  H = interior Q ∪ stage m ((e) '' S) 1 ∧
  (∃ x ∈ frontier Q, x ∉ stage m ((e) '' S) 1 ∧ x ∉ H) ∧
  ¬ IsClosed H ∧
  ∀ a ∈ Q, ∀ b ∈ Q,
    ∃ γ : ChartCurve m.domain a b, Minimizing m γ ∧
      ∀ W : ChartCurve m.domain a b, Minimizing m W →
        EqOn W.pos γ.pos (Icc 0 1)

/-- The conclusion in the actual metric domain, with a radius uniform over
finite configurations for this metric. -/
def HasOrdinaryNonclosedFiniteHulls (G : X → Mat J) (O : Set X) : Prop :=
  ∃ (ho : IsOpen O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (R : ℝ), 0 < R ∧ coordinateBall e (0 : X) R ⊆ O ∧
    (∀ a ∈ coordinateBall e (0 : X) R, ∀ b ∈ coordinateBall e (0 : X) R,
      AmbientMinimizer ho hp hd g a b) ∧
    ∀ r ≤ R, ∀ S ⊆ coordinateBall e (0 : X) r, S.Finite →
      OrdinaryNoncollinear (connection G O ho hp hd) ((e) '' S) →
      OrdinaryConclusion G O ho hp hd g S

private theorem conclusion_of_short {G : X → Mat J} {O : Set X} (ho : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) (0 : X))
    (S : Set X)
    (hQO : closure (shortHull g S) ⊆ O)
    (hQc : IsCompact (closure (shortHull g S)))
    (hQi : (interior (closure (shortHull g S))).Nonempty)
    (hEq : shortHull g S = interior (closure (shortHull g S)) ∪
      KKM.EinsteinRankOneDescent.generatorSegments g S)
    (hmiss : ∃ x ∈ frontier (closure (shortHull g S)),
      x ∉ KKM.EinsteinRankOneDescent.generatorSegments g S ∧ x ∉ shortHull g S)
    (hmin : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      AmbientMinimizer ho hp hd g a b) :
    OrdinaryConclusion G O ho hp hd g S := by
  classical
  let m := connection G O ho hp hd
  let H := minimizingHull m ((e) '' S)
  let Q := closure H
  let h := (e).toHomeomorph
  have hH : H = (e) '' shortHull g S := hull_eq ho hp hd g S hmin
  have hQ : Q = (e) '' closure (shortHull g S) := by
    change closure H = _
    rw [hH]
    exact (h.image_closure _).symm
  have hi : interior Q = (e) '' interior (closure (shortHull g S)) := by
    rw [hQ]
    exact (h.image_interior _).symm
  have hf : frontier Q = (e) '' frontier (closure (shortHull g S)) := by
    rw [hQ]
    exact (h.image_frontier _).symm
  change (∀ n, stage m ((e) '' S) n = (e) '' shortStage g S n) ∧
    stage m ((e) '' S) 1 = (e) '' KKM.EinsteinRankOneDescent.generatorSegments g S ∧
    H = _ ∧ Q = _ ∧ _
  have hS (a : X) (ha : a ∈ S) (b : X) (hb : b ∈ S) : (a,b) ∈ g.segmentDomain :=
    (hmin a (subset_closure (subset_shortHull g S ha))
      b (subset_closure (subset_shortHull g S hb))).choose_spec.1
  have h1 : stage m ((e) '' S) 1 =
      (e) '' KKM.EinsteinRankOneDescent.generatorSegments g S :=
    (stage_eq ho hp hd g S hmin 1).trans (congrArg (fun z : Set X => (e) '' z) (shortStage_one g S hS))
  refine ⟨stage_eq ho hp hd g S hmin, h1, hH, hQ, ?_⟩
  have hQdom : Q ⊆ m.domain := by
    rw [hQ]
    rintro _ ⟨x,hx,rfl⟩
    change (e).symm ((e) x) ∈ O
    simpa using hQO hx
  have hQcomp : IsCompact Q := hQ ▸ hQc.image (e).continuous
  have hQint : (interior Q).Nonempty := by
    rw [hi]
    exact hQi.image _
  have hdim : dimH Q = 4 := by
    rw [Real.dimH_of_nonempty_interior hQint]
    simp
  have hHi : H = interior Q ∪ stage m ((e) '' S) 1 := by
    rw [h1, hH,hi, ← image_union, ← hEq]
  have hM : ∃ x ∈ frontier Q, x ∉ stage m ((e) '' S) 1 ∧ x ∉ H := by
    obtain ⟨x,hx,hxs,hxh⟩ := hmiss
    refine ⟨(e) x, hf.symm ▸ ⟨x,hx,rfl⟩, ?_, ?_⟩
    · rw [h1]
      rintro ⟨y,hy,he⟩
      exact hxs ((e).injective he ▸ hy)
    · rw [hH]
      rintro ⟨y,hy,he⟩
      exact hxh ((e).injective he ▸ hy)
  have hn : ¬ IsClosed H := by
    intro hc
    obtain ⟨x,hx,_,hxh⟩ := hM
    have hxQ : x ∈ Q := by
      simpa only [show closure Q = Q from closure_closure] using frontier_subset_closure hx
    exact hxh (by simpa only [hc.closure_eq] using (show x ∈ closure H from hxQ))
  have hpair : ∀ a ∈ Q, ∀ b ∈ Q, ∃ γ : ChartCurve m.domain a b, Minimizing m γ ∧
      ∀ W : ChartCurve m.domain a b, Minimizing m W → EqOn W.pos γ.pos (Icc 0 1) := by
    rw [hQ]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    obtain ⟨_,⟨γ,hγ,hpos⟩,huniq⟩ := ambient_agreement ho hp hd g (hmin a ha b hb)
    refine ⟨γ,hγ,fun W hW t ht => ?_⟩
    exact (e).symm.injective ((huniq W hW ht).trans (hpos ht).symm)
  exact ⟨hQdom,hQcomp,hQint,hdim,hHi,hM,hn,hpair⟩

/-- Transfer the density witness to minimizing hulls. The normalization and
third derivatives provide one comparison radius for all endpoint pairs,
without assuming noncollinearity. -/
theorem hasOrdinaryNonclosedFiniteHulls_of_hasNonclosedFiniteHulls
    {G : X → Mat J} {O : Set X} (h : HasNonclosedFiniteHulls G O)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) (hI : G 0 = 1) :
    HasOrdinaryNonclosedFiniteHulls G O := by
  classical
  obtain ⟨ho,hp,hd,g,R₀,hR₀,hRO,hprop⟩ := h
  have h0 : (0 : X) ∈ O := hRO (by
    change (e) (0 : X) ∈ closedBall ((e) (0 : X)) R₀
    exact mem_closedBall_self hR₀.le)
  have hmin := eventually_minimizing G ho h0 hp hd hG hI g
  have hc : Tendsto (fun ab : E × E => ((e).symm ab.1,(e).symm ab.2))
      (𝓝 ((e) (0 : X),(e) (0 : X))) (𝓝 ((0 : X),(0 : X))) := by
    have hcont : ContinuousAt (fun ab : E × E => ((e).symm ab.1,(e).symm ab.2))
        ((e) (0 : X),(e) (0 : X)) :=
      (((e).symm.continuous.comp continuous_fst).prodMk
        ((e).symm.continuous.comp continuous_snd)).continuousAt
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcont.tendsto
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hc.eventually hmin)
  have hpair (a : X) (ha : a ∈ coordinateBall (e) (0 : X) (δ/2))
      (b : X) (hb : b ∈ coordinateBall (e) (0 : X) (δ/2)) :
      AmbientMinimizer ho hp hd g a b := by
    have hh : ((e) a,(e) b) ∈ ball ((e) (0 : X),(e) (0 : X)) δ := by
      change max (dist ((e) a) ((e) (0 : X))) (dist ((e) b) ((e) (0 : X))) < δ
      exact max_lt (ha.trans_lt (by linarith)) (hb.trans_lt (by linarith))
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hδsub hh
  have hΓ := metricChristoffel_contDiffAt_succ (n := 2) (hp 0 h0)
    (fun i j => (hG i j).of_le (by decide))
  obtain ⟨R₁,hR₁,htrap⟩ := exists_coordinateBalls_trapping (e) g hΓ.continuousAt
  let R := min (min R₀ (δ/2)) R₁
  have hR : 0 < R := lt_min (lt_min hR₀ (by linarith)) hR₁
  have hR₀' : R ≤ R₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hRδ : R ≤ δ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hR₁' : R ≤ R₁ := min_le_right _ _
  refine ⟨ho,hp,hd,g,R,hR,?_,?_,?_⟩
  · exact fun x hx => hRO (show x ∈ coordinateBall (e) (0 : X) R₀ from
      closedBall_subset_closedBall hR₀' hx)
  · exact fun a ha b hb => hpair a (closedBall_subset_closedBall hRδ ha)
      b (closedBall_subset_closedBall hRδ hb)
  · intro r hr S hS hs hn
    have hn' : Noncollinear g S := (ordinaryNoncollinear_iff ho hp hd g S
      (fun a ha b hb => hpair a (closedBall_subset_closedBall (hr.trans hRδ) (hS ha))
        b (closedBall_subset_closedBall (hr.trans hRδ) (hS hb)))).mp hn
    obtain ⟨hQO,hQc,hQi,_,hEq,hmiss,_,_⟩ := hprop r (hr.trans hR₀') S hS hs hn'
    have hQB := (compact_closed_shortHull (e) g hS
      (htrap r (hr.trans hR₁'))).1
    have hm : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
        AmbientMinimizer ho hp hd g a b := by
      intro a ha b hb
      exact hpair a (closedBall_subset_closedBall ((hr.trans hRδ)) (hQB ha))
        b (closedBall_subset_closedBall ((hr.trans hRδ)) (hQB hb))
    exact conclusion_of_short ho hp hd g S hQO hQc hQi hEq hmiss hm

/-- One trapping radius works for the ordinary minimizing hull of every
finite noncollinear generator set at a good normalized four-jet. -/
theorem hasOrdinaryNonclosedFiniteHulls_of_good
    (κ : ℝ) (j : EinsteinFourJetSection.Parameters)
    (hGood : EinsteinFourJetIncidence.Good (EinsteinFourJetSection.parametrization κ j))
    (G : X → Mat J) {O : Set X} (ho : IsOpen O) (h0 : (0 : X) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (EinsteinFourJetSection.parametrization κ j).1 = metricSecondPart G 0)
    (hC : (EinsteinFourJetSection.parametrization κ j).2.1 =
      EinsteinCubicVariation.metricThirdPart G)
    (hB : (EinsteinFourJetSection.parametrization κ j).2.2.val = metricFourthPart G 0) :
    HasOrdinaryNonclosedFiniteHulls G O :=
  hasOrdinaryNonclosedFiniteHulls_of_hasNonclosedFiniteHulls
    (hasNonclosedFiniteHulls_of_good κ j hGood G ho h0 hp hg hI hD hA hC hB)
    (fun i k => (hg 0 h0 i k).of_le (by decide)) hI

end KKM.EinsteinFourOrdinaryHull

#print axioms KKM.EinsteinFourOrdinaryHull.ambient_agreement
#print axioms KKM.EinsteinFourOrdinaryHull.ordinaryNoncollinear_iff
#print axioms KKM.EinsteinFourOrdinaryHull.shortStage_one
#print axioms KKM.EinsteinFourOrdinaryHull.stage_eq
#print axioms KKM.EinsteinFourOrdinaryHull.hasOrdinaryNonclosedFiniteHulls_of_good
#print axioms KKM.EinsteinFourOrdinaryHull.hull_eq
#print axioms KKM.EinsteinFourOrdinaryHull.hasOrdinaryNonclosedFiniteHulls_of_hasNonclosedFiniteHulls
