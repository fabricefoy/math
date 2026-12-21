import GibbonsHawkingRankOneHull
import GibbonsHawkingEigenbasis
import EinsteinRepeatedMinimizingHull
import Mathlib.Topology.Algebra.Module.Cardinality

open Filter Set
open scoped Topology InnerProductSpace Matrix unitInterval

namespace KKM.GibbonsHawkingFamily

open GaussLemma ShortGeodesicChart ShortRadialTriangle HullInterpolation
  AmbientChartDistance NormalChartLength ShortSegmentMinimization
  EinsteinRepeatedMinimizingHull

private abbrev F := EuclideanSpace ℝ (Fin 4)

private noncomputable def e : X ≃L[ℝ] F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

private noncomputable def ghCoordinates (x : X) : F := e x

private theorem transported_gamma (H : QuadraticPart) (T : GibbonsHawkingCubic.CubicJet) (x u v : X) :
    (euclideanFamilyConnection H T).Γ (e x) (e u) (e v) =
      e (metricChristoffel (metric H T) x u v) := by
  rfl

noncomputable def ambientMinimizingChord (H : QuadraticPart) (T : GibbonsHawkingCubic.CubicJet)
    {a b : X} (γ : ChartCurve (euclideanFamilyConnection H T).domain
      (ghCoordinates a) (ghCoordinates b)) : Prop :=
  EinsteinRepeatedMinimizingHull.Minimizing (euclideanFamilyConnection H T) γ

/-- Finite stages under every affinely parametrized length-minimizing geodesic
in the full positive-potential metric domain. -/
noncomputable def ambientStage (H : QuadraticPart) (T : GibbonsHawkingCubic.CubicJet)
    (generators : Set X) : ℕ → Set X
  | 0 => generators
  | n + 1 => ambientStage H T generators n ∪ {x | ∃ a ∈ ambientStage H T generators n,
      ∃ b ∈ ambientStage H T generators n,
      ∃ γ : ChartCurve (euclideanFamilyConnection H T).domain
        (ghCoordinates a) (ghCoordinates b), ambientMinimizingChord H T γ ∧
        ∃ t : I, e.symm (γ.pos t) = x}

noncomputable def ambientMinimizingHull (H : QuadraticPart) (T : GibbonsHawkingCubic.CubicJet)
    (generators : Set X) : Set X := ⋃ n, ambientStage H T generators n

private theorem transportedSegmentCurve_affine
    (H : QuadraticPart) (T : GibbonsHawkingCubic.CubicJet)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (ab : X × X) (hab : ab ∈ g.segmentDomain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => e ((g.path (g.endpointChart.symm ab) s).2))
        (-(euclideanFamilyConnection H T).Γ
          (e (g.segment ab t))
          (e ((g.path (g.endpointChart.symm ab) t).2))
          (e ((g.path (g.endpointChart.symm ab) t).2))) (Icc 0 1) t := by
  intro t ht
  let z := g.endpointChart.symm ab
  have hvel := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
    (g.follows z hab.1.2 t ht)
  change HasDerivWithinAt (fun s => (g.path z s).2)
    (christoffelAcceleration (metricChristoffel (metric H T)) (g.path z t)) (Icc 0 1) t at hvel
  have h := (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hvel)
  have hconn := transported_gamma H T (g.path z t).1 (g.path z t).2 (g.path z t).2
  have hacc : e (christoffelAcceleration (metricChristoffel (metric H T)) (g.path z t)) =
      -(euclideanFamilyConnection H T).Γ (e ((g.path z t).1))
        (e ((g.path z t).2)) (e ((g.path z t).2)) := by
    simp [christoffelAcceleration, hconn]
  have h' := h.congr_deriv hacc
  simpa only [z, ShortExponential.segment] using h'

private noncomputable def transportedSegmentCurve
    (H : QuadraticPart) (T : GibbonsHawkingCubic.CubicJet)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (ab : X × X) (hab : ab ∈ g.segmentDomain)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, e (g.segment ab t) ∈ (euclideanFamilyConnection H T).domain) :
    ChartCurve (euclideanFamilyConnection H T).domain (e ab.1) (e ab.2) := by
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
    have h := (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hpos)
    exact h
  · exact e.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hpath)

private theorem chartCurve_length_eq_of_pos_eq {E : Type*} {U : Set E} {a b : E}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : MetricPairing E) (γ δ : ChartCurve U a b)
    (heq : EqOn γ.pos δ.pos (Icc (0 : ℝ) 1)) : γ.length g = δ.length g := by
  unfold ChartCurve.length
  apply intervalIntegral.integral_congr
  intro t ht
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le zero_le_one] using ht
  have hdiff := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) t htI
  have hvel : γ.vel t = δ.vel t :=
    ((γ.deriv t htI).derivWithin hdiff).symm.trans
      ((derivWithin_congr heq (heq htI)).trans ((δ.deriv t htI).derivWithin hdiff))
  change Real.sqrt (g (γ.pos t) (γ.vel t) (γ.vel t)) =
    Real.sqrt (g (δ.pos t) (δ.vel t) (δ.vel t))
  rw [heq htI, hvel]

private noncomputable def localInterp {A : X × X → X} {p : X}
    (g : ShortExponential A p) : X → X → I → X := by
  classical
  exact fun a b t => if (a, b) ∈ g.segmentDomain then g.segment (a, b) t else a

private noncomputable def localStage {A : X × X → X} {p : X}
    (g : ShortExponential A p) (generators : Set X) (n : ℕ) : Set X :=
  HullStageDescent.stage (localInterp g) generators n

private theorem localStage_subset_shortHull {A : X × X → X} {p : X}
    (g : ShortExponential A p) (generators : Set X) (n : ℕ) :
    localStage g generators n ⊆ shortHull g generators := by
  change HullStageDescent.stage _ _ n ⊆ HullStageDescent.hull _ _
  exact subset_iUnion _ n

private theorem ambientStage_eq_localStage {H : QuadraticPart}
    {T : GibbonsHawkingCubic.CubicJet} {G : Set X}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (hAgree : ∀ a ∈ closure (shortHull g (G)),
      ∀ b ∈ closure (shortHull g (G)),
        (a, b) ∈ g.segmentDomain ∧
        (∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ ∧
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) ∧
        ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ →
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) :
    ∀ n, ambientStage H T (G) n =
      localStage g (G) n := by
  classical
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Set.ext
      intro x
      constructor
      · intro hx
        rcases hx with hx | ⟨a, ha, b, hb, γ, hγ, t, rfl⟩
        · have hx' : x ∈ localStage g (G) n := ih ▸ hx
          exact Or.inl hx'
        · have ha' : a ∈ localStage g (G) n := ih ▸ ha
          have hb' : b ∈ localStage g (G) n := ih ▸ hb
          obtain ⟨hab, _, huniq⟩ := hAgree a
            (subset_closure (localStage_subset_shortHull g _ n ha')) b
            (subset_closure (localStage_subset_shortHull g _ n hb'))
          have hEq := huniq γ hγ
          have hseg : g.segment (a, b) t ∈ localStage g (G) (n + 1) := by
            apply Or.inr
            refine ⟨a, ha', b, hb', t, ?_⟩
            change (if (a, b) ∈ g.segmentDomain then g.segment (a, b) t else a) = _
            rw [if_pos hab]
          simpa only [hEq t.property] using hseg
      · intro hx
        rcases hx with hx | ⟨a, ha, b, hb, t, rfl⟩
        · have hx' : x ∈ ambientStage H T (G) n := ih.symm ▸ hx
          exact Or.inl hx'
        · have ha' : a ∈ localStage g (G) n := ha
          have hb' : b ∈ localStage g (G) n := hb
          obtain ⟨hab, ⟨γ, hγ, hEq⟩, _⟩ := hAgree a
            (subset_closure (localStage_subset_shortHull g _ n ha')) b
            (subset_closure (localStage_subset_shortHull g _ n hb'))
          have haA : a ∈ ambientStage H T (G) n := ih.symm ▸ ha
          have hbA : b ∈ ambientStage H T (G) n := ih.symm ▸ hb
          apply Or.inr
          refine ⟨a, haA, b, hbA, γ, hγ, t, ?_⟩
          simpa [localInterp, hab] using hEq t.property

private theorem ambientHull_eq_shortHull {H : QuadraticPart}
    {T : GibbonsHawkingCubic.CubicJet} {G : Set X}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (hAgree : ∀ a ∈ closure (shortHull g (G)),
      ∀ b ∈ closure (shortHull g (G)),
        (a, b) ∈ g.segmentDomain ∧
        (∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ ∧
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) ∧
        ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ →
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) :
    ambientMinimizingHull H T (G) =
      shortHull g (G) := by
  have hstage := ambientStage_eq_localStage g hAgree
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    change x ∈ ⋃ n, localStage g (G) n
    exact mem_iUnion.mpr ⟨n, hstage n ▸ hn⟩
  · intro hx
    change x ∈ ⋃ n, localStage g (G) n at hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    change x ∈ ⋃ n, ambientStage H T (G) n
    exact mem_iUnion.mpr ⟨n, (hstage n).symm ▸ hn⟩

private theorem eventually_ambient_agreement {H : QuadraticPart}
    {T : GibbonsHawkingCubic.CubicJet} {v w : X}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ a ∈ closure (shortHull g (radialTriangle g r v w)),
        ∀ b ∈ closure (shortHull g (radialTriangle g r v w)),
        (a, b) ∈ g.segmentDomain ∧
        (∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ ∧
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) ∧
        ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ →
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1) := by
  filter_upwards [radialTriangle_ambient_minimizing H T v w g] with r hr
  dsimp only at hr
  change ∀ a ∈ closure (shortHull g (radialTriangle g r v w)),
      ∀ b ∈ closure (shortHull g (radialTriangle g r v w)), _
    at hr
  intro a ha b hb
  obtain ⟨γ, hdom, hpos, hlen, huniq⟩ := hr a ha b hb
  have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      e (g.segment (a, b) t) ∈ (euclideanFamilyConnection H T).domain := by
    rw [← congrArg e (hpos ht)]
    exact γ.mem ht
  let W := transportedSegmentCurve H T g (a, b) hdom hstay
  have hWpos : EqOn W.pos γ.pos (Icc (0 : ℝ) 1) := by
    intro t ht
    change e (g.segment (a, b) t) = γ.pos t
    simpa using (congrArg e (hpos ht)).symm
  have hWlen := chartCurve_length_eq_of_pos_eq
    (euclideanFamilyConnection H T).g W γ hWpos
  have hWaff := transportedSegmentCurve_affine H T g (a, b) hdom
  have hWmin : ambientMinimizingChord H T W := ⟨hWlen.trans hlen, hWaff⟩
  refine ⟨hdom, ⟨W, hWmin, ?_⟩, ?_⟩
  · intro t ht
    change e.symm (e (g.segment (a, b) t)) = _
    simp [W]
  · intro Z hZ t ht
    exact huniq Z hZ.2 hZ.1 ht

/-! The combined singular Gibbons--Hawking example. -/

private theorem sqrt_inv_square_gh (a : ℝ) (ha : 0 < a) : (Real.sqrt a)⁻¹ ^ 2 * a = 1 := by
  rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']

theorem singular_gibbons_hawking_ordinary_hull_example :
    ∃ g : ShortExponential
        (christoffelAcceleration (metricChristoffel (metric rotatedQuadratic singularCubic))) (0 : X),
      (∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧
        ∀ x ∈ U, (metric rotatedQuadratic singularCubic x).PosDef ∧
          (∀ i j, ContDiffAt ℝ ⊤ (fun y => metric rotatedQuadratic singularCubic y i j) x) ∧
          (∀ a b, CoordinateRicci.ricci (metric rotatedQuadratic singularCubic) x a b = 0)) ∧
      metric rotatedQuadratic singularCubic 0 = 1 ∧
      coordinateDot singularBaseUnit singularBaseUnit = 1 ∧
      coordinateDot singularApexUnit singularApexUnit = 1 ∧
      coordinateDot singularApexUnit singularBaseUnit = 0 ∧
      (∀ r : ℝ, radialTriangle g r singularBaseUnit singularApexUnit =
        {g.endpoint (0, (-r) • singularBaseUnit), g.endpoint (0, r • singularBaseUnit),
          g.endpoint (0, r • singularApexUnit)}) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let J := shortHull g (radialTriangle g r singularBaseUnit singularApexUnit)
        let Q := closure J
        let A := ambientMinimizingHull rotatedQuadratic singularCubic
          (radialTriangle g r singularBaseUnit singularApexUnit)
        let AQ := closure A
        ¬ IsClosed A ∧ IsCompact AQ ∧ (interior AQ).Nonempty ∧ A = J ∧ AQ = Q ∧
        (∀ n, ambientStage rotatedQuadratic singularCubic
          (radialTriangle g r singularBaseUnit singularApexUnit) n =
          HullStageDescent.stage (localInterp g)
            (radialTriangle g r singularBaseUnit singularApexUnit) n) ∧
        (∀ a ∈ AQ, ∀ b ∈ AQ,
          ∃ γ : ChartCurve (euclideanFamilyConnection rotatedQuadratic singularCubic).domain
              (e a) (e b), ambientMinimizingChord rotatedQuadratic singularCubic γ ∧
            EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1) ∧
            ∀ δ : ChartCurve (euclideanFamilyConnection rotatedQuadratic singularCubic).domain
              (e a) (e b), ambientMinimizingChord rotatedQuadratic singularCubic δ →
              EqOn (fun t => e.symm (δ.pos t)) (g.segment (a, b)) (Icc 0 1)) ∧
        ∃ x, x ∈ AQ ∧ x ∉ A ∧ (∀ a ∈ AQ, ∀ b ∈ AQ, a ≠ b →
          ∀ γ : ChartCurve (euclideanFamilyConnection rotatedQuadratic singularCubic).domain
              (e a) (e b), ambientMinimizingChord rotatedQuadratic singularCubic γ →
          ∀ t ∈ Ioo 0 (1 : ℝ), e.symm (γ.pos t) ≠ x) := by
  obtain ⟨g, hshort⟩ := singular_has_nonclosed_triples
  let U : Set X := {x | 0 < potential rotatedQuadratic singularCubic x}
  have hUopen : IsOpen U := by
    rw [show U = {x | 0 < potential rotatedQuadratic singularCubic x} by rfl]
    exact isOpen_lt continuous_const
      (monopole rotatedQuadratic singularCubic).potential_smooth.continuous
  have hUzero : (0 : X) ∈ U := by
    change 0 < potential rotatedQuadratic singularCubic 0
    rw [potential_at_origin]
    norm_num
  have hnorm : coordinateDot singularBaseUnit singularBaseUnit = 1 ∧
      coordinateDot singularApexUnit singularApexUnit = 1 ∧
      coordinateDot singularApexUnit singularBaseUnit = 0 := by
    obtain ⟨hvv, hww, hwv, _, _, _⟩ := singular_generator_data
    constructor
    · rw [singularBaseUnit, coordinateDot_smul_left, coordinateDot_smul_right, hvv,
        ← mul_assoc, ← pow_two]
      exact sqrt_inv_square_gh _ (by norm_num)
    constructor
    · rw [singularApexUnit, coordinateDot_smul_left, coordinateDot_smul_right, hww,
        ← mul_assoc, ← pow_two]
      exact sqrt_inv_square_gh _ (by norm_num)
    · simp [singularBaseUnit, singularApexUnit, coordinateDot_smul_left,
        coordinateDot_smul_right, hwv]
  have hmetric0 : metric rotatedQuadratic singularCubic 0 = 1 := metric_zero rotatedQuadratic singularCubic
  have hAgree := eventually_ambient_agreement
    (H := rotatedQuadratic) (T := singularCubic) (v := singularBaseUnit)
    (w := singularApexUnit) g
  refine ⟨g, ?_, hmetric0, hnorm.1, hnorm.2.1, hnorm.2.2, ?_, ?_⟩
  · refine ⟨U, hUopen, hUzero, ?_⟩
    intro x hx
    have hxpot : 0 < potential rotatedQuadratic singularCubic x := by
      exact hx
    refine ⟨(monopole rotatedQuadratic singularCubic).metric_posDef hxpot, ?_, ?_⟩
    intro i j
    exact (monopole rotatedQuadratic singularCubic).metric_smooth_at
      (ne_of_gt hxpot) i j ⊤
    intro a b
    exact ricci_flat_of_positive rotatedQuadratic singularCubic hxpot a b
  · intro r
    rfl
  · filter_upwards [hshort, hAgree] with r hr hA
    dsimp only at hr
    obtain ⟨hnc, hcompact, hint, hxdata⟩ := hr
    let J := shortHull g (radialTriangle g r singularBaseUnit singularApexUnit)
    let Q := closure J
    let A := ambientMinimizingHull rotatedQuadratic singularCubic
      (radialTriangle g r singularBaseUnit singularApexUnit)
    let AQ := closure A
    have hHull := ambientHull_eq_shortHull
      (H := rotatedQuadratic) (T := singularCubic) g hA
    have hClosure : AQ = Q := by simp [AQ, A, Q, J, hHull]
    have hstage := ambientStage_eq_localStage
      (H := rotatedQuadratic) (T := singularCubic) g hA
    rcases hxdata with ⟨x, hxQJ, hxno⟩
    have hxAQ : x ∈ AQ ∧ x ∉ A := by
      constructor
      · simpa [AQ, A, Q, J, hHull] using hxQJ.1
      · simpa [A, J, hHull] using hxQJ.2
    refine ⟨?_, ?_, ?_, hHull, hClosure, ?_, ?_, x, hxAQ.1, hxAQ.2, ?_⟩
    · simpa [A, hHull] using hnc
    · simpa [AQ, A, hHull] using hcompact
    · simpa [AQ, A, hHull] using hint
    · intro n
      simpa only [localStage] using hstage n
    · intro a ha b hb
      have haQ : a ∈ Q := hClosure ▸ ha
      have hbQ : b ∈ Q := hClosure ▸ hb
      obtain ⟨_, ⟨γ, hγ, hEq⟩, huniq⟩ := hA a haQ b hbQ
      exact ⟨γ, hγ, hEq, huniq⟩
    · intro a ha b hb hab γ hγ t ht
      have haQ : a ∈ Q := hClosure ▸ ha
      have hbQ : b ∈ Q := hClosure ▸ hb
      obtain ⟨_, _, huniq⟩ := hA a haQ b hbQ
      have htcc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hEq := huniq γ hγ htcc
      intro heq
      have hseg : g.segment (a, b) t = x := hEq.symm.trans heq
      exact hxno a haQ b hbQ hab t ht hseg


open GibbonsHawkingCubic

def jetOfCoordinates (z : Fin 7 → ℝ) : CubicJet :=
  ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6⟩

def jetCoordinates (T : CubicJet) : Fin 7 → ℝ :=
  ![T.t112, T.t113, T.t122, T.t123, T.t133, T.t223, T.t233]

theorem jetOfCoordinates_coordinates (T : CubicJet) : jetOfCoordinates (jetCoordinates T) = T := by
  cases T
  rfl

theorem coordinates_jetOfCoordinates (z : Fin 7 → ℝ) : jetCoordinates (jetOfCoordinates z) = z := by
  funext i
  fin_cases i <;> rfl

def goodCoordinates : Set (Fin 7 → ℝ) :=
  {z | ∀ i : Fin 3, (transverseBlock (jetOfCoordinates z) i).det ≠ 0}

theorem goodCoordinates_open : IsOpen goodCoordinates := by
  have hc (i : Fin 3) : Continuous (fun z => (transverseBlock (jetOfCoordinates z) i).det) := by
    simp_rw [determinant_formula]
    fin_cases i <;> simp [firstDiagonal, secondDiagonal, jetOfCoordinates] <;> fun_prop
  unfold goodCoordinates
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (hc i) continuous_const

def coordinateLine (z : Fin 7 → ℝ) (ε : ℝ) : Fin 7 → ℝ :=
  ![z 0, z 1, z 2, z 3 + ε, z 4, z 5, z 6]

theorem coordinateLine_jet (z : Fin 7 → ℝ) (ε : ℝ) :
    jetOfCoordinates (coordinateLine z ε) = perturb (jetOfCoordinates z) ε := rfl

theorem goodCoordinates_dense : Dense goodCoordinates := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU ⟨z, hz⟩
  obtain ⟨s, _, hs⟩ := at_most_six_exceptional (jetOfCoordinates z)
  have hcont : Continuous (coordinateLine z) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [coordinateLine] <;> fun_prop
  have hzero : coordinateLine z 0 = z := by
    funext i
    fin_cases i <;> simp [coordinateLine]
  have hopen : IsOpen ((coordinateLine z) ⁻¹' U) := hU.preimage hcont
  have hne : ((coordinateLine z) ⁻¹' U).Nonempty := ⟨0, by simpa [hzero] using hz⟩
  obtain ⟨ε, hε, hεU⟩ := (s.finite_toSet.countable.dense_compl ℝ).exists_mem_open hopen hne
  refine ⟨coordinateLine z ε, hεU, ?_⟩
  change ∀ i, (transverseBlock (jetOfCoordinates (coordinateLine z ε)) i).det ≠ 0
  rw [coordinateLine_jet]
  exact hs ε hε

/-- At most six parameters on the mixed-monomial line fail the test. -/
theorem coordinateLine_at_most_six (z : Fin 7 → ℝ) :
    ∃ s : Finset ℝ, s.card ≤ 6 ∧ ∀ ε ∉ s, coordinateLine z ε ∈ goodCoordinates := by
  obtain ⟨s, hs, h⟩ := at_most_six_exceptional (jetOfCoordinates z)
  exact ⟨s, hs, fun ε hε => by
    change ∀ i, (transverseBlock (jetOfCoordinates (coordinateLine z ε)) i).det ≠ 0
    rw [coordinateLine_jet]
    exact h ε hε⟩

/-- The third row map in the explicit example has rank exactly one. -/
theorem singular_row_finrank_one :
    Module.finrank ℝ (LinearMap.range (cubicRowMap singularCubic 2)) = 1 := by
  have hr : LinearMap.range (cubicRowMap singularCubic 2) =
      Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [singular_row_rank_one]
      apply Submodule.mem_span_singleton.mpr
      exact ⟨-x 2, by ext i; fin_cases i <;> simp⟩
    · intro hy
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
      refine ⟨![0, 0, -r], ?_⟩
      rw [singular_row_rank_one, ← hr]
      ext i
      fin_cases i <;> simp
  rw [hr, finrank_span_singleton]
  intro h
  have := congrFun h 0
  norm_num at this

private theorem eventually_prescribed_agreement (H : QuadraticPart)
    (T : GibbonsHawkingCubic.CubicJet) (c : ℝ)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      ∀ a ∈ closure (shortHull g G), ∀ b ∈ closure (shortHull g G),
        (a,b) ∈ g.segmentDomain ∧
        (∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ ∧
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
        ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ →
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a,b)) (Icc 0 1) := by
  filter_upwards [prescribed_hull_ambient_minimizing H T c g] with r hr
  dsimp only at hr ⊢
  intro a ha b hb
  obtain ⟨γ, hdom, hpos, hlen, huniq⟩ := hr.2 a ha b hb
  have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      e (g.segment (a,b) t) ∈ (euclideanFamilyConnection H T).domain := by
    rw [← congrArg e (hpos ht)]
    exact γ.mem ht
  let W := transportedSegmentCurve H T g (a,b) hdom hstay
  have hWpos : EqOn W.pos γ.pos (Icc (0 : ℝ) 1) := by
    intro t ht
    change e (g.segment (a,b) t) = γ.pos t
    simpa using (congrArg e (hpos ht)).symm
  have hWlen := chartCurve_length_eq_of_pos_eq
    (euclideanFamilyConnection H T).g W γ hWpos
  have hWaff := transportedSegmentCurve_affine H T g (a,b) hdom
  have hWmin : ambientMinimizingChord H T W := ⟨hWlen.trans hlen, hWaff⟩
  refine ⟨hdom, ⟨W, hWmin, ?_⟩, ?_⟩
  · intro t ht
    change e.symm (e (g.segment (a,b) t)) = _
    simp [W]
  · intro Z hZ t ht
    exact huniq Z hZ.2 hZ.1 ht

/-- The prescribed orthonormal pair in an oriented eigenbasis. -/
noncomputable def unitApex : X := apexDirection (Real.sqrt 3)⁻¹

theorem prescribed_directions_orthonormal :
    coordinateDot baseDirection baseDirection = 1 ∧
    coordinateDot unitApex unitApex = 1 ∧
    coordinateDot unitApex baseDirection = 0 := by
  constructor
  · norm_num [coordinateDot, baseDirection, CoordinateMetricJet.axis, Pi.single_apply, Fin.sum_univ_four]
  constructor
  · simp only [coordinateDot, Fin.sum_univ_four]
    change 0 * 0 + (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ +
      (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ + (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1
    have h : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith
  · simp only [coordinateDot, Fin.sum_univ_four]
    change 0 * 1 + (Real.sqrt 3)⁻¹ * 0 + (Real.sqrt 3)⁻¹ * 0 + (Real.sqrt 3)⁻¹ * 0 = 0
    ring

open Metric VariationalFlow

private theorem eventually_base_endpoint (H : QuadraticPart) (T : CubicJet)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝 0, g.endpoint (0, r • baseDirection) = r • baseDirection := by
  let A := christoffelAcceleration (metricChristoffel (metric H T))
  let z := fun r : ℝ => ((0 : X), r • baseDirection)
  let q := fun (r t : ℝ) => ((t * r) • baseDirection, r • baseDirection)
  have hzlim : Tendsto z (𝓝 0) (𝓝 ((0 : X), (0 : X))) := by
    have h : Continuous z := by unfold z; fun_prop
    simpa [z] using (h.continuousAt (x := 0)).tendsto
  have h0 : 0 < (monopole H T).potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel (metric H T)) (0 : X) :=
    metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef h0)
      (fun i j => (monopole H T).metric_smooth_at (ne_of_gt h0) i j _)
  have hcont := (christoffel_spray_contDiffAt hΓ).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨K, S, hS, hL⟩ := hcont.exists_lipschitzOnWith
  obtain ⟨R, hR, hRS⟩ := Metric.mem_nhds_iff.mp hS
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, |r| * ‖baseDirection‖ < R := by
    apply IsOpen.eventually_mem (s := {r : ℝ | |r| * ‖baseDirection‖ < R}) ?_ ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · simpa using hR
  filter_upwards [hzlim.eventually (g.source_open.mem_nhds g.rest_mem),
    hzlim.eventually (shortExponential_phase_stays_near g (ball_mem_nhds _ hR)),
    hsmall] with r hz hstay hr
  have hqstay (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : q r t ∈ S := by
    apply hRS
    change dist (q r t) ((0 : X), (0 : X)) < R
    simp only [q, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs]
    refine ⟨lt_of_le_of_lt ?_ hr, hr⟩
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg r) ht.2) (norm_nonneg _)
  have hqder (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivWithinAt (q r) (spray A (q r t)) (Icc 0 1) t := by
    have hscalar : HasDerivAt (fun s : ℝ => s * r) r t := by
      simpa using (hasDerivAt_id t).mul_const r
    have h := (hscalar.smul_const baseDirection).prodMk
      (hasDerivAt_const (x := t) (c := r • baseDirection))
    simpa only [q, A, spray, christoffelAcceleration, christoffel_time_axis,
      ContinuousLinearMap.zero_apply, neg_zero] using h.hasDerivWithinAt
  have heq : EqOn (g.path (z r)) (q r) (Icc 0 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray A) (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (g.follows _ hz t ht).continuousWithinAt)
      (fun t ht => (g.follows _ hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hRS (hstay t (Ico_subset_Icc_self ht)))
      (fun t ht => (hqder t ht).continuousWithinAt)
      (fun t ht => (hqder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
    · exact fun t ht => hqstay t (Ico_subset_Icc_self ht)
    · rw [g.initial _ hz]
      simp [z, q]
  rw [ShortExponential.endpoint, heq (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
  simp [q]

private theorem eventually_prescribed_radialTriangle (H : QuadraticPart) (T : CubicJet)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, radialTriangle g r baseDirection unitApex =
      {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • unitApex)} := by
  have hn : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [(eventually_base_endpoint H T g).filter_mono nhdsWithin_le_nhds,
    hn.eventually (eventually_base_endpoint H T g)] with r hp hn
  simp only [radialTriangle, hp, hn]

set_option maxHeartbeats 1500000 in
/-- The fixed-eigenbasis family of Theorem 3. The parameter (c) in the
prescribed apex is fixed to (1/\sqrt3), independently of the cubic.
All minimizing chords range over the full positive-potential domain. -/
theorem harmonic_cubic_ordinary_hull_family (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (hdet : ∀ i, (transverseBlock T i).det ≠ 0) :
    ∃ g : ShortExponential
        (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X),
      (∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ ∀ x ∈ U, (metric H T x).PosDef ∧
        (∀ i j, ContDiffAt ℝ ⊤ (fun y => metric H T y i j) x) ∧
        (∀ a b, CoordinateRicci.ricci (metric H T) x a b = 0)) ∧
      metric H T 0 = 1 ∧
      coordinateDot baseDirection baseDirection = 1 ∧
      coordinateDot unitApex unitApex = 1 ∧ coordinateDot unitApex baseDirection = 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • unitApex)}
        let A := ambientMinimizingHull H T G
        let Q := closure A
        radialTriangle g r baseDirection unitApex = G ∧
        ¬ IsClosed A ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
        A = shortHull g G ∧
        (∀ n, ambientStage H T G n = HullStageDescent.stage (localInterp g) G n) ∧
        (∀ a ∈ Q, ∀ b ∈ Q,
          ∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
            ambientMinimizingChord H T γ ∧
            EqOn (fun t => e.symm (γ.pos t)) (g.segment (a,b)) (Icc 0 1) ∧
            ∀ δ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
              ambientMinimizingChord H T δ →
              EqOn (fun t => e.symm (δ.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
        ∃ x ∈ Q, x ∉ A ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
          ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ → ∀ t ∈ Ioo 0 (1 : ℝ), e.symm (γ.pos t) ≠ x := by
  classical
  have h0 : 0 < (monopole H T).potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel (metric H T)) (0 : X) :=
    metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef h0)
      (fun i j => (monopole H T).metric_smooth_at (ne_of_gt h0) i j _)
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by decide))
  have hc : (Real.sqrt (3 : ℝ))⁻¹ ≠ 0 := by positivity
  have hshort := prescribed_triple_nonclosed H T ev hev hdiag hdet hc g
  have hAgree := eventually_prescribed_agreement H T (Real.sqrt 3)⁻¹ g
  obtain ⟨hv, hw, hwv⟩ := prescribed_directions_orthonormal
  let U : Set X := {x | 0 < potential H T x}
  have hU : IsOpen U := isOpen_lt continuous_const (monopole H T).potential_smooth.continuous
  have hU0 : (0 : X) ∈ U := h0
  refine ⟨g, ⟨U,hU,hU0,?_⟩, metric_zero H T, hv, hw, hwv, ?_⟩
  · intro x hx
    have hx' : 0 < potential H T x := hx
    exact ⟨(monopole H T).metric_posDef hx',
      fun i j => (monopole H T).metric_smooth_at (ne_of_gt hx') i j ⊤,
      fun a b => ricci_flat_of_positive H T hx' a b⟩
  · filter_upwards [hshort, hAgree, eventually_prescribed_radialTriangle H T g] with r hr hA hrad
    dsimp only [unitApex] at hrad ⊢
    dsimp only at hr
    obtain ⟨hnc, hcompact, hint, x, hx, _, _, _, hno⟩ := hr
    have hHull := ambientHull_eq_shortHull (H := H) (T := T) g hA
    have hstage := ambientStage_eq_localStage (H := H) (T := T) g hA
    refine ⟨hrad, ?_, ?_, ?_, hHull, ?_, ?_, x, ?_, ?_, ?_⟩
    · simpa only [hHull] using hnc
    · simpa only [hHull] using hcompact
    · simpa only [hHull] using hint
    · intro n
      simpa only [localStage] using hstage n
    · intro a ha b hb
      rw [hHull] at ha hb
      obtain ⟨_, ⟨γ, hγ, hEq⟩, huniq⟩ := hA a ha b hb
      exact ⟨γ, hγ, hEq, huniq⟩
    · simpa only [hHull] using hx.1
    · simpa only [hHull] using hx.2
    · intro a ha b hb hab γ hγ t ht
      rw [hHull] at ha hb
      obtain ⟨_, _, huniq⟩ := hA a ha b hb
      intro heq
      have hseg : g.segment (a,b) t = x :=
        (huniq γ hγ ⟨ht.1.le, ht.2.le⟩).symm.trans heq
      exact hno a ha b hb hab t ht hseg

set_option maxHeartbeats 1500000 in
/-- One pair for each simple-spectrum quadratic, chosen before the cubic.
The small-radius threshold may depend on the cubic. The tensor representation
is exhaustive by `GibbonsHawkingFamily.spatialThird_surjective`. -/
theorem all_cubics_ordinary_hull (H : QuadraticPart)
    (hs : Function.Injective (quadratic_isHermitian H).eigenvalues) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      ∀ T : CubicJet,
        ∃ g : ShortExponential
            (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X),
          (∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ ∀ x ∈ U, (metric H T x).PosDef ∧
            (∀ i j, ContDiffAt ℝ ⊤ (fun y => metric H T y i j) x) ∧
            (∀ a b, CoordinateRicci.ricci (metric H T) x a b = 0)) ∧
          metric H T 0 = 1 ∧
          ∀ᶠ r : ℝ in 𝓝[>] 0,
            let G := radialTriangle g r v w
            let A := ambientMinimizingHull H T G
            let Q := closure A
            G = {g.endpoint (0, (-r) • v), g.endpoint (0, r • v), g.endpoint (0, r • w)} ∧
            ¬ IsClosed A ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
            A = shortHull g G ∧
            (∀ n, ambientStage H T G n = HullStageDescent.stage (localInterp g) G n) ∧
            (∀ a ∈ Q, ∀ b ∈ Q,
              ∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
                ambientMinimizingChord H T γ ∧
                EqOn (fun t => e.symm (γ.pos t)) (g.segment (a,b)) (Icc 0 1) ∧
                ∀ δ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
                  ambientMinimizingChord H T δ →
                  EqOn (fun t => e.symm (δ.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
            ∃ x ∈ Q, x ∉ A ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
              ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
              ambientMinimizingChord H T γ → ∀ t ∈ Ioo 0 (1 : ℝ), e.symm (γ.pos t) ≠ x := by
  classical
  obtain ⟨v, w, hv, hw, hwv, hfamily⟩ :=
    arbitrary_simpleSpectrum_has_nonclosed_triples H hs
  refine ⟨v, w, hv, hw, hwv, fun T => ?_⟩
  obtain ⟨g, hshort⟩ := hfamily T
  have hAgree := eventually_ambient_agreement (H := H) (T := T) (v := v) (w := w) g
  have h0 : 0 < (monopole H T).potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  let U : Set X := {x | 0 < potential H T x}
  have hU : IsOpen U := isOpen_lt continuous_const (monopole H T).potential_smooth.continuous
  have hU0 : (0 : X) ∈ U := h0
  refine ⟨g, ⟨U, hU, hU0, ?_⟩, metric_zero H T, ?_⟩
  · intro x hx
    have hx' : 0 < potential H T x := hx
    exact ⟨(monopole H T).metric_posDef hx',
      fun i j => (monopole H T).metric_smooth_at (ne_of_gt hx') i j ⊤,
      fun a b => ricci_flat_of_positive H T hx' a b⟩
  · filter_upwards [hshort, hAgree] with r hr hA
    dsimp only at hr
    obtain ⟨hnc, hcompact, hint, x, hx, hno⟩ := hr
    have hHull := ambientHull_eq_shortHull (H := H) (T := T) g hA
    have hstage := ambientStage_eq_localStage (H := H) (T := T) g hA
    refine ⟨rfl, ?_, ?_, ?_, hHull, ?_, ?_, x, ?_, ?_, ?_⟩
    · simpa only [hHull] using hnc
    · simpa only [hHull] using hcompact
    · simpa only [hHull] using hint
    · intro n
      simpa only [localStage] using hstage n
    · intro a ha b hb
      rw [hHull] at ha hb
      obtain ⟨_, ⟨γ, hγ, hEq⟩, huniq⟩ := hA a ha b hb
      exact ⟨γ, hγ, hEq, huniq⟩
    · simpa only [hHull] using hx.1
    · simpa only [hHull] using hx.2
    · intro a ha b hb hab γ hγ t ht
      rw [hHull] at ha hb
      obtain ⟨_, _, huniq⟩ := hA a ha b hb
      intro heq
      exact hno a ha b hb hab t ht ((huniq γ hγ ⟨ht.1.le, ht.2.le⟩).symm.trans heq)

#print axioms KKM.GibbonsHawkingFamily.all_cubics_ordinary_hull
#print axioms KKM.GibbonsHawkingFamily.goodCoordinates_open
#print axioms KKM.GibbonsHawkingFamily.goodCoordinates_dense
#print axioms KKM.GibbonsHawkingFamily.harmonic_cubic_ordinary_hull_family

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.singular_gibbons_hawking_ordinary_hull_example
