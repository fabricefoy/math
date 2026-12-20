import GibbonsHawkingRankOneHull
import EinsteinRepeatedMinimizingHull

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
    {T : GibbonsHawkingCubic.CubicJet} {v w : X}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (r : ℝ)
    (hAgree : ∀ a ∈ closure (shortHull g (radialTriangle g r v w)),
      ∀ b ∈ closure (shortHull g (radialTriangle g r v w)),
        (a, b) ∈ g.segmentDomain ∧
        (∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ ∧
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) ∧
        ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ →
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) :
    ∀ n, ambientStage H T (radialTriangle g r v w) n =
      localStage g (radialTriangle g r v w) n := by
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
        · have hx' : x ∈ localStage g (radialTriangle g r v w) n := ih ▸ hx
          exact Or.inl hx'
        · have ha' : a ∈ localStage g (radialTriangle g r v w) n := ih ▸ ha
          have hb' : b ∈ localStage g (radialTriangle g r v w) n := ih ▸ hb
          obtain ⟨hab, _, huniq⟩ := hAgree a
            (subset_closure (localStage_subset_shortHull g _ n ha')) b
            (subset_closure (localStage_subset_shortHull g _ n hb'))
          have hEq := huniq γ hγ
          have hseg : g.segment (a, b) t ∈ localStage g (radialTriangle g r v w) (n + 1) := by
            apply Or.inr
            refine ⟨a, ha', b, hb', t, ?_⟩
            change (if (a, b) ∈ g.segmentDomain then g.segment (a, b) t else a) = _
            rw [if_pos hab]
          simpa only [hEq t.property] using hseg
      · intro hx
        rcases hx with hx | ⟨a, ha, b, hb, t, rfl⟩
        · have hx' : x ∈ ambientStage H T (radialTriangle g r v w) n := ih.symm ▸ hx
          exact Or.inl hx'
        · have ha' : a ∈ localStage g (radialTriangle g r v w) n := ha
          have hb' : b ∈ localStage g (radialTriangle g r v w) n := hb
          obtain ⟨hab, ⟨γ, hγ, hEq⟩, _⟩ := hAgree a
            (subset_closure (localStage_subset_shortHull g _ n ha')) b
            (subset_closure (localStage_subset_shortHull g _ n hb'))
          have haA : a ∈ ambientStage H T (radialTriangle g r v w) n := ih.symm ▸ ha
          have hbA : b ∈ ambientStage H T (radialTriangle g r v w) n := ih.symm ▸ hb
          apply Or.inr
          refine ⟨a, haA, b, hbA, γ, hγ, t, ?_⟩
          simpa [localInterp, hab] using hEq t.property

private theorem ambientHull_eq_shortHull {H : QuadraticPart}
    {T : GibbonsHawkingCubic.CubicJet} {v w : X}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (r : ℝ)
    (hAgree : ∀ a ∈ closure (shortHull g (radialTriangle g r v w)),
      ∀ b ∈ closure (shortHull g (radialTriangle g r v w)),
        (a, b) ∈ g.segmentDomain ∧
        (∃ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ ∧
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) ∧
        ∀ γ : ChartCurve (euclideanFamilyConnection H T).domain (e a) (e b),
          ambientMinimizingChord H T γ →
          EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b)) (Icc 0 1)) :
    ambientMinimizingHull H T (radialTriangle g r v w) =
      shortHull g (radialTriangle g r v w) := by
  have hstage := ambientStage_eq_localStage g r hAgree
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    change x ∈ ⋃ n, localStage g (radialTriangle g r v w) n
    exact mem_iUnion.mpr ⟨n, hstage n ▸ hn⟩
  · intro hx
    change x ∈ ⋃ n, localStage g (radialTriangle g r v w) n at hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    change x ∈ ⋃ n, ambientStage H T (radialTriangle g r v w) n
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
      (H := rotatedQuadratic) (T := singularCubic) (v := singularBaseUnit)
      (w := singularApexUnit) g r hA
    have hClosure : AQ = Q := by simp [AQ, A, Q, J, hHull]
    have hstage := ambientStage_eq_localStage
      (H := rotatedQuadratic) (T := singularCubic) (v := singularBaseUnit)
      (w := singularApexUnit) g r hA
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

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.singular_gibbons_hawking_ordinary_hull_example
