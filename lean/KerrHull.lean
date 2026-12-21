import KerrGenerators
import KerrStationaryBall
import ShortGeodesicCenter
import GibbonsHawkingNonclosed
import CurvedNormalChart

/-! Regular contacts and nonclosed short-geodesic hulls in Euclidean Kerr. -/

open Filter Metric Set
open scoped Topology InnerProductSpace Matrix

namespace KKM.Kerr

open Certificate CoordinateMetricJet ShortGeodesicChart ShortRadialTriangle
  ShortHullSlab ShortHullContact ShortSegmentMinimization ParallelJacobi
  HullInterpolation TangentChord PositiveTangentCone

private abbrev Y := EuclideanSpace ℝ I

private noncomputable def ec : X ≃L[ℝ] Y :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm

private theorem dot_ec (x y : X) : dotProduct x y = ⟪ec x, ec y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct x y = dotProduct y (star x)
  rw [star_trivial, dotProduct_comm]

private noncomputable def generatorEquiv : X ≃L[ℝ] X :=
  (LinearEquiv.ofLinear (Matrix.toLin' (carter testPoint))
    (Matrix.toLin' ((carter testPoint)ᵀ * metric testPoint))
    (by apply LinearMap.ext; intro v; exact carter_components_map test_exterior v)
    (by apply LinearMap.ext; intro v; exact carterComponents_F v)).toContinuousLinearEquiv

noncomputable def contactCoordinates : X ≃L[ℝ] Y := generatorEquiv.symm.trans ec

private theorem contactCoordinates_apply (w : X) :
    contactCoordinates w = ec (carterComponents testPoint w) := rfl

private noncomputable def contactSlab (η : ℝ) : X →L[ℝ] ℝ :=
  (innerSL ℝ (ec (transverseC η))).comp (contactCoordinates : X →L[ℝ] Y)

private theorem slab_apply (η : ℝ) (w : X) :
    contactSlab η w = dotProduct (transverseC η) (carterComponents testPoint w) := by
  rw [contactSlab, ContinuousLinearMap.comp_apply, innerSL_apply]
  change ⟪ec (transverseC η), contactCoordinates w⟫_ℝ = _
  rw [contactCoordinates_apply, ← dot_ec]

private theorem generator_separation (η : ℝ) :
    generatorApex η ≠ 0 ∧ (1 / 3 : ℝ) • generatorApex η ≠ generatorBase ∧
      (1 / 3 : ℝ) • generatorApex η ≠ -generatorBase := by
  have ht : dotProduct plusC (apexC η) = 2 := by
    simp only [apexC, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm plusC minusC, dotProduct_comm plusC middleC]
    have h1 : dotProduct plusC plusC = 2 := by
      rw [dot_plus, plus_coords.1, plus_coords.2.2.2]
      norm_num
    have h2 : dotProduct minusC plusC = 0 := by
      rw [dot_plus, minus_coords.1, minus_coords.2.2.2]
      norm_num
    have h3 : dotProduct middleC plusC = 0 := by
      rw [dot_plus, middle_coords.1, middle_coords.2.2.2]
      norm_num
    rw [h1, h2, h3]
    ring
  have hb : dotProduct plusC baseC = 0 := by
    rw [dot_base, plus_coords.2.1, plus_coords.2.2.1, sub_self]
  let l : X →L[ℝ] ℝ := (innerSL ℝ (ec plusC)).comp (contactCoordinates : X →L[ℝ] Y)
  have hEval (x : X) : l (generatorFrame x) = dotProduct plusC x := by
    change ⟪ec plusC, contactCoordinates (generatorFrame x)⟫_ℝ = _
    rw [contactCoordinates_apply, carterComponents_F, ← dot_ec]
  have hv : l generatorBase = 0 := (hEval baseC).trans hb
  have hw : l (generatorApex η) = 2 := (hEval (apexC η)).trans ht
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrArg l h
    rw [hw, map_zero] at hh
    norm_num at hh
  · intro h
    have hh := congrArg l h
    rw [map_smul, hv, hw] at hh
    norm_num [smul_eq_mul] at hh
  · intro h
    have hh := congrArg l h
    rw [map_smul, map_neg, hv, hw] at hh
    norm_num [smul_eq_mul] at hh

private noncomputable def normalCoeffs (q m : X) : X :=
  m ᵥ* ((carter testPoint)ᵀ * metric testPoint * carter q)

private noncomputable def normalLength (q m : X) : ℝ :=
  Real.sqrt (dotProduct (normalCoeffs q m) (normalCoeffs q m))

private noncomputable def unitCarterNormal (q m : X) : X :=
  (normalLength q m)⁻¹ • normalCoeffs q m

private theorem coeffs_at_base (m : X) : normalCoeffs testPoint m = m := by
  rw [normalCoeffs, carter_gram test_exterior, Matrix.vecMul_one]

private theorem normal_at_base {m : X} (hm : m ∈ unitDirections) : unitCarterNormal testPoint m = m := by
  have he : dotProduct m m = 1 := hm
  simp only [unitCarterNormal, normalLength, coeffs_at_base, he, Real.sqrt_one, inv_one, one_smul]

private theorem normalCoeffs_pair {q : X} (hq : Exterior q) (m w : X) :
    dotProduct (normalCoeffs q m) (carterComponents q w) =
      dotProduct m (carterComponents testPoint w) := by
  rw [normalCoeffs, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, carter_components_map hq]
  rfl

private theorem dot_continuous : Continuous (fun z : X × X => dotProduct z.1 z.2) := by
  unfold dotProduct
  fun_prop

private theorem carterNormal_continuousAt {m : X} (hm : m ∈ unitDirections) :
    ContinuousAt (fun z : X × X => unitCarterNormal z.1 z.2) (testPoint, m) := by
  have ha : ContinuousAt (fun z : X × X => normalCoeffs z.1 z.2) (testPoint, m) := by
    apply continuousAt_pi'
    intro i
    have hc (j k : I) : ContinuousAt (fun z : X × X => carter z.1 j k) (testPoint,m) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun q : X => carter q j k) (x := (testPoint,m))
        (carter_entry_continuousAt test_exterior j k) continuousAt_fst
    dsimp only [normalCoeffs, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_four]
    fun_prop
  have hd := dot_continuous.continuousAt.comp (ha.prodMk ha)
  have hlen : ContinuousAt (fun z : X × X => normalLength z.1 z.2) (testPoint,m) :=
    Real.continuous_sqrt.continuousAt.comp hd
  have he : normalLength testPoint m = 1 := by
    simp only [normalLength, coeffs_at_base, show dotProduct m m = 1 from hm, Real.sqrt_one]
  exact (hlen.inv₀ (by exact he.trans_ne one_ne_zero)).smul ha

private theorem normalized_contact {q m : X} (hq : Exterior q) (hm : m ∈ unitDirections) :
    let n := unitCarterNormal q m
    let N := carter q *ᵥ n
    dotProduct n n = 1 ∧
      ∀ w, metricPairing metric q N w =
        (normalLength q m)⁻¹ * ⟪ec m, contactCoordinates w⟫_ℝ := by
  have hs : 0 < dotProduct (normalCoeffs q m) (normalCoeffs q m) := by
    rw [dot_ec, real_inner_self_eq_norm_sq]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hz
    have hraw : normalCoeffs q m = 0 := ec.injective (hz.trans ec.map_zero.symm)
    have h := normalCoeffs_pair hq m (generatorFrame m)
    rw [hraw, zero_dotProduct, carterComponents_F, show dotProduct m m = 1 from hm] at h
    exact zero_ne_one h
  have hL : 0 < normalLength q m := Real.sqrt_pos.mpr hs
  have hsq : normalLength q m ^ 2 = dotProduct (normalCoeffs q m) (normalCoeffs q m) :=
    Real.sq_sqrt hs.le
  refine ⟨?_, fun w => ?_⟩
  · change dotProduct (unitCarterNormal q m) (unitCarterNormal q m) = 1
    rw [unitCarterNormal, smul_dotProduct, dotProduct_smul, ← hsq]
    simp only [smul_eq_mul]
    field_simp
    ring
  · conv_lhs => rw [← carter_components_map hq w, carter_pairing hq]
    rw [unitCarterNormal, smul_dotProduct, smul_eq_mul, normalCoeffs_pair hq,
      contactCoordinates_apply, ← dot_ec]

private theorem positive_normalLength {q m : X} (hq : Exterior q) (hm : m ∈ unitDirections) :
    0 < normalLength q m := by
  have h : dotProduct (unitCarterNormal q m) (unitCarterNormal q m) = 1 :=
    (normalized_contact hq hm).1
  have hn : 0 ≤ normalLength q m := Real.sqrt_nonneg _
  apply lt_of_le_of_ne hn
  intro he
  simp only [unitCarterNormal, ← he, inv_zero, zero_smul, zero_dotProduct] at h
  exact zero_ne_one h

/-- At a nearby point, a coordinate unit support nearly orthogonal to the
generator plane has its Riemannian unit normal in the uniform exclusion set. -/
private theorem eventually_nearby_carter_normal (η : ℝ) {N : Set X} (hN : IsOpen N)
    (hplane : ∀ n ∈ unitDirections, dotProduct n baseC = 0 → dotProduct n (apexC η) = 0 → n ∈ N) :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 (testPoint, (0, 0)),
      ∀ m ∈ unitDirections, |dotProduct m baseC| ≤ z.2.1 →
        |dotProduct m (apexC η)| ≤ z.2.2 → unitCarterNormal z.1 m ∈ N := by
  let P := X × (ℝ × ℝ)
  let z₀ : P := (testPoint, (0, 0))
  let Good : Set (P × X) := {z | unitCarterNormal z.1.1 z.2 ∈ N ∨
    z.1.2.1 < |dotProduct z.2 baseC| ∨ z.1.2.2 < |dotProduct z.2 (apexC η)|}
  have hG : {z₀} ×ˢ unitDirections ⊆ interior Good := by
    rintro ⟨z, m⟩ ⟨hz, hm⟩
    have hz' : z = z₀ := hz
    subst z
    apply mem_interior_iff_mem_nhds.mpr
    have hC (w : X) : Continuous (fun p : P × X => |dotProduct p.2 w|) :=
      (dot_continuous.comp (continuous_snd.prodMk continuous_const)).abs
    by_cases h₁ : dotProduct m baseC = 0
    · by_cases h₂ : dotProduct m (apexC η) = 0
      · have hpr : ContinuousAt (fun p : P × X => (p.1.1, p.2)) (z₀,m) :=
          (continuous_fst.fst.prodMk continuous_snd).continuousAt
        have hd : ContinuousAt (fun p : P × X => unitCarterNormal p.1.1 p.2) (z₀,m) :=
          ContinuousAt.comp (f := fun p : P × X => (p.1.1, p.2)) (g := fun q : X × X =>
            unitCarterNormal q.1 q.2) (x := (z₀,m)) (carterNormal_continuousAt hm) hpr
        have he : unitCarterNormal testPoint m ∈ N := normal_at_base hm ▸ hplane m hm h₁ h₂
        have hE : ∀ᶠ p : P × X in 𝓝 (z₀,m), unitCarterNormal p.1.1 p.2 ∈ N :=
          hd.preimage_mem_nhds (hN.mem_nhds he)
        exact hE.mono fun _ h => Or.inl h
      · have hpos : (z₀, m).1.2.2 < |dotProduct (z₀,m).2 (apexC η)| := abs_pos.mpr h₂
        exact ((continuous_fst.snd.snd.continuousAt).eventually_lt (hC _).continuousAt hpos).mono
          fun _ h => Or.inr (Or.inr h)
    · have hpos : (z₀, m).1.2.1 < |dotProduct (z₀,m).2 baseC| := abs_pos.mpr h₁
      exact ((continuous_fst.snd.fst.continuousAt).eventually_lt (hC _).continuousAt hpos).mono
        fun _ h => Or.inr (Or.inl h)
  obtain ⟨U, V, hU, _, hU₀, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton compact_unitDirections isOpen_interior hG
  change ∀ᶠ z : P in 𝓝 z₀, _
  filter_upwards [hU.mem_nhds (hU₀ (mem_singleton z₀))] with z hz
  intro m hm h₁ h₂
  have h : (z,m) ∈ Good := interior_subset (hUV ⟨hz, hV hm⟩)
  rcases h with h | h | h
  · exact h
  · exact (not_lt_of_ge h₁ h).elim
  · exact (not_lt_of_ge h₂ h).elim

open NormalChartLength AmbientChartDistance GaussLemma CurvedNormalChart

private theorem exterior_open : IsOpen (setOf Exterior) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact exterior_near hx

/-- Kerr's metric on the exterior domain, in the constant Euclidean
realization that is orthonormal at the test point. -/
noncomputable def kerrLengthConnection : MetricConnection Y :=
  euclideanCoordinateConnectionIn metric (setOf Exterior) exterior_open
    (fun _ hx => metric_posDef hx)
    (fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num))
    contactCoordinates.symm

/-- A Kerr segment minimizes length in the exterior chart, and its
endpoint-parametrized geodesic is unique among minimizers. -/
def IsKerrMinimizingSegment
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (ab : X × X) : Prop :=
  let m := kerrLengthConnection
  let e := contactCoordinates
  ∃ γ : ChartCurve m.domain (e ab.1) (e ab.2),
    ab ∈ g.segmentDomain ∧ EqOn (fun t => e.symm (γ.pos t)) (g.segment ab) (Icc 0 (1 : ℝ)) ∧
      γ.length m.g = piecewiseLengthDistance m.g m.domain (e ab.1) (e ab.2) ∧
      ∀ W : ChartCurve m.domain (e ab.1) (e ab.2),
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
          (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
        W.length m.g = piecewiseLengthDistance m.g m.domain (e ab.1) (e ab.2) →
        EqOn (fun t => e.symm (W.pos t)) (g.segment ab) (Icc 0 (1 : ℝ))

set_option maxHeartbeats 1600000 in
theorem eventually_kerr_segment_minimizes
    (s : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∀ᶠ ab in 𝓝 (testPoint, testPoint), IsKerrMinimizingSegment s ab := by
  let e := contactCoordinates.symm
  let p := contactCoordinates testPoint
  have hp : e p ∈ setOf Exterior := by simpa [e, p] using test_exterior
  let pd : ∀ x ∈ setOf Exterior, (metric x).PosDef := fun _ hx => metric_posDef hx
  let dm : ∀ x ∈ setOf Exterior, ∀ i j, DifferentiableAt ℝ (fun y => metric y i j) x :=
    fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num)
  have h₃ : ∀ i j, ContDiffAt ℝ 3 (fun x => metric x i j) (e p) :=
    fun i j => metric_smooth hp i j 3
  have hinner (u v : Y) : metricPairing metric (e p) (e u) (e v) = ⟪u, v⟫_ℝ := by
    have hbase : e p = testPoint := contactCoordinates.symm_apply_apply _
    have he (w : Y) : e w = carter testPoint *ᵥ ec.symm w := rfl
    rw [hbase, he u, he v, carter_pairing test_exterior, dot_ec, ec.apply_symm_apply, ec.apply_symm_apply]
  obtain ⟨hΓ, hdom, hp', hpos, hI⟩ :=
    euclideanCoordinateConnectionIn_normal_hypotheses exterior_open pd dm e hp h₃ hinner
  obtain ⟨j⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num :
    (1 : WithTop ℕ∞) ≤ 2))
  have hΓ₁ : ContDiffAt ℝ 1 (metricChristoffel metric) testPoint :=
    metricChristoffel_contDiffAt_succ (metric_posDef test_exterior)
      (fun i j => metric_smooth test_exterior i j _)
  have ha := euclidean_short_segments_agree_in exterior_open pd dm e hΓ₁ s j
  have hm := eventually_segment_minimizes j hΓ hdom hp' hpos
    (fun v => (hI v v).trans (real_inner_self_eq_norm_sq v))
  have helim : Tendsto (fun ab : X × X => (contactCoordinates ab.1, contactCoordinates ab.2))
      (𝓝 (testPoint, testPoint)) (𝓝 (p,p)) :=
    ((contactCoordinates.continuous.comp continuous_fst).prodMk
      (contactCoordinates.continuous.comp continuous_snd)).continuousAt.tendsto
  filter_upwards [ha, helim.eventually hm] with ab hab hmin
  obtain ⟨γ, _, hγ, hlen, _, huniq⟩ := hmin
  have hposγ : EqOn (fun t => e (γ.pos t)) (s.segment ab) (Icc 0 (1 : ℝ)) :=
    fun t ht => by rw [hγ]; exact hab.2.2 t ht
  refine ⟨γ, hab.1, hposγ, hlen, fun W hW hWlen t ht => ?_⟩
  have hWγ := huniq W hW (hWlen.trans hlen.symm) ht
  exact (congrArg e hWγ).trans (hposγ ht)

private theorem eventually_small {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, K * r < δ := by
  have hc : Continuous (fun r : ℝ => K * r) := continuous_const.mul continuous_id
  have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
  rw [mul_zero] at ht
  exact (ht.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds

/-- The actual Kerr exponential applied to the opposite base velocities and the tilted apex. -/
noncomputable def kerrTriangle
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (r η : ℝ) : Set X :=
  {g.endpoint (testPoint, (-r) • generatorBase), g.endpoint (testPoint, r • generatorBase),
    g.endpoint (testPoint, r • generatorApex η)}


private def KerrChordForcesStationary
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (N : Set X) (z : X × X) : Prop :=
  ∀ K : Set X,
    (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ K) →
    (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ K) →
    (g.path z 0).1 ≠ (g.path z 1).1 →
    ∀ a ∈ Ioo (0 : ℝ) 1, ∀ n ∈ N,
      let q := (g.path z a).1
      let normal := carter q *ᵥ n
      dotProduct n n = 1 →
      tangentCone K q = {w | 0 ≤ metricPairing metric q normal w} →
      stationaryPair q normal = 0

private theorem kerr_segment_avoids_contact
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    {N K : Set X} {ab : X × X} {q n : X}
    (hlocal : KerrChordForcesStationary g N (g.endpointChart.symm ab))
    (hseg : ∀ c ∈ g.segmentDomain, c.1 ∈ K → c.2 ∈ K →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment c t ∈ K)
    (hab : ab ∈ g.segmentDomain) (h₁ : ab.1 ∈ K) (h₂ : ab.2 ∈ K) (hne : ab.1 ≠ ab.2)
    (hnN : n ∈ N) (hn : dotProduct n n = 1)
    (hcone : tangentCone K q = {w | 0 ≤ metricPairing metric q (carter q *ᵥ n) w})
    (hsign : stationaryPair q (carter q *ᵥ n) < 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    g.segment ab t ≠ q := by
  let z := g.endpointChart.symm ab
  have hpath : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ K := hseg ab hab h₁ h₂
  have hne' : (g.path z 0).1 ≠ (g.path z 1).1 := by
    change g.segment ab 0 ≠ g.segment ab 1
    rwa [g.segment_zero hab, g.segment_one hab]
  intro he
  have hh : (g.path z t).1 = q := he
  have hz := hlocal K hseg hpath hne' t ht n hnN
  change dotProduct n n = 1 → tangentCone K (g.path z t).1 =
    {w | 0 ≤ metricPairing metric (g.path z t).1 (carter (g.path z t).1 *ᵥ n) w} → _ at hz
  rw [hh] at hz
  exact hsign.ne (hz hn hcone)

private noncomputable def baseScale : ℝ := (Real.sqrt 2)⁻¹
private noncomputable def apexScale (η : ℝ) : ℝ := (Real.sqrt (2 + 4 * η ^ 2))⁻¹
noncomputable def unitBase : X := baseScale • generatorBase
noncomputable def unitApex (η : ℝ) : X := apexScale η • generatorApex η

private theorem baseScale_pos : 0 < baseScale := by unfold baseScale; positivity
private theorem apexScale_pos (η : ℝ) : 0 < apexScale η := by unfold apexScale; positivity

private theorem generator_dot (u v : X) :
    metricPairing metric testPoint (generatorFrame u) (generatorFrame v) = dotProduct u v := by
  exact carter_pairing test_exterior u v

theorem unit_generators (η : ℝ) :
    metricPairing metric testPoint unitBase unitBase = 1 ∧
    metricPairing metric testPoint (unitApex η) (unitApex η) = 1 ∧
    metricPairing metric testPoint (unitApex η) unitBase = 0 := by
  have h1 : dotProduct baseC baseC = 2 := by
    rw [dot_base]
    change (1 : ℝ) - (-1) = 2
    norm_num
  have h2 : dotProduct (apexC η) (apexC η) = 2 + 4 * η ^ 2 := by
    simp [dotProduct, Fin.sum_univ_four, apexC, plusC, minusC, middleC,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 : dotProduct (apexC η) baseC = 0 := by
    rw [dot_base]
    change (0 + η * 0 + η * 1) - (0 + η * 0 + η * 1) = 0
    ring
  have h0 : 0 < 2 + 4 * η ^ 2 := by positivity
  have hs1 : baseScale ^ 2 * 2 = 1 := by
    unfold baseScale
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs2 : apexScale η ^ 2 * (2 + 4 * η ^ 2) = 1 := by
    unfold apexScale
    rw [inv_pow, Real.sq_sqrt h0.le]
    exact inv_mul_cancel₀ h0.ne'
  have hp (a b : ℝ) (u v : X) :
      metricPairing metric testPoint (a • generatorFrame u) (b • generatorFrame v) =
        (a * b) * dotProduct u v := by
    change metricPairing metric testPoint (a • (carter testPoint *ᵥ u))
      (b • (carter testPoint *ᵥ v)) = _
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, carter_pairing test_exterior,
      smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change metricPairing metric testPoint (baseScale • generatorFrame baseC)
      (baseScale • generatorFrame baseC) = 1
    rw [hp, h1]
    nlinarith only [hs1]
  · change metricPairing metric testPoint (apexScale η • generatorFrame (apexC η))
      (apexScale η • generatorFrame (apexC η)) = 1
    rw [hp, h2]
    nlinarith only [hs2]
  · change metricPairing metric testPoint (apexScale η • generatorFrame (apexC η))
      (baseScale • generatorFrame baseC) = 0
    rw [hp, h3, mul_zero]

private theorem unit_separation (η : ℝ) :
    unitApex η ≠ 0 ∧ (1 / 3 : ℝ) • unitApex η ≠ unitBase ∧
      (1 / 3 : ℝ) • unitApex η ≠ -unitBase := by
  -- The plus-coordinate distinguishes the two directions.
  have hv : metricPairing metric testPoint (generatorFrame plusC) unitBase = 0 := by
    rw [unitBase]
    change metricPairing metric testPoint (carter testPoint *ᵥ plusC)
      (baseScale • (carter testPoint *ᵥ baseC)) = _
    rw [← Matrix.mulVec_smul, carter_pairing test_exterior, dotProduct_smul]
    have : dotProduct plusC baseC = 0 := by
      rw [dot_base]
      change 0 - 0 = (0 : ℝ)
      norm_num
    simp [this]
  have hw : metricPairing metric testPoint (generatorFrame plusC) (unitApex η) =
      apexScale η * 2 := by
    change metricPairing metric testPoint (carter testPoint *ᵥ plusC)
      (apexScale η • (carter testPoint *ᵥ apexC η)) = _
    rw [← Matrix.mulVec_smul, carter_pairing test_exterior, dotProduct_smul]
    have : dotProduct plusC (apexC η) = 2 := by
      simp [dotProduct, Fin.sum_univ_four, plusC, minusC, middleC, apexC,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    rfl
  let l : X →L[ℝ] ℝ := metricPairing metric testPoint (generatorFrame plusC)
  have hz : l 0 = 0 := by simp [l, metricPairing]
  have hm (c : ℝ) (x : X) : l (c • x) = c * l x := by
    exact (map_smul l c x).trans (by rfl)
  have hn (x : X) : l (-x) = -l x := by
    simpa using hm (-1) x
  change l unitBase = 0 at hv
  change l (unitApex η) = _ at hw
  have hpos : 0 < l (unitApex η) := hw ▸ mul_pos (apexScale_pos η) (by norm_num)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hz] at hpos
    exact lt_irrefl _ hpos
  · have he := congrArg l h
    rw [hm, hv] at he
    linarith
  · have he := congrArg l h
    rw [hm, hn, hv] at he
    linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10500000 in
/-- In the actual short-geodesic chart of the Kerr metric, a normalized generator plane
gives sufficiently small three-point hulls with a missing regular contact.
The unit Kerr support at that contact has strictly negative stationary pairing. -/
theorem eventually_kerr_unit_hull_missing_contact
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∃ η : ℝ, η ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g {g.endpoint (testPoint, (-r) • unitBase),
          g.endpoint (testPoint, r • unitBase), g.endpoint (testPoint, r • unitApex η)}
      let Q := closure H
      IsCompact Q ∧ (interior Q).Nonempty ∧
      (∀ a ∈ Q, ∀ b ∈ Q, IsKerrMinimizingSegment g (a,b)) ∧
      ∃ q ∈ frontier Q, q ∉ H ∧ Exterior q ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q) ∧
        ∃ n : X, dotProduct n n = 1 ∧
        stationaryPair q (carter q *ᵥ n) < 0 ∧
        tangentCone Q q = {w | 0 ≤ metricPairing metric q (carter q *ᵥ n) w} := by
  let Γ := metricChristoffel metric
  let Γ₀ : X → X →L[ℝ] X →L[ℝ] X := fun x => Γ (x + testPoint)
  let s : ShortExponential (christoffelAcceleration Γ₀) (0 : X) := g.center
  let shift : X ≃ₜ X := Homeomorph.addRight testPoint
  let e := contactCoordinates
  obtain ⟨N, hN, hbalanced, hchord⟩ := eventually_no_supportedChord_of_stationary_transverse g
  have htestChord : ∀ᶠ z in 𝓝 (testPoint, (0 : X)), KerrChordForcesStationary g N z := hchord
  obtain ⟨η, hη, hdl, hplane⟩ := exists_kerr_generator_plane hN hbalanced
  refine ⟨η, hη, ?_⟩
  let v := unitBase
  let w := unitApex η
  let d := axis (0 : I)
  let l := contactSlab η
  have hΓ : ContDiffAt ℝ 2 Γ testPoint :=
    metricChristoffel_contDiffAt_succ (metric_posDef test_exterior)
      (fun i j => metric_smooth test_exterior i j _)
  have hshift : ContDiffAt ℝ 2 (fun x : X => x + testPoint) 0 :=
    contDiff_id.contDiffAt.add contDiff_const.contDiffAt
  have hΓ₀ : ContDiffAt ℝ 2 Γ₀ 0 := by
    change ContDiffAt ℝ 2 (Γ ∘ (fun x : X => x + testPoint)) 0
    exact ContDiffAt.comp (F := X) (G := X →L[ℝ] X →L[ℝ] X) 0
      (show ContDiffAt ℝ 2 Γ ((0 : X) + testPoint) by rwa [zero_add]) hshift
  have hτ : Tendsto (fun x : X => x + testPoint) (𝓝 0) (𝓝 testPoint) := by
    have hc : Continuous (fun x : X => x + testPoint) := continuous_id.add continuous_const
    simpa only [zero_add] using hc.continuousAt (x := (0 : X)).tendsto
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ₀ x a b = Γ₀ x b a :=
    (hτ.eventually (exterior_near test_exterior)).mono fun x hx => christoffel_symmetric hx
  have hv : l v = 0 := by
    have hh : l generatorBase = 0 := by
      change contactSlab η (generatorFrame baseC) = 0
      rw [slab_apply, carterComponents_F]
      exact (generator_transverse_equations η).1
    change l (baseScale • generatorBase) = 0
    rw [map_smul, hh, smul_zero]
  have hw : l w = 0 := by
    have hh : l (generatorApex η) = 0 := by
      change contactSlab η (generatorFrame (apexC η)) = 0
      rw [slab_apply, carterComponents_F]
      exact (generator_transverse_equations η).2
    change l (apexScale η • generatorApex η) = 0
    rw [map_smul, hh, smul_zero]
  have hd : 0 < l d := by rw [show l d = _ from slab_apply η d]; exact hdl
  have hSpan (S : Submodule ℝ X) (h₁ : v ∈ S) (h₂ : w ∈ S)
      (hj : MapsTo (curvatureOperator Γ₀ 0 v) S S) : S = ⊤ := by
    rw [ShortExponential.center_christoffel_curvature
      (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) v] at hj
    have hv' : generatorBase ∈ S := by
      have := S.smul_mem baseScale⁻¹ h₁
      simpa only [v, unitBase, smul_smul, inv_mul_cancel₀ baseScale_pos.ne', one_smul] using this
    have hw' : generatorApex η ∈ S := by
      have := S.smul_mem (apexScale η)⁻¹ h₂
      simpa only [w, unitApex, smul_smul, inv_mul_cancel₀ (apexScale_pos η).ne', one_smul] using this
    apply kerr_generator_plane_spans hη S hv' hw'
    intro u hu
    have hh := hj hu
    change CovariantJacobi.curvature (metricChristoffel metric) testPoint
      (baseScale • generatorBase) u ∈ S at hh
    rw [curvature_smul] at hh
    have hh' := S.smul_mem (baseScale ^ 2)⁻¹ hh
    change CovariantJacobi.curvature (metricChristoffel metric) testPoint generatorBase u ∈ S
    simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ baseScale_pos.ne'), one_smul] using hh'
  obtain ⟨K, hK, C, hC, hcontact⟩ :=
    eventually_radialTriangle_transverse_contact s hΓ₀ hsym e v w d l hv hw hd hSpan
  obtain ⟨J, hJ, htest⟩ := eventually_radialTriangle_support_bounds e s hΓ₀ v w hK hC
    (hcontact.mono fun _ h => h.2.2.1)
  have ⟨hwn, hvp, hvm⟩ := unit_separation η
  have haway := eventually_radialTriangle_centroid_away s hΓ₀ v w hwn hvp hvm hC
  have hMove : Tendsto (fun ab : X × X => ab + (testPoint, testPoint))
      (𝓝 ((0 : X), (0 : X))) (𝓝 (testPoint, testPoint)) := by
    have hc : Continuous (fun ab : X × X => ab + (testPoint, testPoint)) :=
      continuous_id.add continuous_const
    simpa only [Prod.mk_add_mk, zero_add] using hc.continuousAt (x := ((0 : X), (0 : X))).tendsto
  have hRest : Tendsto g.endpointChart.symm (𝓝 (testPoint,testPoint))
      (𝓝 (testPoint, (0 : X))) := by
    have h := (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at he
    rwa [he] at h
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (g.eventually_center_segments.and (((hRest.comp hMove).eventually htestChord).and
      (hMove.eventually (eventually_kerr_segment_minimizes g))))
  have hInt := eventually_radialTriangle_interior s hΓ₀ hsym v w hSpan e
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_nearby_carter_normal η hN hplane)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (exterior_near test_exterior)
  let L := max (baseScale)⁻¹ (apexScale η)⁻¹ * J
  have hL : 0 ≤ L := mul_nonneg (le_max_of_le_left (inv_nonneg.mpr baseScale_pos.le)) hJ
  filter_upwards [self_mem_nhdsWithin, hcontact, hInt, htest, haway, eventually_small hδ K,
    eventually_small hρ K, eventually_small hρ L, eventually_small hε K] with r hr hc hi ht ha
    hrδ hrρ hrJ hrε
  let G := radialTriangle s r v w
  let H := shortHull s G
  let Q := closure H
  let Q' := e '' Q
  let Hₐ := shortHull g {g.endpoint (testPoint, (-r) • unitBase),
      g.endpoint (testPoint, r • unitBase), g.endpoint (testPoint, r • unitApex η)}
  let Qₐ := closure Hₐ
  obtain ⟨hc, hseg, hbnd, Qc, hQc, ν, hν, hcentroid, hnegative, hcone, hlog⟩ := hc
  let x := e.symm Qc
  let q := x + testPoint
  have hQcQ : Qc ∈ Q' := by
    have hclose : IsClosed Q' := (hc.image e.continuous).isClosed
    have hx : Qc ∈ closure Q' := hQc.1
    rwa [hclose.closure_eq] at hx
  have hxQ : x ∈ Q := by
    obtain ⟨y, hy, he⟩ := hQcQ
    simpa only [x, ← he, e.symm_apply_apply] using hy
  have hex : Exterior q := by
    apply hεsub
    have h := (hbnd x hxQ).trans_lt hrε
    simpa only [q, mem_ball, dist_eq_norm, add_sub_cancel_right] using h
  have hsupp (a : X) (hA : a ∈ G) : 0 ≤ ⟪ν, e (pairLog s x a)⟫_ℝ := by
    have hAQ := subset_closure (subset_shortHull s G hA)
    have hlogA : e (pairLog s x a) ∈ tangentCone Q' Qc := by
      rw [hlog]
      exact subset_closure ⟨e a, ⟨a, hAQ, rfl⟩, 1, zero_le_one, by
        simp only [x, e.symm_apply_apply, one_smul]⟩
    rwa [hcone] at hlogA
  obtain ⟨hsv, hsw⟩ := ht x hxQ ν hν.le hcentroid hsupp
  let m := ec.symm ν
  have hm : m ∈ unitDirections := by
    change dotProduct m m = 1
    rw [dot_ec, show ec m = ν from ec.apply_symm_apply ν, real_inner_self_eq_norm_sq, hν, one_pow]
  have hsv₀ : baseScale * |dotProduct m baseC| ≤ J * r := by
    simpa only [dot_ec, show ec m = ν from ec.apply_symm_apply ν,
      show e v = baseScale • ec baseC from by
        change contactCoordinates (baseScale • generatorFrame baseC) = _
        rw [map_smul, contactCoordinates_apply, carterComponents_F],
      real_inner_smul_right, abs_mul, abs_of_pos baseScale_pos] using hsv
  have hsw₀ : apexScale η * |dotProduct m (apexC η)| ≤ J * r := by
    simpa only [dot_ec, show ec m = ν from ec.apply_symm_apply ν,
      show e w = apexScale η • ec (apexC η) from by
        change contactCoordinates (apexScale η • generatorFrame (apexC η)) = _
        rw [map_smul, contactCoordinates_apply, carterComponents_F],
      real_inner_smul_right, abs_mul, abs_of_pos (apexScale_pos η)] using hsw
  have hsv' : |dotProduct m baseC| ≤ L * r := by
    have hh := (le_div_iff₀ baseScale_pos).mpr (by simpa only [mul_comm baseScale] using hsv₀)
    dsimp [L]
    calc
      _ ≤ (J * r) / baseScale := hh
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        calc
          J * r * baseScale⁻¹ = baseScale⁻¹ * J * r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ) (le_of_lt (show 0 < r from hr))
  have hsw' : |dotProduct m (apexC η)| ≤ L * r := by
    have hh := (le_div_iff₀ (apexScale_pos η)).mpr (by simpa only [mul_comm (apexScale η)] using hsw₀)
    dsimp [L]
    calc
      _ ≤ (J * r) / apexScale η := hh
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        calc
          J * r * (apexScale η)⁻¹ = (apexScale η)⁻¹ * J * r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ) (le_of_lt (show 0 < r from hr))
  have hnN : unitCarterNormal q m ∈ N := by
    apply (hρsub (show (q, (L * r, L * r)) ∈ ball (testPoint, ((0 : ℝ), (0 : ℝ))) ρ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      have hq' := (hbnd x hxQ).trans_lt hrρ
      have hJr : 0 ≤ L * r := mul_nonneg hL (le_of_lt (show 0 < r from hr))
      exact ⟨by simpa only [q, dist_eq_norm, add_sub_cancel_right] using hq',
        by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hJr] using And.intro hrJ hrJ⟩)) m hm hsv' hsw'
  let n := unitCarterNormal q m
  obtain ⟨hn, hpair⟩ := normalized_contact hex hm
  have hlen : 0 < (normalLength q m)⁻¹ := inv_pos.mpr (positive_normalLength hex hm)
  have hsign : stationaryPair q (carter q *ᵥ n) < 0 := by
    rw [stationaryPair, hpair d, show ec m = ν from ec.apply_symm_apply ν]
    exact mul_neg_of_pos_of_neg hlen hnegative
  have hnear (a b : X) (hA : a ∈ Q) (hB : b ∈ Q) :=
    hδsub (show (a,b) ∈ ball ((0 : X), (0 : X)) δ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [dist_zero_right] using (hbnd a hA).trans_lt hrδ,
        by simpa only [dist_zero_right] using (hbnd b hB).trans_lt hrδ⟩)
  have hG : shift '' G = {g.endpoint (testPoint, (-r) • unitBase),
      g.endpoint (testPoint, r • unitBase), g.endpoint (testPoint, r • unitApex η)} := by
    simp only [G, radialTriangle, Set.image_insert_eq, Set.image_singleton]
    have he (u : X) : shift (s.endpoint (0,u)) = g.endpoint (testPoint,u) :=
      g.center_radial_endpoint u
    rw [he, he, he]
  have hH : shift '' H = Hₐ := by
    change shift '' shortHull s G = shortHull g _
    rw [← hG]
    apply shortHull_image_of_segment_map
    intro a hA b hB
    obtain ⟨hS, hG, _, he⟩ := (hnear a b (subset_closure hA) (subset_closure hB)).1
    exact ⟨hS, hG, fun t _ => he t⟩
  have hQ : shift '' Q = Qₐ := (shift.image_closure H).trans (congrArg closure hH)
  have hQAseg : ∀ ab ∈ g.segmentDomain, ab.1 ∈ Qₐ → ab.2 ∈ Qₐ →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Qₐ := by
    intro ab _ hA hB t hT
    rw [← hQ] at hA hB ⊢
    obtain ⟨a, ha, heA⟩ := hA
    obtain ⟨b, hb, heB⟩ := hB
    have he : ab = (a,b) + (testPoint,testPoint) := Prod.ext heA.symm heB.symm
    rw [he, (hnear a b ha hb).1.2.2.2 t]
    exact mem_image_of_mem shift ((hseg (a,b) ha hb).2 t hT)
  have hconeQ : tangentCone Qₐ q = {u | 0 ≤ metricPairing metric q (carter q *ᵥ n) u} := by
    rw [← hQ]
    change tangentCone ((fun z => z + testPoint) '' Q) (x + testPoint) = _
    rw [tangentCone_translate Q x testPoint]
    have hEq := GibbonsHawkingFamily.tangentCone_image e Q x
    rw [show e x = Qc from e.apply_symm_apply Qc, hcone] at hEq
    ext u
    have hmem : u ∈ tangentCone Q x ↔ e u ∈ e '' tangentCone Q x :=
      ⟨mem_image_of_mem e, by rintro ⟨z, hz, he⟩; exact e.injective he ▸ hz⟩
    rw [hmem, ← hEq]
    change (0 ≤ ⟪ν, e u⟫_ℝ) ↔ 0 ≤ metricPairing metric q (carter q *ᵥ n) u
    rw [hpair, show ec m = ν from ec.apply_symm_apply ν, mul_nonneg_iff_of_pos_left hlen]
  have hNo (a : X) (hA : a ∈ Q) (b : X) (hB : b ∈ Q) (hab : a ≠ b) (t : ℝ)
      (ht : t ∈ Ioo (0 : ℝ) 1) : s.segment (a,b) t ≠ x := by
    let ab : X × X := (a,b) + (testPoint,testPoint)
    have hlocal := hnear a b hA hB
    have hdom : ab ∈ g.segmentDomain := hlocal.1.2.1
    have ha' : ab.1 ∈ Qₐ := by
      rw [← hQ]
      exact mem_image_of_mem shift hA
    have hb' : ab.2 ∈ Qₐ := by
      rw [← hQ]
      exact mem_image_of_mem shift hB
    have hne : ab.1 ≠ ab.2 := fun h => hab (add_right_cancel h)
    have hx' := kerr_segment_avoids_contact g hlocal.2.1 hQAseg hdom ha' hb' hne hnN hn
      hconeQ hsign t ht
    intro he
    exact hx' ((hlocal.1.2.2.2 t).trans (congrArg (fun c => c + testPoint) he))
  have hmiss : x ∉ H := GibbonsHawkingFamily.outside_hull_of_no_chord s G x
    (ha x hcentroid) (fun a hA b hB => (hseg (a,b) hA hB).1) hNo
  have hfr : x ∈ frontier Q := by
    have hF : Qc ∈ frontier (e.toHomeomorph '' Q) := hQc
    rw [← e.toHomeomorph.image_frontier Q] at hF
    obtain ⟨z, hz, heq⟩ := hF
    change e z = Qc at heq
    have hzx : z = x := e.injective (heq.trans (e.apply_symm_apply Qc).symm)
    exact hzx ▸ hz
  have hfq : q ∈ frontier Qₐ := by
    rw [← hQ, ← shift.image_frontier]
    exact mem_image_of_mem shift hfr
  have hnH : q ∉ Hₐ := by
    rw [← hH]
    rintro ⟨z, hz, he⟩
    exact hmiss (shift.injective (show shift z = shift x from he) ▸ hz)
  have hmin : ∀ a ∈ Qₐ, ∀ b ∈ Qₐ, IsKerrMinimizingSegment g (a,b) := by
    rw [← hQ]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hnear a b ha hb).2.2
  have hiₐ : (interior Qₐ).Nonempty := by
    rw [← hQ, ← shift.image_interior]
    exact hi.image _
  have hcompact : IsCompact Qₐ := by rw [← hQ]; exact hc.image shift.continuous
  have hNoₐ : ∀ a ∈ Qₐ, ∀ b ∈ Qₐ, a ≠ b →
      ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q := by
    rw [← hQ]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne t ht
    have hab : a ≠ b := fun he => hne (congrArg shift he)
    have he : g.segment (shift a, shift b) t = s.segment (a,b) t + testPoint :=
      (hnear a b ha hb).1.2.2.2 t
    rw [he]
    exact fun h => hNo a ha b hb hab t ht (add_right_cancel h)
  exact ⟨hcompact, hiₐ, hmin, q, hfq, hnH, hex, hNoₐ, n, hn, hsign, hconeQ⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10500000 in
/-- In the actual short-geodesic chart of the Kerr metric, a fixed generator plane
gives sufficiently small three-point hulls with a missing regular contact.
The unit Kerr support at that contact has strictly negative stationary pairing. -/
theorem eventually_kerr_hull_missing_contact
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∃ η : ℝ, η ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (kerrTriangle g r η)
      let Q := closure H
      IsCompact Q ∧ (interior Q).Nonempty ∧
      (∀ a ∈ Q, ∀ b ∈ Q, IsKerrMinimizingSegment g (a,b)) ∧
      ∃ q ∈ frontier Q, q ∉ H ∧ Exterior q ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q) ∧
        ∃ n : X, dotProduct n n = 1 ∧
        stationaryPair q (carter q *ᵥ n) < 0 ∧
        tangentCone Q q = {w | 0 ≤ metricPairing metric q (carter q *ᵥ n) w} := by
  let Γ := metricChristoffel metric
  let Γ₀ : X → X →L[ℝ] X →L[ℝ] X := fun x => Γ (x + testPoint)
  let s : ShortExponential (christoffelAcceleration Γ₀) (0 : X) := g.center
  let shift : X ≃ₜ X := Homeomorph.addRight testPoint
  let e := contactCoordinates
  obtain ⟨N, hN, hbalanced, hchord⟩ := eventually_no_supportedChord_of_stationary_transverse g
  have htestChord : ∀ᶠ z in 𝓝 (testPoint, (0 : X)), KerrChordForcesStationary g N z := hchord
  obtain ⟨η, hη, hdl, hplane⟩ := exists_kerr_generator_plane hN hbalanced
  refine ⟨η, hη, ?_⟩
  let v := generatorBase
  let w := generatorApex η
  let d := axis (0 : I)
  let l := contactSlab η
  have hΓ : ContDiffAt ℝ 2 Γ testPoint :=
    metricChristoffel_contDiffAt_succ (metric_posDef test_exterior)
      (fun i j => metric_smooth test_exterior i j _)
  have hshift : ContDiffAt ℝ 2 (fun x : X => x + testPoint) 0 :=
    contDiff_id.contDiffAt.add contDiff_const.contDiffAt
  have hΓ₀ : ContDiffAt ℝ 2 Γ₀ 0 := by
    change ContDiffAt ℝ 2 (Γ ∘ (fun x : X => x + testPoint)) 0
    exact ContDiffAt.comp (F := X) (G := X →L[ℝ] X →L[ℝ] X) 0
      (show ContDiffAt ℝ 2 Γ ((0 : X) + testPoint) by rwa [zero_add]) hshift
  have hτ : Tendsto (fun x : X => x + testPoint) (𝓝 0) (𝓝 testPoint) := by
    have hc : Continuous (fun x : X => x + testPoint) := continuous_id.add continuous_const
    simpa only [zero_add] using hc.continuousAt (x := (0 : X)).tendsto
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ₀ x a b = Γ₀ x b a :=
    (hτ.eventually (exterior_near test_exterior)).mono fun x hx => christoffel_symmetric hx
  have hv : l v = 0 := by
    change contactSlab η (generatorFrame baseC) = 0
    rw [slab_apply, carterComponents_F]
    exact (generator_transverse_equations η).1
  have hw : l w = 0 := by
    change contactSlab η (generatorFrame (apexC η)) = 0
    rw [slab_apply, carterComponents_F]
    exact (generator_transverse_equations η).2
  have hd : 0 < l d := by rw [show l d = _ from slab_apply η d]; exact hdl
  have hSpan (S : Submodule ℝ X) (h₁ : v ∈ S) (h₂ : w ∈ S)
      (hj : MapsTo (curvatureOperator Γ₀ 0 v) S S) : S = ⊤ := by
    rw [ShortExponential.center_christoffel_curvature
      (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) v] at hj
    exact kerr_generator_plane_spans hη S h₁ h₂ hj
  obtain ⟨K, hK, C, hC, hcontact⟩ :=
    eventually_radialTriangle_transverse_contact s hΓ₀ hsym e v w d l hv hw hd hSpan
  obtain ⟨J, hJ, htest⟩ := eventually_radialTriangle_support_bounds e s hΓ₀ v w hK hC
    (hcontact.mono fun _ h => h.2.2.1)
  have ⟨hwn, hvp, hvm⟩ := generator_separation η
  have haway := eventually_radialTriangle_centroid_away s hΓ₀ v w hwn hvp hvm hC
  have hMove : Tendsto (fun ab : X × X => ab + (testPoint, testPoint))
      (𝓝 ((0 : X), (0 : X))) (𝓝 (testPoint, testPoint)) := by
    have hc : Continuous (fun ab : X × X => ab + (testPoint, testPoint)) :=
      continuous_id.add continuous_const
    simpa only [Prod.mk_add_mk, zero_add] using hc.continuousAt (x := ((0 : X), (0 : X))).tendsto
  have hRest : Tendsto g.endpointChart.symm (𝓝 (testPoint,testPoint))
      (𝓝 (testPoint, (0 : X))) := by
    have h := (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at he
    rwa [he] at h
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (g.eventually_center_segments.and (((hRest.comp hMove).eventually htestChord).and
      (hMove.eventually (eventually_kerr_segment_minimizes g))))
  have hInt := eventually_radialTriangle_interior s hΓ₀ hsym v w hSpan e
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_nearby_carter_normal η hN hplane)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (exterior_near test_exterior)
  filter_upwards [self_mem_nhdsWithin, hcontact, hInt, htest, haway, eventually_small hδ K,
    eventually_small hρ K, eventually_small hρ J, eventually_small hε K] with r hr hc hi ht ha
    hrδ hrρ hrJ hrε
  let G := radialTriangle s r v w
  let H := shortHull s G
  let Q := closure H
  let Q' := e '' Q
  let Hₐ := shortHull g (kerrTriangle g r η)
  let Qₐ := closure Hₐ
  obtain ⟨hc, hseg, hbnd, Qc, hQc, ν, hν, hcentroid, hnegative, hcone, hlog⟩ := hc
  let x := e.symm Qc
  let q := x + testPoint
  have hQcQ : Qc ∈ Q' := by
    have hclose : IsClosed Q' := (hc.image e.continuous).isClosed
    have hx : Qc ∈ closure Q' := hQc.1
    rwa [hclose.closure_eq] at hx
  have hxQ : x ∈ Q := by
    obtain ⟨y, hy, he⟩ := hQcQ
    simpa only [x, ← he, e.symm_apply_apply] using hy
  have hex : Exterior q := by
    apply hεsub
    have h := (hbnd x hxQ).trans_lt hrε
    simpa only [q, mem_ball, dist_eq_norm, add_sub_cancel_right] using h
  have hsupp (a : X) (hA : a ∈ G) : 0 ≤ ⟪ν, e (pairLog s x a)⟫_ℝ := by
    have hAQ := subset_closure (subset_shortHull s G hA)
    have hlogA : e (pairLog s x a) ∈ tangentCone Q' Qc := by
      rw [hlog]
      exact subset_closure ⟨e a, ⟨a, hAQ, rfl⟩, 1, zero_le_one, by
        simp only [x, e.symm_apply_apply, one_smul]⟩
    rwa [hcone] at hlogA
  obtain ⟨hsv, hsw⟩ := ht x hxQ ν hν.le hcentroid hsupp
  let m := ec.symm ν
  have hm : m ∈ unitDirections := by
    change dotProduct m m = 1
    rw [dot_ec, show ec m = ν from ec.apply_symm_apply ν, real_inner_self_eq_norm_sq, hν, one_pow]
  have hsv' : |dotProduct m baseC| ≤ J * r := by
    simpa only [dot_ec, show ec m = ν from ec.apply_symm_apply ν,
      show e v = ec baseC from (contactCoordinates_apply v).trans (congrArg ec (carterComponents_F baseC))] using hsv
  have hsw' : |dotProduct m (apexC η)| ≤ J * r := by
    simpa only [dot_ec, show ec m = ν from ec.apply_symm_apply ν,
      show e w = ec (apexC η) from (contactCoordinates_apply w).trans (congrArg ec (carterComponents_F (apexC η)))] using hsw
  have hnN : unitCarterNormal q m ∈ N := by
    apply (hρsub (show (q, (J * r, J * r)) ∈ ball (testPoint, ((0 : ℝ), (0 : ℝ))) ρ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      have hq' := (hbnd x hxQ).trans_lt hrρ
      have hJr : 0 ≤ J * r := mul_nonneg hJ (le_of_lt (show 0 < r from hr))
      exact ⟨by simpa only [q, dist_eq_norm, add_sub_cancel_right] using hq',
        by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hJr] using And.intro hrJ hrJ⟩)) m hm hsv' hsw'
  let n := unitCarterNormal q m
  obtain ⟨hn, hpair⟩ := normalized_contact hex hm
  have hlen : 0 < (normalLength q m)⁻¹ := inv_pos.mpr (positive_normalLength hex hm)
  have hsign : stationaryPair q (carter q *ᵥ n) < 0 := by
    rw [stationaryPair, hpair d, show ec m = ν from ec.apply_symm_apply ν]
    exact mul_neg_of_pos_of_neg hlen hnegative
  have hnear (a b : X) (hA : a ∈ Q) (hB : b ∈ Q) :=
    hδsub (show (a,b) ∈ ball ((0 : X), (0 : X)) δ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [dist_zero_right] using (hbnd a hA).trans_lt hrδ,
        by simpa only [dist_zero_right] using (hbnd b hB).trans_lt hrδ⟩)
  have hG : shift '' G = kerrTriangle g r η := by
    simp only [G, radialTriangle, kerrTriangle, Set.image_insert_eq, Set.image_singleton]
    have he (u : X) : shift (s.endpoint (0,u)) = g.endpoint (testPoint,u) :=
      g.center_radial_endpoint u
    rw [he, he, he]
  have hH : shift '' H = Hₐ := by
    change shift '' shortHull s G = shortHull g (kerrTriangle g r η)
    rw [← hG]
    apply shortHull_image_of_segment_map
    intro a hA b hB
    obtain ⟨hS, hG, _, he⟩ := (hnear a b (subset_closure hA) (subset_closure hB)).1
    exact ⟨hS, hG, fun t _ => he t⟩
  have hQ : shift '' Q = Qₐ := (shift.image_closure H).trans (congrArg closure hH)
  have hQAseg : ∀ ab ∈ g.segmentDomain, ab.1 ∈ Qₐ → ab.2 ∈ Qₐ →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Qₐ := by
    intro ab _ hA hB t hT
    rw [← hQ] at hA hB ⊢
    obtain ⟨a, ha, heA⟩ := hA
    obtain ⟨b, hb, heB⟩ := hB
    have he : ab = (a,b) + (testPoint,testPoint) := Prod.ext heA.symm heB.symm
    rw [he, (hnear a b ha hb).1.2.2.2 t]
    exact mem_image_of_mem shift ((hseg (a,b) ha hb).2 t hT)
  have hconeQ : tangentCone Qₐ q = {u | 0 ≤ metricPairing metric q (carter q *ᵥ n) u} := by
    rw [← hQ]
    change tangentCone ((fun z => z + testPoint) '' Q) (x + testPoint) = _
    rw [tangentCone_translate Q x testPoint]
    have hEq := GibbonsHawkingFamily.tangentCone_image e Q x
    rw [show e x = Qc from e.apply_symm_apply Qc, hcone] at hEq
    ext u
    have hmem : u ∈ tangentCone Q x ↔ e u ∈ e '' tangentCone Q x :=
      ⟨mem_image_of_mem e, by rintro ⟨z, hz, he⟩; exact e.injective he ▸ hz⟩
    rw [hmem, ← hEq]
    change (0 ≤ ⟪ν, e u⟫_ℝ) ↔ 0 ≤ metricPairing metric q (carter q *ᵥ n) u
    rw [hpair, show ec m = ν from ec.apply_symm_apply ν, mul_nonneg_iff_of_pos_left hlen]
  have hNo (a : X) (hA : a ∈ Q) (b : X) (hB : b ∈ Q) (hab : a ≠ b) (t : ℝ)
      (ht : t ∈ Ioo (0 : ℝ) 1) : s.segment (a,b) t ≠ x := by
    let ab : X × X := (a,b) + (testPoint,testPoint)
    have hlocal := hnear a b hA hB
    have hdom : ab ∈ g.segmentDomain := hlocal.1.2.1
    have ha' : ab.1 ∈ Qₐ := by
      rw [← hQ]
      exact mem_image_of_mem shift hA
    have hb' : ab.2 ∈ Qₐ := by
      rw [← hQ]
      exact mem_image_of_mem shift hB
    have hne : ab.1 ≠ ab.2 := fun h => hab (add_right_cancel h)
    have hx' := kerr_segment_avoids_contact g hlocal.2.1 hQAseg hdom ha' hb' hne hnN hn
      hconeQ hsign t ht
    intro he
    exact hx' ((hlocal.1.2.2.2 t).trans (congrArg (fun c => c + testPoint) he))
  have hmiss : x ∉ H := GibbonsHawkingFamily.outside_hull_of_no_chord s G x
    (ha x hcentroid) (fun a hA b hB => (hseg (a,b) hA hB).1) hNo
  have hfr : x ∈ frontier Q := by
    have hF : Qc ∈ frontier (e.toHomeomorph '' Q) := hQc
    rw [← e.toHomeomorph.image_frontier Q] at hF
    obtain ⟨z, hz, heq⟩ := hF
    change e z = Qc at heq
    have hzx : z = x := e.injective (heq.trans (e.apply_symm_apply Qc).symm)
    exact hzx ▸ hz
  have hfq : q ∈ frontier Qₐ := by
    rw [← hQ, ← shift.image_frontier]
    exact mem_image_of_mem shift hfr
  have hnH : q ∉ Hₐ := by
    rw [← hH]
    rintro ⟨z, hz, he⟩
    exact hmiss (shift.injective (show shift z = shift x from he) ▸ hz)
  have hmin : ∀ a ∈ Qₐ, ∀ b ∈ Qₐ, IsKerrMinimizingSegment g (a,b) := by
    rw [← hQ]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hnear a b ha hb).2.2
  have hiₐ : (interior Qₐ).Nonempty := by
    rw [← hQ, ← shift.image_interior]
    exact hi.image _
  have hcompact : IsCompact Qₐ := by rw [← hQ]; exact hc.image shift.continuous
  have hNoₐ : ∀ a ∈ Qₐ, ∀ b ∈ Qₐ, a ≠ b →
      ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q := by
    rw [← hQ]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne t ht
    have hab : a ≠ b := fun he => hne (congrArg shift he)
    have he : g.segment (shift a, shift b) t = s.segment (a,b) t + testPoint :=
      (hnear a b ha hb).1.2.2.2 t
    rw [he]
    exact fun h => hNo a ha b hb hab t ht (add_right_cancel h)
  exact ⟨hcompact, hiₐ, hmin, q, hfq, hnH, hex, hNoₐ, n, hn, hsign, hconeQ⟩

/-- There is a Euclidean Kerr short-geodesic hull of three nearby points
with compact closure and a strictly stationary-transverse missing contact. -/
theorem kerr_has_nonclosed_three_point_hulls :
    ∃ (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
      (η : ℝ), η ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g (kerrTriangle g r η)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  obtain ⟨g⟩ := exists_kerr_shortExponential
  obtain ⟨η, hη, h⟩ := eventually_kerr_hull_missing_contact g
  refine ⟨g, η, hη, h.mono fun _ h => ?_⟩
  obtain ⟨hc, _, _, q, hq, hmiss, _⟩ := h
  refine ⟨hc, fun hclosed => hmiss ?_⟩
  have hmem := hq.1
  rwa [closure_closure, hclosed.closure_eq] at hmem

#print axioms eventually_kerr_segment_minimizes
#print axioms eventually_kerr_hull_missing_contact
#print axioms kerr_has_nonclosed_three_point_hulls

end KKM.Kerr
