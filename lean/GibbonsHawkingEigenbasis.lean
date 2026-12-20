import GibbonsHawkingEigenbasisMetric
import GibbonsHawkingFinitePlane
import ShortGeodesicChange

/-! Transfer of the radial hull theorem back from an oriented eigenbasis. -/

open Filter Metric Set
open scoped Topology Matrix

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet GibbonsHawkingCubic GaussLemma ShortGeodesicChart
  ShortRadialTriangle HullInterpolation

private def positiveSet (H : QuadraticPart) (T : CubicJet) : Set X :=
  {x | 0 < potential H T x}

private theorem positiveSet_open (H : QuadraticPart) (T : CubicJet) :
    IsOpen (positiveSet H T) :=
  isOpen_lt continuous_const (monopole H T).potential_smooth.continuous

private noncomputable def positiveConnection (H : QuadraticPart) (T : CubicJet) :
    MetricConnection X :=
  coordinateMetricConnection (metric H T) (positiveSet H T) (positiveSet_open H T)
    (fun _ hx => (monopole H T).metric_posDef hx)
    (fun _ hx i j => ((monopole H T).metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)

private theorem rotate_acceleration (O : SpatialRotation) (H : QuadraticPart) (T T' : CubicJet)
    (hT : spatialThird T' = rotateTensor O T) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ v,
      spatialChange O (christoffelAcceleration (metricChristoffel (metric (rotateQuadratic O H) T'))
        (x, v)) =
      christoffelAcceleration (metricChristoffel (metric H T))
        (spatialChange O x, spatialChange O v) := by
  let F := spatialChange O
  let m := positiveConnection H T
  let n := positiveConnection (rotateQuadratic O H) T'
  have hn₀ : (0 : X) ∈ positiveSet (rotateQuadratic O H) T' := by
    change 0 < potential _ _ 0
    rw [potential_at_origin]
    norm_num
  filter_upwards [(positiveSet_open (rotateQuadratic O H) T').mem_nhds hn₀] with x hx
  have hn : x ∈ n.domain := hx
  have hm : F x ∈ m.domain := by
    change 0 < potential H T (spatialChange O x)
    rw [← rotate_potential O H T T' hT]
    exact hx
  have hpos (z : X) (hz : m.g (F x) z z = 0) : z = 0 := by
    by_contra hne
    have hd : 0 < potential H T (F x) := hm
    have h := ((monopole H T).metric_posDef hd).2 z hne
    change metricPairing (metric H T) (F x) z z = 0 at hz
    rw [metricPairing_eq_dotProduct] at hz
    exact (ne_of_gt h) (by simpa using hz)
  intro v
  change F (-(n.Γ x v v)) = -(m.Γ (F x) (F v) (F v))
  rw [map_neg, m.linear_change n F (rotate_metric O H T T' hT) x hn hm hpos v v]

private theorem image_radialTriangle {Γ Γ' : X → X →L[ℝ] X →L[ℝ] X} (F : X ≃L[ℝ] X)
    (g : ShortExponential (christoffelAcceleration Γ) (0 : X))
    (g' : ShortExponential (christoffelAcceleration Γ') (0 : X))
    (hp : ∀ z t, g'.path (F.prod F z) t = F.prod F (g.path z t))
    (r : ℝ) (v w : X) :
    F '' radialTriangle g r v w = radialTriangle g' r (F v) (F w) := by
  have he (s : ℝ) (u : X) : F (g.endpoint (0, s • u)) = g'.endpoint (0, s • F u) := by
    simpa only [ShortExponential.endpoint, ContinuousLinearEquiv.prod_apply, map_zero, map_smul]
      using congrArg Prod.fst (hp (0, s • u) 1).symm
  simp only [radialTriangle, image_insert_eq, image_singleton, he]

private theorem transfer_radial_hull {Γ Γ' : X → X →L[ℝ] X →L[ℝ] X} (F : X ≃L[ℝ] X)
    (g : ShortExponential (christoffelAcceleration Γ) (0 : X))
    (g' : ShortExponential (christoffelAcceleration Γ') (0 : X))
    (hp : ∀ z t, g'.path (F.prod F z) t = F.prod F (g.path z t))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (v w : X)
    (hH : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let J := shortHull g (radialTriangle g r v w)
      let Q := closure J
      ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let J := shortHull g' (radialTriangle g' r (F v) (F w))
      let Q := closure J
      ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo 0 (1 : ℝ), g'.segment (a, b) t ≠ x := by
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  obtain ⟨K, _, hSlab⟩ := exists_radialTriangle_slab e (0 : X →L[ℝ] ℝ) g hΓ v w (by simp) (by simp)
  obtain ⟨δ, hδ, hseg⟩ := Metric.mem_nhds_iff.mp (g.eventually_segment_linear_change F g' hp)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, K * r < δ := by
    have hcont : Continuous (fun r : ℝ => K * r) := continuous_const.mul continuous_id
    have hlim : Tendsto (fun r : ℝ => K * r) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact (hlim.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hH, hSlab, hsmall] with r hr hsl hs
  let G := radialTriangle g r v w
  let J := shortHull g G
  let Q := closure J
  let J' := shortHull g' (radialTriangle g' r (F v) (F w))
  let Q' := closure J'
  change ¬ IsClosed J' ∧ IsCompact Q' ∧ (interior Q').Nonempty ∧ _
  have hpair (a b : X) (ha : a ∈ Q) (hb : b ∈ Q) :
      (a, b) ∈ g.segmentDomain ∧ (F a, F b) ∈ g'.segmentDomain ∧
      ∀ t, g'.segment (F a, F b) t = F (g.segment (a, b) t) := by
    apply hseg
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt_iff.mpr ⟨(hsl.2.2 a ha).1.trans_lt hs, (hsl.2.2 b hb).1.trans_lt hs⟩
  have hJ : F '' J = J' := by
    rw [show J' = shortHull g' (F '' G) by rw [image_radialTriangle F g g' hp]]
    apply shortHull_image_of_segments F g g' G
    intro a ha b hb
    obtain ⟨h₁, h₂, h₃⟩ := hpair a b (subset_closure ha) (subset_closure hb)
    exact ⟨h₁, h₂, fun t _ => h₃ t⟩
  have hQ : F '' Q = Q' := by
    change F.toHomeomorph '' closure J = closure J'
    rw [F.toHomeomorph.image_closure, show F.toHomeomorph '' J = J' from hJ]
  obtain ⟨hn, hc, hi, x, hx, hchord⟩ := hr
  refine ⟨?_, ?_, ?_, F x, ⟨?_, ?_⟩, ?_⟩
  · rw [← hJ]
    exact fun h => hn (F.toHomeomorph.isClosed_image.mp h)
  · rw [← hQ]
    exact hc.image F.continuous
  · rw [← hQ]
    change (interior (F.toHomeomorph '' Q)).Nonempty
    rw [← F.toHomeomorph.image_interior]
    exact hi.image F
  · change F x ∈ Q'
    rw [← hQ]
    exact ⟨x, hx.1, rfl⟩
  · intro hx'
    change F x ∈ J' at hx'
    rw [← hJ] at hx'
    obtain ⟨y, hy, he⟩ := hx'
    exact hx.2 ((F.injective he) ▸ hy)
  · intro a ha b hb hab t ht hEq
    change a ∈ Q' at ha
    change b ∈ Q' at hb
    rw [← hQ] at ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    rw [(hpair a₀ b₀ ha₀ hb₀).2.2 t] at hEq
    exact hchord a₀ ha₀ b₀ hb₀ (fun he => hab (congrArg F he)) t ht (F.injective hEq)

/-- Every simple-spectrum quadratic part has one orthonormal generator pair
in its original coordinates that works for every harmonic cubic. -/
theorem arbitrary_simpleSpectrum_has_nonclosed_triples (H : QuadraticPart)
    (hs : Function.Injective (quadratic_isHermitian H).eigenvalues) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      ∀ T : CubicJet,
        ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X),
          ∀ᶠ r : ℝ in 𝓝[>] 0,
            let J := shortHull g (radialTriangle g r v w)
            let Q := closure J
            ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
            ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
              ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  obtain ⟨O, hO⟩ := exists_oriented_eigenbasis H
  obtain ⟨v, w, hv, hw, hwv, hH⟩ :=
    simpleSpectrum_has_nonclosed_triples (rotateQuadratic O H) _ hs hO
  let F := spatialChange O
  have hdot (a b : X) : coordinateDot (F a) (F b) = coordinateDot a b := spatialChange_dot O a b
  refine ⟨F v, F w, (hdot v v).trans hv, (hdot w w).trans hw, (hdot w v).trans hwv, fun T => ?_⟩
  obtain ⟨T', hT⟩ := exists_rotatedCubic O T
  obtain ⟨g, hg⟩ := hH T'
  obtain ⟨g', hp⟩ := g.exists_linear_change F (rotate_acceleration O H T T' hT)
  exact ⟨g', transfer_radial_hull F g g' hp
    ((connection_smooth_origin_three (rotateQuadratic O H) T').of_le (by decide)) v w hg⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.arbitrary_simpleSpectrum_has_nonclosed_triples
