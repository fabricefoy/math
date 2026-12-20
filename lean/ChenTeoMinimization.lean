import ChenTeoContact
import CurvedNormalChart

/-! The short chart segments minimize the length of the actual chart metric. -/

open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace ChenTeo

open KKM.Kerr (I X)
open KKM.ShortGeodesicChart KKM.GaussLemma KKM.CurvedNormalChart
open KKM.ShortSegmentMinimization KKM.AmbientChartDistance KKM.NormalChartLength

private noncomputable def scaleMap : X →ₗ[ℝ] X where
  toFun a i := scaleDir i * a i
  map_add' := by intro a b; ext i; simp [mul_add]
  map_smul' := by intro r a; ext i; simp; ring

private noncomputable def scaleEquiv : X ≃L[ℝ] X :=
  (LinearEquiv.ofBijective scaleMap
    (by
      have hinj : Function.Injective scaleMap := by
        intro a b h
        funext i
        exact mul_left_cancel₀ (scaleDir_ne_zero i) (congrFun h i)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)).toContinuousLinearEquiv

noncomputable def normalCoordinates : Euclidean ≃L[ℝ] X :=
  ec.symm.trans (scaleEquiv.trans frameEquiv)

theorem normalCoordinates_pair (u v : Euclidean) :
    metricPairing metric point (normalCoordinates u) (normalCoordinates v) = ⟪u,v⟫_ℝ := by
  change metricPairing metric point (fromFrame (scaleMap (ec.symm u)))
    (fromFrame (scaleMap (ec.symm v))) = _
  rw [metric_frame_pair, ← show ec (ec.symm u) = u from ec.apply_symm_apply u,
    ← show ec (ec.symm v) = v from ec.apply_symm_apply v, ← dot_ec]
  unfold gramPair KKM.GibbonsHawkingFamily.coordinateDot
  refine Finset.sum_congr rfl fun i _ => ?_
  change (weightQ i : ℝ) * (scaleDir i * ec.symm u i) * (scaleDir i * ec.symm v i) = _
  have hs := Real.sqrt_pos.mpr (frame_weight_pos i)
  have he : (weightQ i : ℝ) * scaleDir i * scaleDir i = 1 := by
    unfold scaleDir
    field_simp [hs.ne']
  calc
    _ = ((weightQ i : ℝ) * scaleDir i * scaleDir i) * (ec.symm u i * ec.symm v i) := by ring
    _ = _ := by rw [he, one_mul]

/-- The Chen–Teo metric on its positive coordinate domain, realized on a
Euclidean vector space with an orthonormal frame at the base point. -/
noncomputable def lengthConnection : MetricConnection Euclidean :=
  euclideanCoordinateConnectionIn metric (setOf Domain) domainOpen
    (fun _ hx => metric_posDef hx)
    (fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num))
    normalCoordinates

def IsMinimizingSegment
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point)
    (ab : X × X) : Prop :=
  let m := lengthConnection
  let e := normalCoordinates.symm
  ∃ γ : ChartCurve m.domain (e ab.1) (e ab.2),
    ab ∈ g.segmentDomain ∧ EqOn (fun t => e.symm (γ.pos t)) (g.segment ab) (Icc 0 (1 : ℝ)) ∧
      γ.length m.g = piecewiseLengthDistance m.g m.domain (e ab.1) (e ab.2) ∧
      ∀ W : ChartCurve m.domain (e ab.1) (e ab.2),
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
          (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
        W.length m.g = piecewiseLengthDistance m.g m.domain (e ab.1) (e ab.2) →
        EqOn (fun t => e.symm (W.pos t)) (g.segment ab) (Icc 0 (1 : ℝ))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem eventually_segment_minimizes
    (s : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point) :
    ∀ᶠ ab in 𝓝 (point, point), IsMinimizingSegment s ab := by
  let e := normalCoordinates
  let p := normalCoordinates.symm point
  have hp : e p ∈ setOf Domain := by simpa [e, p] using point_domain
  let pd : ∀ x ∈ setOf Domain, (metric x).PosDef := fun _ hx => metric_posDef hx
  let dm : ∀ x ∈ setOf Domain, ∀ i j, DifferentiableAt ℝ (fun y => metric y i j) x :=
    fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num)
  have h₃ : ∀ i j, ContDiffAt ℝ 3 (fun x => metric x i j) (e p) :=
    fun i j => metric_smooth hp i j 3
  have hinner (u v : Euclidean) : metricPairing metric (e p) (e u) (e v) = ⟪u, v⟫_ℝ := by
    have hbase : e p = point := normalCoordinates.apply_symm_apply _
    rw [hbase]
    exact normalCoordinates_pair u v
  obtain ⟨hΓ, hdom, hp', hpos, hI⟩ :=
    euclideanCoordinateConnectionIn_normal_hypotheses domainOpen pd dm e hp h₃ hinner
  obtain ⟨j⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num :
    (1 : WithTop ℕ∞) ≤ 2))
  have hΓ₁ : ContDiffAt ℝ 1 (metricChristoffel metric) point :=
    (christoffel_smooth point_domain).of_le (by norm_num)
  have ha := euclidean_short_segments_agree_in domainOpen pd dm e hΓ₁ s j
  have hm := KKM.ShortSegmentMinimization.eventually_segment_minimizes j hΓ hdom hp' hpos
    (fun v => (hI v v).trans (real_inner_self_eq_norm_sq v))
  have helim : Tendsto (fun ab : X × X => (normalCoordinates.symm ab.1, normalCoordinates.symm ab.2))
      (𝓝 (point, point)) (𝓝 (p,p)) :=
    ((normalCoordinates.symm.continuous.comp continuous_fst).prodMk
      (normalCoordinates.symm.continuous.comp continuous_snd)).continuousAt.tendsto
  filter_upwards [ha, helim.eventually hm] with ab hab hmin
  obtain ⟨γ, _, hγ, hlen, _, huniq⟩ := hmin
  have hposγ : EqOn (fun t => e (γ.pos t)) (s.segment ab) (Icc 0 (1 : ℝ)) :=
    fun t ht => by rw [hγ]; exact hab.2.2 t ht
  refine ⟨γ, hab.1, hposγ, hlen, fun W hW hWlen t ht => ?_⟩
  have hWγ := huniq W hW (hWlen.trans hlen.symm) ht
  exact (congrArg e hWγ).trans (hposγ ht)

end ChenTeo
