import OscillatoryCurvatureComparison
import OscillatoryDepthLowerBound
import CartanHadamardNormalAtlas

/-! The scaled oscillatory half-space in the metric atlas model. -/

open Set Filter
open scoped Topology ContDiff
namespace KKM.OscillatoryHadamardThree

open OscillatoryMetric OscillatoryCollarSplit OscillatoryKleinFan
open OscillatoryHadamard OscillatoryDepthLowerBound
open CurvedNormalChart CoordinateCurvature CovariantJacobi GaussLemma ManifoldLength
open ShortGeodesicChart ParallelJacobi AmbientChartDistance NormalChartLength
open private pullBilinear pullBilinear_apply from CurvedNormalChart

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def region : Set XE := {p | 0 < toCoordinates p 1}

theorem region_open : IsOpen region := halfSpace_open.preimage toCoordinates.continuous

def scaledConnection (s a δ : ℝ) (hs : s ≠ 0) : MetricConnection XE :=
  euclideanCoordinateConnectionIn (metric s a δ) halfSpace halfSpace_open
    (fun _ hp => metric_posDef s a δ hs hp)
    (fun _ hp i j => (metric_smooth s a δ hp i j).differentiableAt (by decide))
    toCoordinates

theorem scaledConnection_domain (s a δ : ℝ) (hs : s ≠ 0) :
    (scaledConnection s a δ hs).domain = region := rfl

theorem scaledConnection_pairing (s a δ : ℝ) (hs : s ≠ 0) (p u v : XE) :
    (scaledConnection s a δ hs).g p u v = metricPairing (metric s a δ)
      (toCoordinates p) (toCoordinates u) (toCoordinates v) := rfl

theorem scaledConnection_pairing_eq (s a δ : ℝ) (hs : s ≠ 0) (p u v : XE) :
    (scaledConnection s a δ hs).g p u v = scaledPairing s a δ p u v := by
  change metricPairing (metric s a δ) (toCoordinates p) (toCoordinates u) (toCoordinates v) =
    s^2 * metricPairing (metric 1 a δ) (toCoordinates p) (toCoordinates u) (toCoordinates v)
  rw [metric_bilinear, metric_bilinear]
  ring

theorem scaledConnection_smooth (s a δ : ℝ) (hs : s ≠ 0) {p : XE} (hp : p ∈ region) :
    ContDiffAt ℝ ∞ (scaledConnection s a δ hs).Γ p := by
  let e := toCoordinates
  let Γ := metricChristoffel (metric s a δ)
  let pre := (ContinuousLinearMap.compL ℝ XE X X).flip e.toContinuousLinearMap
  let post := (ContinuousLinearMap.compL ℝ XE X XE e.symm.toContinuousLinearMap).comp pre
  let pull : (X →L[ℝ] X →L[ℝ] X) →L[ℝ] XE →L[ℝ] XE →L[ℝ] XE :=
    (ContinuousLinearMap.compL ℝ XE (X →L[ℝ] X) (XE →L[ℝ] XE) post).comp
    ((ContinuousLinearMap.compL ℝ XE X (X →L[ℝ] X)).flip e.toContinuousLinearMap)
  change ContDiffAt ℝ ∞ (fun z => pull (Γ (e z))) p
  have hΓ : ContDiffAt ℝ ∞ Γ (e p) :=
    metricChristoffel_contDiffAt_succ (metric_posDef s a δ hs hp)
      (fun i j => metric_smooth s a δ hp i j)
  have hP : ContDiffAt ℝ ∞ (fun B : X →L[ℝ] X →L[ℝ] X => pull B) (Γ (e p)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] X)
      (F := XE →L[ℝ] XE →L[ℝ] XE) pull).contDiffAt
  exact hP.comp p (hΓ.comp p e.contDiff.contDiffAt)


theorem scaledConnection_metric_smooth (s a δ : ℝ) (hs : s ≠ 0) {p : XE} (hp : p ∈ region) :
    ContDiffAt ℝ ∞ (scaledConnection s a δ hs).g p := by
  let e := toCoordinates
  let pull := pullBilinear e.toContinuousLinearMap (ContinuousLinearMap.id ℝ ℝ)
  have H : ContDiffAt ℝ ∞ (metricPairing (metric s a δ)) (e p) := by
    unfold metricPairing
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (metric_smooth s a δ hp i j).smul contDiffAt_const
  have hP : ContDiffAt ℝ ∞ (⇑pull) (metricPairing (metric s a δ) (e p)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] ℝ)
      (F := XE →L[ℝ] XE →L[ℝ] ℝ) pull).contDiffAt
  exact hP.comp p (H.comp p e.contDiff.contDiffAt)

theorem scaledConnection_positive (s a δ : ℝ) (hs : s ≠ 0) {p : XE} (hp : p ∈ region)
    (v : XE) (hv : v ≠ 0) : 0 < (scaledConnection s a δ hs).g p v v := by
  have hv' : toCoordinates v ≠ 0 := fun h => hv (toCoordinates.injective (by simpa using h))
  have H := (metric_posDef s a δ hs hp).2 (toCoordinates v) hv'
  rw [scaledConnection_pairing, metricPairing_eq_dotProduct]
  simpa only [star_trivial] using H

def coordChart : PartialHomeomorph Domain XE :=
  (⟨region, region_open⟩ : TopologicalSpace.Opens XE).partialHomeomorphSubtypeCoe
    ⟨⟨toCoordinates.symm (fun _ => 1), by simp [region]⟩⟩

@[simp] theorem coordChart_apply (p : Domain) : coordChart p = (p : XE) := rfl
@[simp] theorem coordChart_source : coordChart.source = univ := rfl
@[simp] theorem coordChart_target : coordChart.target = region := by simp [coordChart]

theorem coordChart_transitions {p : XE} (hp : p ∈ coordChart.target) :
    ContDiffAt ℝ ∞ (coordChart ∘ coordChart.symm) p := by
  apply (contDiffAt_id : ContDiffAt ℝ ∞ (id : XE → XE) p).congr_of_eventuallyEq
  filter_upwards [coordChart.open_target.mem_nhds hp] with q hq
  exact coordChart.right_inv hq

def atlas (s a δ : ℝ) (hs : s ≠ 0) : MetricAtlas Unit XE Domain where
  chart := fun _ => coordChart
  covers := fun p => ⟨(), by simp⟩
  metric := fun _ => scaledConnection s a δ hs
  domain := fun _ => (scaledConnection_domain s a δ hs).trans coordChart_target.symm
  positive := fun _ p hp v hv => scaledConnection_positive s a δ hs
    (coordChart_target ▸ hp) v hv
  smooth := fun _ _ p hp _ => (coordChart_transitions hp).of_le (by decide)
  overlap := fun _ _ p hp _ v w => by
    have he : fderiv ℝ (coordChart ∘ coordChart.symm) p = ContinuousLinearMap.id ℝ XE := by
      have h : (coordChart ∘ coordChart.symm) =ᶠ[𝓝 p] id := by
        filter_upwards [coordChart.open_target.mem_nhds hp] with q hq
        exact coordChart.right_inv hq
      simpa using h.fderiv_eq (𝕜 := ℝ)
    simp only [he, ContinuousLinearMap.id_apply]
    change (scaledConnection s a δ hs).g (coordChart (coordChart.symm p)) v w = _
    rw [coordChart.right_inv hp]

theorem atlas_smoothTransitions (s a δ : ℝ) (hs : s ≠ 0) :
    CartanHadamardNormalAtlas.SmoothTransitions (atlas s a δ hs) := by
  intro i j p hp _
  exact coordChart_transitions hp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem scaled_curvature_eq_chart (s a δ : ℝ) (hs : s ≠ 0) {p : XE} (hp : 0 < toCoordinates p 1)
    (v w : XE) :
    toCoordinates (curvature (scaledConnection s a δ hs).Γ p v w) =
      curvature (connection s a δ hs).Γ (toCoordinates p) (toCoordinates v) (toCoordinates w) := by
  let e := toCoordinates
  let m := connection s a δ hs
  let pull := pullBilinear e.toContinuousLinearMap e.symm.toContinuousLinearMap
  have hΓ : DifferentiableAt ℝ m.Γ (e p) :=
    (metricChristoffel_contDiffAt (metric_posDef s a δ hs hp)
      (fun i j => (metric_smooth s a δ hp i j).of_le (by decide))).differentiableAt le_rfl
  have hFD : HasFDerivAt m.Γ (fderiv ℝ m.Γ (e p)) (e p) :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := X) (F := X →L[ℝ] X →L[ℝ] X) hΓ
  have hD₁ : HasFDerivAt (fun x : XE => m.Γ (e x))
      ((fderiv ℝ m.Γ (e p)).comp e.toContinuousLinearMap) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := X) (G := X →L[ℝ] X →L[ℝ] X) p hFD e.hasFDerivAt
  have hd : HasFDerivAt (scaledConnection s a δ hs).Γ
      (pull.comp ((fderiv ℝ m.Γ (e p)).comp e.toContinuousLinearMap)) p := by
    change HasFDerivAt (fun x : XE => pull (m.Γ (e x))) _ p
    have H : HasFDerivAt (⇑pull) pull (m.Γ (e p)) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] X)
        (F := XE →L[ℝ] XE →L[ℝ] XE) pull
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := XE) (F := X →L[ℝ] X →L[ℝ] X)
      (G := XE →L[ℝ] XE →L[ℝ] XE) p H hD₁
  have hd' := HasFDerivAt.fderiv (𝕜 := ℝ) (E := XE) (F := XE →L[ℝ] XE →L[ℝ] XE) hd
  simp only [curvature,hd',ContinuousLinearMap.comp_apply, pull,pullBilinear_apply]
  change e (e.symm (fderiv ℝ m.Γ (e p) (e w) (e v) (e v)) -
    e.symm (fderiv ℝ m.Γ (e p) (e v) (e w) (e v)) +
    e.symm (m.Γ (e p) (e w) (e (e.symm (m.Γ (e p) (e v) (e v))))) -
    e.symm (m.Γ (e p) (e v) (e (e.symm (m.Γ (e p) (e w) (e v)))))) = _
  simp only [map_add,map_sub,e.apply_symm_apply]
  rfl



/-- Sectional pinching in the scaled Euclidean chart, including dependent pairs. -/
theorem scaled_curvature_bounds {s a δ K : ℝ} (hs : 0 < s)
    (hpin : SectionalPinching s a δ K hs) {p : XE} (hp : p ∈ region) (v w : XE) :
    let m := scaledConnection s a δ hs.ne';
    let G := m.g p v v * m.g p w w - (m.g p v w)^2;
    -K * G ≤ m.g p (curvatureOperator m.Γ p v w) w ∧
      m.g p (curvatureOperator m.Γ p v w) w ≤ (-K/4) * G := by
  let m := scaledConnection s a δ hs.ne'
  let n := connection s a δ hs.ne'
  have he (v w : XE) : m.g p (riemann m.Γ p w v v) w =
      n.g (toCoordinates p)
        (riemann n.Γ (toCoordinates p) (toCoordinates w) (toCoordinates v) (toCoordinates v))
        (toCoordinates w) := by
    change n.g (toCoordinates p) (toCoordinates (curvature m.Γ p v w)) (toCoordinates w) = _
    rw [scaled_curvature_eq_chart s a δ hs.ne' hp v w]
    rfl
  have hpair (v w : XE) : m.g p v w = n.g (toCoordinates p) (toCoordinates v) (toCoordinates w) :=
    rfl
  simp only [neg_div]
  apply jacobi_bounds_of_orthonormal (m := m) (p := p) (k := K/4) (K := K)
    (region_open.mem_nhds hp) ((scaledConnection_metric_smooth s a δ hs.ne' hp).of_le (by decide))
    ((scaledConnection_smooth s a δ hs.ne' hp).differentiableAt (by decide))
    (fun v hv => scaledConnection_positive s a δ hs.ne' hp v hv) ?_ v w
  intro v w hv hw hvw
  have hv' : n.g (toCoordinates p) (toCoordinates v) (toCoordinates v) = 1 := hv
  have hw' : n.g (toCoordinates p) (toCoordinates w) (toCoordinates w) = 1 := hw
  have hwv : n.g (toCoordinates p) (toCoordinates w) (toCoordinates v) = 0 := by
    exact (n.symmetric (toCoordinates p) hp (toCoordinates w) (toCoordinates v)).trans hvw
  have H := hpin (toCoordinates p) (toCoordinates w) (toCoordinates v) hp hw' hv' hwv
  change -K ≤ m.g p (riemann m.Γ p w v v) w ∧
    m.g p (riemann m.Γ p w v v) w ≤ -(K / 4)
  rw [he]
  change -K ≤ n.g (toCoordinates p) (toCoordinates w)
      (riemann n.Γ (toCoordinates p) (toCoordinates w) (toCoordinates v) (toCoordinates v)) ∧
    n.g (toCoordinates p) (toCoordinates w)
      (riemann n.Γ (toCoordinates p) (toCoordinates w) (toCoordinates v) (toCoordinates v)) ≤ -K/4 at H
  rw [n.symmetric (toCoordinates p) hp (toCoordinates w)
    (riemann n.Γ (toCoordinates p) (toCoordinates w) (toCoordinates v) (toCoordinates v))] at H
  simpa only [neg_div] using H

/-- The same bounds in the atlas convention. -/
theorem atlas_curvature_bounds {s a δ K : ℝ} (hs : 0 < s)
    (hpin : SectionalPinching s a δ K hs) (i : Unit) {p : XE}
    (hp : p ∈ ((atlas s a δ hs.ne').chart i).target) (v w : XE) :
    let m := (atlas s a δ hs.ne').metric i;
    let G := m.g p v v * m.g p w w - (m.g p v w)^2;
    -K * G ≤ m.g p (curvatureOperator m.Γ p v w) w ∧
      m.g p (curvatureOperator m.Γ p v w) w ≤ (-K/4) * G := by
  exact scaled_curvature_bounds hs hpin (coordChart_target ▸ hp) v w

theorem atlas_sectionalBounds {s a δ K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hpin : SectionalPinching s a δ K hs) :
    CartanHadamardNormalAtlas.OriginalSectionalBoundsOn (A := atlas s a δ hs.ne') univ K := by
  intro i p hp _ v w
  obtain ⟨hl,hu⟩ := atlas_curvature_bounds hs hpin i hp v w
  let m := scaledConnection s a δ hs.ne'
  have hp' : p ∈ region := coordChart_target ▸ hp
  have hn (v : XE) : 0 ≤ m.g p v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (scaledConnection_positive s a δ hs.ne' hp' v hv).le
  have hg := NoConjugatePoints.pairing_sq_le (m.g p)
    (m.symmetric p hp') hn v w
  exact ⟨hl, hu.trans (mul_nonpos_of_nonpos_of_nonneg
    (by linarith : -K/4 ≤ 0) (sub_nonneg.mpr hg))⟩


private def pathToCurve {s a δ : ℝ} {hs : s ≠ 0} {p q : Domain}
    (P : PiecewisePath (atlas s a δ hs) p q) : AmbientChartDistance.PiecewiseCurve region p q where
  n := P.n
  point := fun i => P.point i
  start := congrArg Subtype.val P.start
  finish := congrArg Subtype.val P.finish
  piece := fun i =>
    { pos := (P.piece i).curve.pos
      vel := (P.piece i).curve.vel
      start := by simpa only [atlas, coordChart_apply] using (P.piece i).curve.start
      finish := by simpa only [atlas, coordChart_apply] using (P.piece i).curve.finish
      mem := by simpa only [atlas, coordChart_target] using (P.piece i).curve.mem
      deriv := (P.piece i).curve.deriv
      vel_cont := (P.piece i).curve.vel_cont }

private theorem pathToCurve_length {s a δ : ℝ} {hs : s ≠ 0} {p q : Domain}
    (P : PiecewisePath (atlas s a δ hs) p q) :
    (pathToCurve P).length (scaledConnection s a δ hs).g = P.length := rfl

private def curvePoint {p q : Domain} (P : AmbientChartDistance.PiecewiseCurve region p q)
    (i : ℕ) : Domain := by
  classical
  by_cases hi : i ≤ P.n
  · refine ⟨P.point i, ?_⟩
    rcases hi.lt_or_eq with h | h
    · have H := (P.piece ⟨i,h⟩).mem (show (0 : ℝ) ∈ times by simp [times])
      rw [(P.piece ⟨i,h⟩).start] at H
      exact H
    · rw [h, P.finish]
      exact q.property
  · exact q

private theorem curvePoint_val {p q : Domain} (P : AmbientChartDistance.PiecewiseCurve region p q)
    {i : ℕ} (hi : i ≤ P.n) : (curvePoint P i : XE) = P.point i := by
  classical
  simp [curvePoint, hi]

private def curveToPath {s a δ : ℝ} {hs : s ≠ 0} {p q : Domain}
    (P : AmbientChartDistance.PiecewiseCurve region p q) :
    PiecewisePath (atlas s a δ hs) p q where
  n := P.n
  point := curvePoint P
  start := Subtype.ext ((curvePoint_val P (Nat.zero_le _)).trans P.start)
  finish := Subtype.ext ((curvePoint_val P le_rfl).trans P.finish)
  piece := fun i =>
    { index := ()
      start_mem := by simp [atlas]
      finish_mem := by simp [atlas]
      curve :=
        { pos := (P.piece i).pos
          vel := (P.piece i).vel
          start := (P.piece i).start.trans (curvePoint_val P i.isLt.le).symm
          finish := (P.piece i).finish.trans (curvePoint_val P i.isLt).symm
          mem := by simpa only [atlas, coordChart_target] using (P.piece i).mem
          deriv := (P.piece i).deriv
          vel_cont := (P.piece i).vel_cont } }

private theorem curveToPath_length {s a δ : ℝ} {hs : s ≠ 0} {p q : Domain}
    (P : AmbientChartDistance.PiecewiseCurve region p q) :
    (curveToPath (s := s) (a := a) (δ := δ) (hs := hs) P).length =
      P.length (scaledConnection s a δ hs).g := rfl

/-- One-chart path distance uses exactly the piecewise coordinate competitors. -/
theorem atlas_pathLengthDistance {s a δ : ℝ} (hs : 0 < s) (p q : Domain) :
    (atlas s a δ hs.ne').pathLengthDistance p q =
      piecewiseLengthDistance (scaledPairing s a δ) region p q := by
  have hg : (scaledConnection s a δ hs.ne').g = scaledPairing s a δ := by
    ext x v w
    exact scaledConnection_pairing_eq s a δ hs.ne' x v w
  unfold MetricAtlas.pathLengthDistance piecewiseLengthDistance
  congr 1
  ext l
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨pathToCurve P, by rw [← hg]; exact pathToCurve_length P⟩
  · rintro ⟨P, rfl⟩
    exact ⟨curveToPath (s := s) (a := a) (δ := δ) (hs := hs.ne') P,
      (curveToPath_length P).trans (by rw [hg])⟩


/-- Positive rescaling preserves completeness. -/
theorem complete_scaled {Y : Type*} [base : MetricSpace Y]
    [hc : @CompleteSpace Y base.toUniformSpace] {s : ℝ} (hs : 0 < s) :
    @CompleteSpace Y (@InterpolationTreeClipping.depthRescaledMetric Y base s hs).toUniformSpace := by
  let d := @InterpolationTreeClipping.depthRescaledMetric Y base s hs
  have hTo : @UniformContinuous Y Y base.toUniformSpace d.toUniformSpace id := by
    apply (@Metric.uniformContinuous_iff Y Y base.toPseudoMetricSpace d.toPseudoMetricSpace id).2
    intro ε hε
    refine ⟨ε/s, div_pos hε hs, fun {x y} h => ?_⟩
    change s * @dist Y base.toDist x y < ε
    exact (lt_div_iff₀' hs).1 h
  have hFrom : @UniformContinuous Y Y d.toUniformSpace base.toUniformSpace id := by
    apply (@Metric.uniformContinuous_iff Y Y d.toPseudoMetricSpace base.toPseudoMetricSpace id).2
    intro ε hε
    refine ⟨s*ε, mul_pos hs hε, fun {x y} h => ?_⟩
    exact (mul_lt_mul_left hs).mp h
  let e : @UniformEquiv Y Y base.toUniformSpace d.toUniformSpace :=
    @UniformEquiv.mk Y Y base.toUniformSpace d.toUniformSpace (Equiv.refl Y) hTo hFrom
  exact (@UniformEquiv.completeSpace_iff Y Y base.toUniformSpace d.toUniformSpace e).mp hc

theorem rescaled_complete {s a δ : ℝ} (hs : 0 < s) (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) :
    @CompleteSpace Domain
      (@InterpolationTreeClipping.depthRescaledMetric Domain (lengthMetric ha hδ) s hs).toUniformSpace := by
  exact @complete_scaled Domain (lengthMetric ha hδ) (lengthMetric_complete ha hδ) s hs

theorem rescaled_simplyConnected {s a δ : ℝ} (hs : 0 < s) (ha : a ∈ Icc 0 1)
    (hδ : δ ∈ Icc 0 1) :
    @SimplyConnectedSpace Domain
      (@InterpolationTreeClipping.depthRescaledMetric Domain (lengthMetric ha hδ) s hs).toUniformSpace.toTopologicalSpace := by
  letI : ContractibleSpace Domain := halfSpace_contractible
  infer_instance

theorem dimension_three : Module.finrank ℝ XE = 3 := by
  simp [XE]

private def straightCurve (p q : Domain) : ChartCurve region p q :=
  { pos := fun t => (p : XE) + t • ((q : XE) - (p : XE))
    vel := fun _ => (q : XE) - (p : XE)
    start := by simp
    finish := by simp [add_sub_cancel]
    mem := fun t ht => by
      change 0 < toCoordinates ((p : XE) + t • ((q : XE) - (p : XE))) 1
      simp only [map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hp := p.property
      have hq := q.property
      have H : 0 < (1-t)*toCoordinates (p : XE) 1 + t*toCoordinates (q : XE) 1 :=
        if h : t = 0 then by simpa [h] using hp
        else add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le)
          (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hq)
      linarith
    deriv := fun t _ => by
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const ((q : XE)-(p : XE))).const_add (p : XE)).hasDerivWithinAt
    vel_cont := continuousOn_const }

/-- The rescaled metric is the path-length metric of the very same chart. -/
theorem rescaled_distance_eq {s a δ : ℝ} (hs : 0 < s) (ha : a ∈ Icc 0 1)
    (hδ : δ ∈ Icc 0 1) (p q : Domain) :
    @dist Domain
      (@InterpolationTreeClipping.depthRescaledMetric Domain (lengthMetric ha hδ) s hs).toDist p q =
      (atlas s a δ hs.ne').pathLengthDistance p q := by
  rw [atlas_pathLengthDistance hs]
  letI : MetricSpace Domain := lengthMetric ha hδ
  change s * piecewiseLengthDistance (lengthConnection a δ).g region p q =
    piecewiseLengthDistance (scaledPairing s a δ) region p q
  let m := lengthConnection a δ
  let A : Set ℝ := {l | ∃ P : PiecewiseCurve region p q, P.length m.g = l}
  let B : Set ℝ := {l | ∃ P : PiecewiseCurve region p q, P.length (scaledPairing s a δ) = l}
  have hcurve {x y : XE} (P : ChartCurve region x y) :
      P.length (scaledPairing s a δ) = s * P.length m.g := by
    unfold ChartCurve.length
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change √(s^2*m.g (P.pos t) (P.vel t) (P.vel t)) =
      s*√(m.g (P.pos t) (P.vel t) (P.vel t))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  have hpiece (P : PiecewiseCurve region (p : XE) (q : XE)) :
      P.length (scaledPairing s a δ) = s * P.length m.g := by
    unfold PiecewiseCurve.length
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hcurve (P.piece i)
  let E := OrderIso.mulLeft₀ s hs
  have hAB : E '' A = B := by
    ext x
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      exact ⟨P, hpiece P⟩
    · rintro ⟨P, rfl⟩
      exact ⟨P.length m.g, ⟨P, rfl⟩, (hpiece P).symm⟩
  have hne : A.Nonempty := by
    obtain ⟨P, _⟩ := PiecewiseCurve.exists_one_piece (straightCurve p q) m.g
    exact ⟨_, P, rfl⟩
  have hbdd : BddBelow A := by
    use 0
    rintro _ ⟨P, rfl⟩
    exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => Real.sqrt_nonneg _)
  change E (sInf A) = sInf B
  rw [E.map_csInf' hne hbdd, hAB]

end
end KKM.OscillatoryHadamardThree
