import OscillatoryAffineSegments
import InterpolationJacobiComparison
import NoConjugatePoints
import RadialJacobiIsometry
import CoordinateCurvature
import MetricOrthonormalFrame

/-! Sectional pinching as a Jacobi quadratic-form bound on the half-space. -/

open Filter Metric Set Real ContinuousLinearMap
open scoped unitInterval InnerProductSpace Topology ContDiff

namespace KKM.OscillatoryHadamard

open OscillatoryMetric OscillatoryCollarSplit OscillatorySplitMinimization
open NormalChartLength AmbientChartDistance GaussLemma VariationalFlow CoordinateCurvature
open ShortGeodesicChart ShortSegmentMinimization CurvedNormalChart CovariantJacobi
open OscillatoryKleinFan (Domain)
open private pullBilinear pullBilinear_apply from CurvedNormalChart
open private speed_lower_global lengthDist_comm coordinate_cap_le from OscillatoryHadamard

set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

noncomputable section

private abbrev J := Icc (0 : ℝ) 1

private theorem riemann_add_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Symbols E) (p u w v z : E) :
    riemann Γ p (u+w) v z = riemann Γ p u v z+riemann Γ p w v z := by
  simp only [riemann,map_add,ContinuousLinearMap.add_apply]
  abel

/-- Extending a sectional bound from orthonormal pairs to every pair of
vectors includes collinear and zero velocities. -/
theorem jacobi_bounds_of_orthonormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : MetricConnection E} {p : E} (hp : m.domain ∈ 𝓝 p)
    (hg : ContDiffAt ℝ 2 m.g p) (hΓ : DifferentiableAt ℝ m.Γ p)
    (hpos : ∀ v ≠ (0 : E), 0 < m.g p v v) {k K : ℝ}
    (hpin : ∀ v w, m.g p v v = 1 → m.g p w w = 1 → m.g p v w = 0 →
      -K ≤ m.g p (riemann m.Γ p w v v) w ∧ m.g p (riemann m.Γ p w v v) w ≤ -k)
    (v w : E) :
    let V := m.g p v v*m.g p w w-(m.g p v w)^2;
    -K*V ≤ m.g p (curvature m.Γ p v w) w ∧ m.g p (curvature m.Γ p v w) w ≤ -k*V := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [curvature]
  let B := m.g p
  let T (u : E) := riemann m.Γ p u v v
  let c := B v w/B v v
  let z := w-c • v
  have hvB : 0 < B v v := hpos v hv
  have hsym (x y : E) : B x y = B y x := m.symmetric p (mem_of_mem_nhds hp) x y
  have hz : B v z = 0 := by
    change B v (w-c • v) = 0
    simp only [map_sub,map_smul,smul_eq_mul,c]
    field_simp [hvB.ne']
  have hw : w = z+c • v := by simp [z]
  have hT (u : E) : B (T u) v = 0 := by
    have H := riemann_metric_skew m hp hg hΓ u v v v
    change B (T u) v+B v (T u) = 0 at H
    rw [hsym v (T u)] at H
    linarith
  have hTv : T v = 0 := riemann_same _ _ _ _
  have hcurv : B (T w) w = B (T z) z := by
    rw [hw]
    have hsum : T (z+c • v) = T z := by
      change riemann m.Γ p (z+c • v) v v = _
      rw [riemann_add_first,riemann_smul_first,show riemann m.Γ p v v v = 0 from hTv,
        smul_zero,add_zero]
    rw [hsum,map_add,map_smul,smul_eq_mul,hT, mul_zero,add_zero]
  have hgram : B v v*B w w-(B v w)^2 = B v v*B z z := by
    rw [hw]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      hz,← hsym v z,zero_add,mul_zero,add_zero]
    ring
  change -K*(B v v*B w w-(B v w)^2) ≤ B (T w) w ∧ B (T w) w ≤ -k*(B v v*B w w-(B v w)^2)
  rw [hcurv,hgram]
  rcases eq_or_ne z 0 with he | hne
  · rw [he]
    simp [B,T,riemann]
  let α := √(B v v)
  let β := √(B z z)
  have ha : 0 < α := sqrt_pos.2 hvB
  have hb : 0 < β := sqrt_pos.2 (hpos z hne)
  have ha₂ : α^2 = B v v := sq_sqrt hvB.le
  have hb₂ : β^2 = B z z := sq_sqrt (hpos z hne).le
  let V := α⁻¹ • v
  let W := β⁻¹ • z
  have hV : B V V = 1 := by
    simp only [V,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,← ha₂]
    field_simp [ha.ne']
    ring
  have hW : B W W = 1 := by
    simp only [W,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,← hb₂]
    field_simp [hb.ne']
    ring
  have hVW : B V W = 0 := by
    simp only [V,W,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hz,mul_zero]
  have H := hpin V W hV hW hVW
  let Q := m.g p (riemann m.Γ p W V V) W
  have hq : B (T z) z = (α^2*β^2)*Q := by
    have hV' : α • V = v := by simp only [V,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hW' : β • W = z := by simp only [W,smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
    change B (riemann m.Γ p z v v) z = _
    rw [← hV',← hW',riemann_smul_first,riemann_smul_middle,riemann_smul_last]
    simp only [Q,B,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hd : 0 ≤ α^2*β^2 := by positivity
  rw [hq,← ha₂,← hb₂]
  change -K*(α^2*β^2) ≤ (α^2*β^2)*Q ∧ (α^2*β^2)*Q ≤ -k*(α^2*β^2)
  exact ⟨by rw [mul_comm (-K)]; exact mul_le_mul_of_nonneg_left H.1 hd,
    by rw [mul_comm (-k)]; exact mul_le_mul_of_nonneg_left H.2 hd⟩

private theorem matrix_curvature_eq_chart (a δ : ℝ) {p : XE} (hp : 0 < toCoordinates p 1)
    (v w : XE) :
    toCoordinates (curvature (lengthConnection a δ).Γ p v w) =
      curvature (connection 1 a δ one_ne_zero).Γ (toCoordinates p) (toCoordinates v) (toCoordinates w) := by
  let e := toCoordinates
  let m := connection 1 a δ one_ne_zero
  let pull := pullBilinear e.toContinuousLinearMap e.symm.toContinuousLinearMap
  have hΓ : DifferentiableAt ℝ m.Γ (e p) :=
    (metricChristoffel_contDiffAt (metric_posDef 1 a δ one_ne_zero hp)
      (fun i j => (metric_smooth 1 a δ hp i j).of_le (by decide))).differentiableAt le_rfl
  have hFD : HasFDerivAt m.Γ (fderiv ℝ m.Γ (e p)) (e p) :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := X) (F := X →L[ℝ] X →L[ℝ] X) hΓ
  have hD₁ : HasFDerivAt (fun x : XE => m.Γ (e x))
      ((fderiv ℝ m.Γ (e p)).comp e.toContinuousLinearMap) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := X) (G := X →L[ℝ] X →L[ℝ] X) p hFD e.hasFDerivAt
  have hd : HasFDerivAt (lengthConnection a δ).Γ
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

private theorem pairing_contDiffAt (a δ : ℝ) {p : XE} (hp : 0 < toCoordinates p 1) :
    ContDiffAt ℝ 2 (lengthConnection a δ).g p := by
  let e := toCoordinates
  let pull := pullBilinear e.toContinuousLinearMap (ContinuousLinearMap.id ℝ ℝ)
  have H := metricPairing_contDiffAt (g := metric 1 a δ) (x := e p)
    (fun i j => (metric_smooth 1 a δ hp i j).of_le (by decide))
  have hP : ContDiffAt ℝ 2 (⇑pull) (metricPairing (metric 1 a δ) (e p)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] ℝ)
      (F := XE →L[ℝ] XE →L[ℝ] ℝ) pull).contDiffAt
  exact hP.comp p (H.comp p e.contDiff.contDiffAt)

/-- The checked pinching gives both curvature bounds on every vector pair
in the chart used by the affine minimizing representatives. -/
theorem oscillatory_jacobi_bounds :
    ∃ a₀ > (0 : ℝ), ∀ (a δ : ℝ), 0 ≤ a → a ≤ a₀ → 0 < δ → δ ≤ 1 →
      ∀ p : Domain, ∀ v w : XE,
        let m := lengthConnection a δ
        let V := m.g p v v*m.g p w w-(m.g p v w)^2;
        -2*V ≤ m.g p (curvature m.Γ p v w) w ∧ m.g p (curvature m.Γ p v w) w ≤ -(1/2)*V := by
  obtain ⟨a₀,ha₀,hpin⟩ := sectional_pinching
  refine ⟨min a₀ 1,lt_min ha₀ zero_lt_one,?_⟩
  intro a δ ha ha₁ hδ hδ₁ p v w
  let m := lengthConnection a δ
  have hp : (p : XE) ∈ m.domain := p.2
  have hp' : 0 < toCoordinates (p : XE) 1 := p.2
  have hopen : IsOpen m.domain := halfSpace_open.preimage toCoordinates.continuous
  have hΓ : DifferentiableAt ℝ m.Γ (p : XE) :=
    (connection_contDiffAt a δ p.2).differentiableAt (by simp)
  have hpos : ∀ u ≠ (0 : XE), 0 < m.g p u u := by
    intro u hu
    have H := speed_lower_global ⟨ha,ha₁.trans (min_le_right _ _)⟩ ⟨hδ.le,hδ₁⟩ p.2 u
    exact sqrt_pos.mp ((div_pos (norm_pos_iff.mpr hu) (by positivity : 0 < 4*toCoordinates (p : XE) 1)).trans_le H)
  refine jacobi_bounds_of_orthonormal (hopen.mem_nhds hp) (pairing_contDiffAt a δ p.2) hΓ hpos ?_ v w
  intro v w hv hw hvw
  let e := toCoordinates
  let n := connection 1 a δ one_ne_zero
  have h := hpin a δ 2 ha (ha₁.trans (min_le_left _ _)) hδ hδ₁ (by norm_num)
    (e p) (e w) (e v) p.2
  have hs : √((2:ℝ)/2) = 1 := by norm_num
  simp only [hs,show (-(2:ℝ))/4 = -(1/2) by norm_num] at h
  have hv' : n.g (e p) (e v) (e v) = 1 := hv
  have hw' : n.g (e p) (e w) (e w) = 1 := hw
  have hvw' : n.g (e p) (e w) (e v) = 0 := by
    rw [n.symmetric _ p.2]
    exact hvw
  have H := h hw' hv' hvw'
  have he : m.g p (riemann m.Γ p w v v) w = n.g (e p)
      (riemann n.Γ (e p) (e w) (e v) (e v)) (e w) := by
    change n.g (e p) (e (curvature m.Γ p v w)) (e w) = _
    rw [matrix_curvature_eq_chart a δ p.2]
    rfl
  rw [he,n.symmetric _ p.2]
  exact H

open ParallelJacobi RadialJacobiIsometry NoConjugatePoints InterpolationTreeClipping
open private affine_speed from OscillatorySplitMinimization

/-- On an affine minimizing radial chord, curvature pinching gives both
endpoint index estimates for any Jacobi field based at the vertex. -/
theorem affine_jacobi_endpoint_index {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) {p q : Domain}
    (P : ChartCurve (lengthConnection a δ).domain p q)
    (hP : ∀ t ∈ J, HasDerivWithinAt P.vel
      (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t)
    (hL : P.length (lengthConnection a δ).g = lengthDist a δ p q)
    (hr : 0 < lengthDist a δ p q)
    (hsec : ∀ x : Domain, ∀ v w : XE,
      let m := lengthConnection a δ
      let S := m.g x v v*m.g x w w-(m.g x v w)^2;
      -2*S ≤ m.g x (curvature m.Γ x v w) w ∧ m.g x (curvature m.Γ x v w) w ≤ -(1/2)*S)
    {Y : ℝ → XE × XE}
    (hY : IsCovariantJacobi (lengthConnection a δ).Γ (fun t => (P.pos t,P.vel t)) Y)
    (hY₀ : (Y 0).1 = 0) :
    let m := lengthConnection a δ
    let r := lengthDist a δ p q
    let U := m.g q (P.vel 1) (Y 1).1/r
    let N := m.g q (Y 1).1 (Y 1).1
    let D := m.g q (Y 1).2 (Y 1).1
    N ≤ D ∧ D ≤ U^2 + ((√2*r)*cosh (√2*r)/sinh (√2*r))*(N-U^2) := by
  let m := lengthConnection a δ
  let r := lengthDist a δ p q
  let phase (t : ℝ) := (P.pos t,P.vel t)
  have he₀ : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have he₁ : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hσ (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt phase (spray (christoffelAcceleration m.Γ) (phase t)) J t :=
    (P.deriv t ht).prodMk (hP t ht)
  have hΓ (t : ℝ) (ht : t ∈ J) : DifferentiableAt ℝ m.Γ (P.pos t) :=
    (connection_contDiffAt a δ (P.mem ht)).differentiableAt (by simp)
  have hΓc : ContinuousOn m.Γ m.domain := fun z hz =>
    (connection_contDiffAt a δ hz).continuousAt.continuousWithinAt
  have hC : ContinuousOn (fun t => m.Γ (P.pos t) (P.vel t)) J :=
    (hΓc.comp (fun t ht => (P.deriv t ht).continuousWithinAt) P.mem).clm_apply P.vel_cont
  obtain ⟨B⟩ := exists_parallelFrame hC
  have hpv (z : Domain) (u : XE) (hu : u ≠ 0) : 0 < m.g z u u := by
    have hz : 0 < toCoordinates (z : XE) 1 := z.2
    exact sqrt_pos.mp ((div_pos (norm_pos_iff.mpr hu) (by positivity : 0 < 4*toCoordinates (z : XE) 1)).trans_le
      (speed_lower_global ha hδ hz u))
  have hnon (z : Domain) (u : XE) : 0 ≤ m.g z u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hpv z u hu).le
  obtain ⟨F,hF⟩ := exists_metric_frame (m.g (P.pos 0))
    (m.symmetric _ (P.mem he₀)) (hpv ⟨P.pos 0,P.mem he₀⟩)
  let L (t : ℝ) := (B.P t).comp F.toContinuousLinearMap
  let Q (t : ℝ) := F.symm.toContinuousLinearMap.comp (B.Q t)
  have hLQ (t : ℝ) (ht : t ∈ J) (w : XE) : L t (Q t w) = w := by
    simp only [L,Q,comp_apply,ContinuousLinearEquiv.coe_coe,F.apply_symm_apply,B.PQ t ht]
  have hmetric (t : ℝ) (ht : t ∈ J) (v w : XE) :
      m.g (P.pos t) (L t v) (L t w) = ⟪v,w⟫_ℝ :=
    (parallel_metric B hσ (fun t ht => P.mem ht) (F v) (F w) ht).trans (hF v w)
  have hQ (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt Q ((Q t).comp (m.Γ (P.pos t) (P.vel t))) J t := by
    let C := compL ℝ XE XE XE F.symm.toContinuousLinearMap
    have H := C.hasFDerivAt.comp_hasDerivWithinAt t (B.Qderiv t ht)
    simpa only [Q,C,compL_apply,comp_assoc] using H
  let A (t : ℝ) := (Q t).comp ((curvatureOperator m.Γ (P.pos t) (P.vel t)).comp (L t))
  let j (t : ℝ) := Q t (Y t).1
  let dj (t : ℝ) := Q t (Y t).2
  have hj (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt j (dj t) J t ∧
      HasDerivWithinAt dj (-(A t (j t))) J t := by
    have H := jacobi_in_parallel_coordinates (E := XE) (Γ := m.Γ) (γ := phase) L Q
      hQ hLQ (show IsCovariantJacobi m.Γ phase Y from hY)
      (U := P.vel) (l := 1) (fun _ _ => (one_smul ℝ _).symm) t ht
    simpa only [j,dj,A,one_pow,neg_smul,one_smul] using H
  have hpair (t : ℝ) (ht : t ∈ J) (u w : XE) :
      ⟪A t u,w⟫_ℝ = m.g (P.pos t) (curvature m.Γ (P.pos t) (P.vel t) (L t u)) (L t w) := by
    rw [← hmetric t ht]
    change m.g (P.pos t) (L t (Q t (curvature m.Γ (P.pos t) (P.vel t) (L t u)))) (L t w) = _
    rw [hLQ t ht]
  have hsym (t : ℝ) (ht : t ∈ J) (u w : XE) : ⟪A t u,w⟫_ℝ = ⟪u,A t w⟫_ℝ := by
    have H := riemann_jacobi_self_adjoint m
      ((halfSpace_open.preimage toCoordinates.continuous).mem_nhds (P.mem ht))
      (pairing_contDiffAt a δ (P.mem ht)) (hΓ t ht) (P.vel t) (L t u) (L t w)
    exact (hpair t ht u w).trans (H.trans
      ((m.symmetric _ (P.mem ht) _ _).trans ((hpair t ht w u).symm.trans (real_inner_comm _ _))))
  have hvel (t : ℝ) (ht : t ∈ J) : m.g (P.pos t) (P.vel t) (P.vel t) = r^2 := by
    have H := affine_speed P hP ht
    rw [hL] at H
    exact (sq_sqrt (hnon ⟨P.pos t,P.mem ht⟩ (P.vel t))).symm.trans (congrArg (·^2) H)
  have hA (t : ℝ) (ht : t ∈ J) (u : XE) :
      -(√2*r)^2*‖u‖^2 ≤ ⟪A t u,u⟫_ℝ ∧ ⟪A t u,u⟫_ℝ ≤ 0 := by
    rw [hpair t ht]
    have H := hsec ⟨P.pos t,P.mem ht⟩ (P.vel t) (L t u)
    have Hcs := pairing_sq_le (m.g (P.pos t)) (m.symmetric _ (P.mem ht))
      (hnon ⟨P.pos t,P.mem ht⟩) (P.vel t) (L t u)
    change -2*(m.g (P.pos t) (P.vel t) (P.vel t)*m.g (P.pos t) (L t u) (L t u) -
      (m.g (P.pos t) (P.vel t) (L t u))^2) ≤ _ ∧ _ at H
    rw [hvel t ht,hmetric t ht,real_inner_self_eq_norm_sq] at H Hcs
    rw [mul_pow,sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨by linarith only [H.1,sq_nonneg (m.g (P.pos t) (P.vel t) (L t u))],
      H.2.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr Hcs))⟩
  let e := r⁻¹ • F.symm (P.vel 0)
  have heL (t : ℝ) (ht : t ∈ J) : L t e = r⁻¹ • P.vel t := by
    change B.P t (F (r⁻¹ • F.symm (P.vel 0))) = _
    simp only [map_smul,F.apply_symm_apply]
    have H : B.P t (P.vel 0) = P.vel t := parallel_velocity B hσ ht
    rw [H]
  have hen : ‖e‖ = 1 := by
    have H := hmetric 0 he₀ e e
    rw [heL 0 he₀,real_inner_self_eq_norm_sq] at H
    simp only [map_smul,smul_apply,smul_eq_mul,hvel 0 he₀] at H
    have H' : (r⁻¹)*((r⁻¹)*r^2) = 1 := by
      field_simp [hr.ne']
      ring
    rw [H'] at H
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (H.symm.trans (by norm_num))
  have hker (t : ℝ) (ht : t ∈ J) : A t e = 0 := by
    have H : curvatureOperator m.Γ (P.pos t) (P.vel t) (P.vel t) = 0 := riemann_same _ _ _ _
    change Q t (curvatureOperator m.Γ (P.pos t) (P.vel t) (L t e)) = _
    rw [heL t ht,map_smul,H,smul_zero,map_zero]
  have hj0 : j 0 = 0 := by simp [j,hY₀]
  have H := jacobi_endpoint_index_split (mul_pos (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) hr)
    hen hker hj0 (fun t ht => (hj t ht).1) (fun t ht => (hj t ht).2) hsym hA
  have Hn := hmetric 1 he₁ (j 1) (j 1)
  have Hi := hmetric 1 he₁ (dj 1) (j 1)
  have Hu := hmetric 1 he₁ (j 1) e
  rw [real_inner_self_eq_norm_sq] at Hn
  simp only [j,dj,hLQ 1 he₁,P.finish] at Hn Hi
  rw [heL 1 he₁] at Hu
  simp only [j,hLQ 1 he₁,P.finish,map_smul,smul_eq_mul,
    m.symmetric q q.2 (Y 1).1 (P.vel 1),← div_eq_inv_mul] at Hu
  dsimp only at H
  rw [← Hn,← Hi,← Hu] at H
  exact H

/-- The radial component of a based Jacobi field is linear in affine time. -/
theorem radial_endpoint_pairing {a δ : ℝ} {p q : Domain}
    (P : ChartCurve (lengthConnection a δ).domain p q)
    (hP : ∀ t ∈ J, HasDerivWithinAt P.vel
      (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t)
    {Y : ℝ → XE × XE}
    (hY : IsCovariantJacobi (lengthConnection a δ).Γ (fun t => (P.pos t,P.vel t)) Y)
    (hY₀ : (Y 0).1 = 0) :
    (lengthConnection a δ).g q (P.vel 1) (Y 1).2 =
      (lengthConnection a δ).g q (P.vel 1) (Y 1).1 := by
  let m := lengthConnection a δ
  let f (t : ℝ) := m.g (P.pos t) (P.vel t) (Y t).1
  let d (t : ℝ) := m.g (P.pos t) (P.vel t) (Y t).2
  have hf (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt f (d t) J t := by
    have H := m.pairing_deriv (P.deriv t ht) (P.mem ht) (hP t ht) (hY t ht).1
    simpa only [f,d,m,neg_add_cancel,sub_add_cancel,map_zero,ContinuousLinearMap.zero_apply,zero_add] using H
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt d 0 J t := by
    have H := m.pairing_deriv (P.deriv t ht) (P.mem ht) (hP t ht) (hY t ht).2
    have hh := riemann_metric_skew m ((halfSpace_open.preimage toCoordinates.continuous).mem_nhds (P.mem ht))
      (pairing_contDiffAt a δ (P.mem ht))
      ((connection_contDiffAt a δ (P.mem ht)).differentiableAt (by simp))
      (Y t).1 (P.vel t) (P.vel t) (P.vel t)
    rw [m.symmetric _ (P.mem ht) (riemann m.Γ (P.pos t) (Y t).1 (P.vel t) (P.vel t)) (P.vel t)] at hh
    have hz : m.g (P.pos t) (P.vel t) (curvature m.Γ (P.pos t) (P.vel t) (Y t).1) = 0 := by
      change m.g (P.pos t) (P.vel t) (riemann m.Γ (P.pos t) (Y t).1 (P.vel t) (P.vel t)) = 0
      linarith only [hh]
    have hz' : (lengthConnection a δ).g (P.pos t) (P.vel t)
        (curvature (lengthConnection a δ).Γ (P.pos t) (P.vel t) (Y t).1) = 0 := hz
    simpa only [d,m,neg_add_cancel,sub_add_cancel,sub_add_eq_add_sub,add_neg_cancel_right,
      map_zero,ContinuousLinearMap.zero_apply,zero_add,map_neg,hz',neg_zero] using H
  have hconst {F : ℝ → ℝ} (h : ∀ s ∈ J, HasDerivWithinAt F 0 J s) {t : ℝ} (ht : t ∈ J) :
      F t = F 0 := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' h (fun _ _ => le_rfl) t ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [norm_zero,zero_mul] using H))
  have hd₀ (s : ℝ) (hs : s ∈ J) : d s = d 0 := hconst hd hs
  have hlin (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt (fun t => f t-t*d 0) 0 J s := by
    simpa only [id_eq,one_mul,hd₀ s hs,sub_self] using
      (hf s hs).sub (((hasDerivAt_id s).mul_const (d 0)).hasDerivWithinAt (s := J))
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have H := hconst hlin h1
  simp only [one_mul,zero_mul,sub_zero] at H
  have hf₀ : f 0 = 0 := by simp [f,hY₀]
  rw [hf₀,sub_eq_zero] at H
  have HH := (hd₀ 1 h1).trans H.symm
  simpa only [d,f,P.finish] using HH

/-- Vary the minimizing radial chord when its endpoint moves along the
affine side. The derivative of the terminal velocity is expressed in the
same coordinates as the checked metric. -/
def HasRadialVariationAlong {a δ : ℝ} {x y : Domain}
    (b : Domain) (P : ChartCurve (lengthConnection a δ).domain x y) : Prop :=
  let m := lengthConnection a δ
  ∃ W : ℝ → XE, ∀ s (hs : s ∈ Ioo (0 : ℝ) 1),
    let q : Domain := ⟨P.pos s,P.mem (Ioo_subset_Icc_self hs)⟩
    ∃ C : ChartCurve m.domain b q, ∃ Y : ℝ → XE × XE,
      (∀ t ∈ J, HasDerivWithinAt C.vel (-(m.Γ (C.pos t) (C.vel t) (C.vel t))) J t) ∧
      C.length m.g = lengthDist a δ b q ∧
      IsCovariantJacobi m.Γ (fun t => (C.pos t,C.vel t)) Y ∧
      (Y 0).1 = 0 ∧ (Y 1).1 = P.vel s ∧ W s = C.vel 1 ∧
      HasDerivAt W ((Y 1).2-m.Γ (P.pos s) (P.vel s) (W s)) s

/-- Curvature pinching and a radial variation along a side give exact
Euclidean and hyperbolic vertex comparison for its distance profile. -/
theorem affine_vertex_comparison_of_radial_variation {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {x y b : Domain} (P : ChartCurve (lengthConnection a δ).domain x y)
    (hP : ∀ t ∈ J, HasDerivWithinAt P.vel
      (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t)
    (hL : P.length (lengthConnection a δ).g = lengthDist a δ x y)
    (hsec : ∀ p : Domain, ∀ v w : XE,
      let m := lengthConnection a δ
      let S := m.g p v v*m.g p w w-(m.g p v w)^2;
      -2*S ≤ m.g p (curvature m.Γ p v w) w ∧ m.g p (curvature m.Γ p v w) w ≤ -(1/2)*S)
    (hvar : HasRadialVariationAlong b P)
    (hn : ∀ s ∈ Ioo (0 : ℝ) 1, P.pos s ≠ (b : XE))
    (t : I) :
    let l := lengthDist a δ x y
    let r := lengthDist a δ b (⟨P.pos t,P.mem t.2⟩ : Domain)
    r^2 ≤ euclideanModelSq (lengthDist a δ b x) (lengthDist a δ b y) l t ∧
      (0 < l → hyperbolicModelSq 2 (lengthDist a δ b x) (lengthDist a δ b y) l t ≤ r^2) := by
  let m := lengthConnection a δ
  let l := lengthDist a δ x y
  let q (s : I) : Domain := ⟨P.pos s,P.mem s.2⟩
  let r (s : ℝ) := lengthDist a δ b (q (projIcc 0 1 zero_le_one s))
  have hrJ (s : ℝ) (hs : s ∈ J) :
      r s = lengthDist a δ b ⟨P.pos s,P.mem hs⟩ := by
    rw [show r s = lengthDist a δ b (q (projIcc 0 1 zero_le_one s)) from rfl,projIcc_of_mem _ hs]
  have hr₀ : r 0 = lengthDist a δ b x := by
    rw [hrJ _ ⟨le_rfl,zero_le_one⟩]
    congr 1
    exact Subtype.ext P.start
  have hr₁ : r 1 = lengthDist a δ b y := by
    rw [hrJ _ ⟨zero_le_one,le_rfl⟩]
    congr 1
    exact Subtype.ext P.finish
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  have hr0 (s : ℝ) : 0 ≤ r s :=
    @dist_nonneg Domain (lengthMetric ha hδ).toPseudoMetricSpace b (q (projIcc 0 1 zero_le_one s))
  have hrp (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < r s := by
    have H := @dist_pos Domain (lengthMetric ha hδ) b (q ⟨s,Ioo_subset_Icc_self hs⟩)
    exact (hrJ s (Ioo_subset_Icc_self hs)).symm ▸ H.mpr
      (fun he => (hn s hs) (congrArg Subtype.val he).symm)
  have hcq : Continuous q := by
    have hp : ContinuousOn P.pos J := fun s hs => (P.deriv s hs).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.mp hp).subtype_mk _
  have hrc : Continuous r := by
    have H : Continuous (fun z : Domain => dist b z) := continuous_const.dist continuous_id
    exact H.comp (hcq.comp continuous_projIcc)
  have htri₁ : r 0 ≤ r 1+l := by
    rw [hr₀,hr₁]
    have H := @dist_triangle Domain (lengthMetric ha hδ).toPseudoMetricSpace b y x
    change lengthDist a δ b x ≤ lengthDist a δ b y+lengthDist a δ y x at H
    exact H.trans_eq (by rw [lengthDist_comm a δ y x])
  have htri₂ : l ≤ r 0+r 1 := by
    rw [hr₀,hr₁]
    have H := @dist_triangle Domain (lengthMetric ha hδ).toPseudoMetricSpace x b y
    change l ≤ lengthDist a δ x b+lengthDist a δ b y at H
    exact H.trans_eq (by rw [lengthDist_comm a δ x b])
  obtain ⟨W,hW⟩ := hvar
  let A (s : ℝ) := m.g (P.pos s) (W s) (P.vel s)
  let u (s : ℝ) := A s/r s
  have hder (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ I₀ : ℝ, HasDerivAt r (u s) s ∧ HasDerivAt A I₀ s ∧
        l^2 ≤ I₀ ∧ I₀ ≤ (u s)^2 + (√2*r s)*cosh (√2*r s)/sinh (√2*r s)*(l^2-(u s)^2) := by
    have hsJ := Ioo_subset_Icc_self hs
    have hm : J ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    let z := q ⟨s,hsJ⟩
    obtain ⟨C,Y,hC,hCL,hY,hY₀,hY₁,hW₀,hWd⟩ := hW s hs
    have hCvel : √(m.g z (W s) (W s)) = r s := by
      rw [hrJ s hsJ,hW₀]
      have H := affine_speed C hC (show (1 : ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
      simpa only [C.finish,hCL] using H
    have hevent : (fun s => √(m.g (P.pos s) (W s) (W s))) =ᶠ[𝓝 s] r := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
      obtain ⟨C,_,hC,hCL,_,_,_,hzW,_⟩ := hW z hz
      rw [hrJ z (Ioo_subset_Icc_self hz),hzW]
      have H := affine_speed C hC (show (1 : ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
      simpa only [C.finish,hCL] using H
    have hrpos := hrp s hs
    have hEs : 0 < m.g z (W s) (W s) := sqrt_pos.mp (hCvel.symm ▸ hrpos)
    have hpos := (P.deriv s hsJ).hasDerivAt hm
    have hv := (hP s hsJ).hasDerivAt hm
    have hE := m.pairing_deriv hpos.hasDerivWithinAt (P.mem hsJ)
      hWd.hasDerivWithinAt hWd.hasDerivWithinAt (S := univ)
    rw [hasDerivWithinAt_univ] at hE
    have hnE : HasDerivAt (fun s => m.g (P.pos s) (W s) (W s))
        (2*m.g (P.pos s) (W s) (Y 1).2) s := by
      simpa only [m,sub_add_cancel,(lengthConnection a δ).symmetric _ (P.mem hsJ) (Y 1).2 (W s),two_mul] using hE
    have hR := ((hnE.sqrt hEs.ne').congr_of_eventuallyEq hevent.symm)
    have hrpair := radial_endpoint_pairing C hC hY hY₀
    rw [← hW₀,hY₁] at hrpair
    have hDr : HasDerivAt r (u s) s := by
      convert hR using 1
      change A s/r s = 2*m.g z (W s) (Y 1).2/(2*√(m.g z (W s) (W s)))
      rw [hCvel,hrpair]
      dsimp only [A]
      ring
    let I₀ := m.g z (Y 1).2 (P.vel s)
    have hAl := m.pairing_deriv hpos.hasDerivWithinAt (P.mem hsJ)
      hWd.hasDerivWithinAt hv.hasDerivWithinAt (S := univ)
    rw [hasDerivWithinAt_univ] at hAl
    have hA : HasDerivAt A I₀ s := by
      simpa only [A,I₀,z,q,m,sub_add_cancel,neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,add_zero] using hAl
    have hside : m.g z (P.vel s) (P.vel s) = l^2 := by
      have hh := affine_speed P hP hsJ
      rw [hL] at hh
      have H := (congrArg (·^2) hh)
      have hz : 0 ≤ m.g z (P.vel s) (P.vel s) := by
        by_cases H : P.vel s = 0
        · simp [H]
        · have hpz : 0 < toCoordinates (z : XE) 1 := z.2
          have Hb := speed_lower_global ha hδ hpz (P.vel s)
          exact (sqrt_pos.mp ((div_pos (norm_pos_iff.mpr H) (by positivity : 0 < 4*toCoordinates (z : XE) 1)).trans_le Hb)).le
      change (√(m.g z (P.vel s) (P.vel s)))^2 = l^2 at H
      rw [sq_sqrt hz] at H
      exact H
    have H := affine_jacobi_endpoint_index ha hδ C hC hCL
      (by rw [← hrJ s hsJ]; exact hrpos) hsec hY hY₀
    dsimp only at H
    rw [← hrJ s hsJ,hY₁,← hW₀,hside] at H
    exact ⟨I₀,hDr,hA,H⟩
  choose i hi using hder
  let ddu (s : ℝ) := if hs : s ∈ Ioo (0 : ℝ) 1 then (i s hs-(u s)^2)/r s else 0
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt r (u s) s := (hi s hs).1
  have hdd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt u (ddu s) s := by
    have H := ((hi s hs).2.1.div (hd s hs) (hrp s hs).ne')
    convert H using 1
    simp only [ddu,dif_pos hs,u]
    field_simp [(hrp s hs).ne']
    ring
  have hb₀ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 2*l^2 ≤ 2*((u s)^2+r s*ddu s) := by
    have He : r s*ddu s = i s hs-(u s)^2 := by
      simp only [ddu,dif_pos hs]
      field_simp [(hrp s hs).ne']
    rw [He]
    linarith only [(hi s hs).2.2.1]
  have hb₁ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      (√2)^2*cosh (√2*r s)*(u s)^2+√2*sinh (√2*r s)*ddu s ≤
        (√2*l)^2*cosh (√2*r s) := by
    let k := √(2:ℝ)
    have hk : 0 < k := sqrt_pos.2 (by norm_num)
    have hsinh : 0 < sinh (k*r s) := sinh_pos_iff.mpr (mul_pos hk (hrp s hs))
    have Hi := (hi s hs).2.2.2
    change i s hs ≤ (u s)^2 + (k*r s)*cosh (k*r s)/sinh (k*r s)*(l^2-(u s)^2) at Hi
    have H : i s hs-(u s)^2 ≤ ((k*r s)*cosh (k*r s)*(l^2-(u s)^2))/sinh (k*r s) := by
      rw [← div_mul_eq_mul_div]
      linarith only [Hi]
    have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hsinh).mp H) hk.le
    have Hd : r s*ddu s = i s hs-(u s)^2 := by
      simp only [ddu,dif_pos hs]
      field_simp [(hrp s hs).ne']
    rw [← Hd] at hh
    apply (mul_le_mul_right (hrp s hs)).mp
    change (k^2*cosh (k*r s)*(u s)^2+k*sinh (k*r s)*ddu s)*r s ≤
      ((k*l)^2*cosh (k*r s))*r s
    nlinarith only [hh]
  have H := comparisons_of_radius_second (κ := √2) (sqrt_pos.2 (by norm_num)) hrc.continuousOn
    hd hdd hb₀ hb₁ t (fun s _ => hr0 s) htri₁ htri₂
  rw [hr₀,hr₁,hrJ t t.2,sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at H
  exact H

/-- The outstanding geometric input is the existence of radial variations
for affine minimizing sides which do not pass through the vertex. -/
def HasRadialVariations (a δ : ℝ) : Prop :=
  ∀ (b x y : Domain) (P : ChartCurve (lengthConnection a δ).domain x y),
    (∀ t ∈ J, HasDerivWithinAt P.vel
      (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t) →
    P.length (lengthConnection a δ).g = lengthDist a δ x y →
    (∀ s ∈ Ioo (0 : ℝ) 1, P.pos s ≠ (b : XE)) →
    HasRadialVariationAlong b P

private theorem metric_segment_vertex_comparisons {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : ∀ p : Domain, ∀ v w : XE,
      let m := lengthConnection a δ
      let S := m.g p v v*m.g p w w-(m.g p v w)^2;
      -2*S ≤ m.g p (curvature m.Γ p v w) w ∧ m.g p (curvature m.Γ p v w) w ≤ -(1/2)*S)
    {x y : Domain} (γ : I → Domain)
    (hx : γ 0 = x) (hy : γ 1 = y)
    (hs : ∀ s t : I, lengthDist a δ (γ s) (γ t) = |(s:ℝ)-t| * lengthDist a δ x y)
    (b : Domain)
    (hvar : ∀ P : ChartCurve (lengthConnection a δ).domain x y,
      (∀ t : I, (γ t : XE) = P.pos t) →
      (∀ t ∈ J, HasDerivWithinAt P.vel
        (-(lengthConnection a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t) →
      P.length (lengthConnection a δ).g = lengthDist a δ x y →
      (∀ s ∈ Ioo (0 : ℝ) 1, P.pos s ≠ (b : XE)) →
      HasRadialVariationAlong b P)
    (t : I) :
    let l := lengthDist a δ x y
    lengthDist a δ b (γ t)^2 ≤ euclideanModelSq (lengthDist a δ b x) (lengthDist a δ b y) l t ∧
      (x ≠ y → hyperbolicModelSq 2 (lengthDist a δ b x) (lengthDist a δ b y) l t ≤
        lengthDist a δ b (γ t)^2) := by
  let l := lengthDist a δ x y
  by_cases hb : ∃ s : I, γ s = b
  · obtain ⟨s,rfl⟩ := hb
    have H := comparisons_of_vertex_on_segment (t₀ := s) (L := l) (κ := √2)
      (@dist_nonneg Domain (lengthMetric ha hδ).toPseudoMetricSpace x y) (sqrt_pos.2 (by norm_num)) t
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at H
    have h (u : I) : lengthDist a δ (γ s) (γ u) = |(u:ℝ)-s| * l :=
      (hs s u).trans (by rw [abs_sub_comm])
    have h₀ : lengthDist a δ (γ s) x = |0-(s:ℝ)| * l := hx ▸ h 0
    have h₁ : lengthDist a δ (γ s) y = |1-(s:ℝ)| * l := hy ▸ h 1
    rw [← h t,← h₀,← h₁] at H
    exact ⟨H.1,fun hne => H.2 (@dist_pos Domain (lengthMetric ha hδ) x y |>.mpr hne)⟩
  · obtain ⟨P,_,hP,hL,hmatch⟩ := affine_representation ha hδ γ hx hy hs
    have hn (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : P.pos s ≠ (b : XE) := by
      intro he
      exact hb ⟨⟨s,Ioo_subset_Icc_self hs⟩,Subtype.ext ((hmatch ⟨s,Ioo_subset_Icc_self hs⟩).trans he)⟩
    have H := affine_vertex_comparison_of_radial_variation ha hδ P hP hL hsec (hvar P hmatch hP hL hn) hn t
    dsimp only at H
    have he : (⟨P.pos t,P.mem t.2⟩ : Domain) = γ t := Subtype.ext (hmatch t).symm
    rw [he] at H
    exact ⟨H.1,fun hne => H.2 (@dist_pos Domain (lengthMetric ha hδ) x y |>.mpr hne)⟩

open OscillatoryChordHeight

/-- On the oscillatory metric the existence of radial variations supplies the
triangle comparisons and the affine interpolation required by the depth proof. -/
theorem oscillatory_vertex_comparisons_of_radial_variations :
    ∃ a₀ > (0 : ℝ), ∀ (a δ : ℝ) (ha : a ∈ J) (hδ : δ ∈ J),
      a ≤ a₀ → 0 < δ → HasRadialVariations a δ →
      letI : MetricSpace Domain := lengthMetric ha hδ
      ∃ g : Interpolation Domain, HasMinimizingChartChords a δ (Equiv.refl Domain) g ∧
        EndpointSpeed g ∧ CatZeroVertexComparison g ∧ CbbVertexComparison g 2 ∧ SquareComparison g 2 := by
  obtain ⟨a₀,ha₀,hpin⟩ := oscillatory_jacobi_bounds
  refine ⟨a₀,ha₀,fun a δ ha hδ haa hδp hvar => ?_⟩
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  choose γ hx hy hγ using exists_metric_segment ha hδ
  have H (b x y : Domain) (t : I) :=
    metric_segment_vertex_comparisons ha hδ (hpin a δ ha.1 haa hδp hδ.2)
      (γ x y) (hx x y) (hy x y) (hγ x y) b (fun P _ => hvar b x y P) t
  have hmatch (x y z : Domain) (t : I)
      (hxz : lengthDist a δ x z = (t:ℝ)*lengthDist a δ x y)
      (hzy : lengthDist a δ z y = (1-(t:ℝ))*lengthDist a δ x y) :
      γ x y t = z := by
    have HH := (H z x y t).1
    rw [lengthDist_comm a δ z x,hxz,hzy,euclideanModelSq] at HH
    have hzero : (1-(t:ℝ))*((t:ℝ)*lengthDist a δ x y)^2 +
        (t:ℝ)*((1-(t:ℝ))*lengthDist a δ x y)^2 -
        (1-(t:ℝ))*(t:ℝ)*lengthDist a δ x y^2 = 0 := by ring
    rw [hzero] at HH
    apply @MetricSpace.eq_of_dist_eq_zero Domain (lengthMetric ha hδ) (γ x y t) z
    have hn : 0 ≤ lengthDist a δ z (γ x y t) :=
      @dist_nonneg Domain (lengthMetric ha hδ).toPseudoMetricSpace z (γ x y t)
    change lengthDist a δ (γ x y t) z = 0
    rw [lengthDist_comm a δ (γ x y t) z]
    nlinarith only [HH,hn]
  obtain ⟨g,hs,hcat⟩ := exists_interpolation_of_vertex_comparison ha hδ
    (fun p x y z t hx hy => (hmatch x y z t hx hy) ▸
      (lengthDist_comm a δ p (γ x y t) ▸ (H p x y t).1) |> fun H' => by
        simpa only [lengthDist_comm a δ p x,lengthDist_comm a δ p y] using H')
  have hcbb : CbbVertexComparison g 2 := by
    refine ⟨fun h => (by norm_num at h),?_⟩
    intro _ b x y t hne
    have he : γ x y t = g.interp x y t := hmatch x y (g.interp x y t) t
      ((dist_comm _ _).trans (hs x y t).1) (hs x y t).2
    have HH := (H b x y t).2 hne
    rw [he,lengthDist_comm a δ b x,lengthDist_comm a δ b y,lengthDist_comm a δ b (g.interp x y t)] at HH
    exact HH
  exact ⟨g,hasMinimizingChartChords ha hδ g hs,hs,hcat,hcbb,
    squareComparison_of_triangleComparison (by norm_num) hcat hcbb⟩

open EndpointJacobi

/-- Near any fixed vertex the existing short exponential supplies the
radial variation, with endpoint derivative and covariant velocity checked. -/
theorem exists_local_radial_variations {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (b : Domain) :
    ∃ r > (0 : ℝ), ∀ {x y : Domain} (P : ChartCurve (lengthConnection a δ).domain x y),
      (∀ s ∈ Ioo (0 : ℝ) 1, P.pos s ∈ ball (b : XE) r) → HasRadialVariationAlong b P := by
  let m := lengthConnection a δ
  have hb : (b : XE) ∈ m.domain := b.2
  have ho : IsOpen m.domain := halfSpace_open.preimage toCoordinates.continuous
  have hΓ := (connection_contDiffAt a δ b.2).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨V,hVo,hV₀,hVseg,hV⟩ := endpoint_variation g (christoffel_spray_contDiffAt hΓ)
  let k := 1/(4*(toCoordinates (b : XE) 1+1))
  have hbY : 0 < toCoordinates (b : XE) 1 := b.2
  have hk : 0 < k := by dsimp [k]; positivity
  have hspeed : ∀ᶠ z in 𝓝 (b : XE), ∀ w, k*‖w‖ ≤ √(m.g z w w) := by
    have hu := ((continuous_apply 1).comp toCoordinates.continuous).continuousAt.tendsto.eventually
      (Iio_mem_nhds (lt_add_one (toCoordinates (b : XE) 1)))
    filter_upwards [ho.mem_nhds hb,hu] with z hz hzy w
    have H := speed_lower_global ha hδ (show 0 < toCoordinates z 1 from hz) w
    change toCoordinates z 1 < toCoordinates (b : XE) 1+1 at hzy
    have hp : 0 < toCoordinates z 1 := hz
    have Hd : k*‖w‖ ≤ ‖w‖/(4*toCoordinates z 1) := by
      rw [show k*‖w‖ = ‖w‖/(4*(toCoordinates (b : XE) 1+1)) by simp [k,one_div,div_eq_mul_inv,mul_comm]]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hzy.le (by norm_num))
    exact Hd.trans H
  have hpsd (z : XE) (hz : z ∈ m.domain) (u : XE) : 0 ≤ m.g z u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hp : 0 < toCoordinates z 1 := hz
      have H := speed_lower_global ha hδ hp u
      exact (sqrt_pos.mp ((div_pos (norm_pos_iff.mpr hu) (by positivity : 0 < 4*toCoordinates z 1)).trans_le H)).le
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.mp
    ((eventually_distance_eq_log_of_speed_lower g hΓ ho hb hpsd hk hspeed).and
      (hVo.mem_nhds hV₀))
  refine ⟨r,hr,?_⟩
  intro x y P hP
  let W (s : ℝ) := (g.path (g.endpointChart.symm (b,P.pos s)) 1).2
  refine ⟨W,?_⟩
  intro s hs
  have hsJ := Ioo_subset_Icc_self hs
  let q : Domain := ⟨P.pos s,P.mem hsJ⟩
  let z : XE × XE := (b,q)
  have hz : z ∈ ball ((b : XE),(b : XE)) r := by
    change max (dist (b : XE) b) (dist (P.pos s) b) < r
    rw [dist_self]
    exact max_lt_iff.mpr ⟨hr,hP s hs⟩
  obtain ⟨⟨hseg,hstay,hL⟩,hzV⟩ := hnear hz
  let C := segmentCurve g hseg hstay
  obtain ⟨D,hD,hJac⟩ := hV z hzV
  let φ (t : ℝ) := g.path (g.endpointChart.symm z) t
  let Y₀ (t : ℝ) := D t (0,P.vel s)
  let Y := toCovariant m.Γ φ Y₀
  obtain ⟨hPhase,hY0,hY1,_⟩ := hJac (0,P.vel s)
  have hY : IsCovariantJacobi m.Γ φ Y :=
    (phaseJacobi_iff_covariant g hseg.1.2
      (fun t ht => (connection_contDiffAt a δ (hstay t ht)).differentiableAt (by simp))
      (fun t ht => eventually_of_mem (ho.mem_nhds (hstay t ht)) (fun u hu => m.torsion_free u hu)) Y₀).mp hPhase
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hzD : HasDerivAt (fun t : ℝ => ((b : XE),P.pos t)) (0,P.vel s) s :=
    (hasDerivAt_const s (b : XE)).prodMk ((P.deriv s hsJ).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  let G (z : XE × XE) := g.path (g.endpointChart.symm z) 1
  have hG : HasFDerivAt G (D 1) z := hD 1 h1
  have hD₁ : HasDerivAt (fun t : ℝ => G (b,P.pos t)) (D 1 (0,P.vel s)) s :=
    HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ) (E := XE × XE) (F := XE × XE)
      (l := G) s hG hzD (show z = ((b : XE),P.pos s) from rfl)
  have hW : HasDerivAt W (Y₀ 1).2 s :=
    (ContinuousLinearMap.snd ℝ XE XE).hasFDerivAt.comp_hasDerivAt s hD₁
  have hYend : (Y 1).1 = P.vel s := hY1
  have he : (Y 1).2-m.Γ (P.pos s) (P.vel s) (W s) = (Y₀ 1).2 := by
    change (Y₀ 1).2+m.Γ (φ 1).1 (φ 1).2 (Y₀ 1).1-m.Γ (P.pos s) (P.vel s) (W s) = _
    have hpos : (φ 1).1 = P.pos s := C.finish
    rw [hpos,hY1]
    change (Y₀ 1).2+m.Γ (P.pos s) (W s) (P.vel s)-m.Γ (P.pos s) (P.vel s) (W s) = _
    rw [m.torsion_free _ (P.mem hsJ),add_sub_cancel_right]
  have hC (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt C.vel
      (-(m.Γ (C.pos t) (C.vel t) (C.vel t))) J t :=
    (ContinuousLinearMap.snd ℝ XE XE).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hseg.1.2 t ht)
  exact ⟨C,Y,hC,(length_segmentCurve g hseg hstay).trans hL.symm,hY,hY0,hYend,rfl,
    hW.congr_deriv he.symm⟩

/-- For every vertex there is a positive radius on which both comparisons
hold for the actual length metric, even when the vertex lies on the side. -/
theorem oscillatory_local_vertex_comparisons :
    ∃ a₀ > (0 : ℝ), ∀ (a δ : ℝ), a ∈ J → δ ∈ J →
      a ≤ a₀ → 0 < δ → ∀ b : Domain, ∃ ε > (0 : ℝ),
      ∀ {x y : Domain}, lengthDist a δ b x < ε → lengthDist a δ b y < ε →
        ∀ γ : I → Domain, γ 0 = x → γ 1 = y →
          (∀ s t : I, lengthDist a δ (γ s) (γ t) = |(s:ℝ)-t| * lengthDist a δ x y) →
          ∀ t : I,
            let l := lengthDist a δ x y
            lengthDist a δ b (γ t)^2 ≤ euclideanModelSq (lengthDist a δ b x) (lengthDist a δ b y) l t ∧
              (x ≠ y → hyperbolicModelSq 2 (lengthDist a δ b x) (lengthDist a δ b y) l t ≤
                lengthDist a δ b (γ t)^2) := by
  obtain ⟨a₀,ha₀,hpin⟩ := oscillatory_jacobi_bounds
  refine ⟨a₀,ha₀,?_⟩
  intro a δ ha hδ haa hδp b
  obtain ⟨r,hr,hlocal⟩ := exists_local_radial_variations ha hδ b
  let k := 1/(4*(toCoordinates (b : XE) 1+r))
  have hb : 0 < toCoordinates (b : XE) 1 := b.2
  have hk : 0 < k := by dsimp [k]; positivity
  let ε := k*r/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro x y hbx hby γ hx hy hs t
  have hinside (s : I) : (γ s : XE) ∈ ball (b : XE) r := by
    have H := coordinate_cap_le ha hδ b (γ s) hr.le
    change k*min r (dist (γ s : XE) b) ≤ lengthDist a δ b (γ s) at H
    have ht := @dist_triangle Domain (lengthMetric ha hδ).toPseudoMetricSpace b x (γ s)
    change lengthDist a δ b (γ s) ≤ lengthDist a δ b x+lengthDist a δ x (γ s) at ht
    have hL := @dist_triangle Domain (lengthMetric ha hδ).toPseudoMetricSpace x b y
    change lengthDist a δ x y ≤ lengthDist a δ x b+lengthDist a δ b y at hL
    rw [lengthDist_comm a δ x b] at hL
    have hz : lengthDist a δ x (γ s) = (s:ℝ)*lengthDist a δ x y := by
      have hh := hs 0 s
      change lengthDist a δ (γ 0) (γ s) = |(0:ℝ)-(s:ℝ)| * lengthDist a δ x y at hh
      simpa only [hx,zero_sub,abs_neg,abs_of_nonneg s.2.1] using hh
    have hd : 0 ≤ lengthDist a δ x y :=
      @dist_nonneg Domain (lengthMetric ha hδ).toPseudoMetricSpace x y
    have hn := mul_le_of_le_one_left hd s.2.2
    have hh : k*min r (dist (γ s : XE) b) < k*r := by
      dsimp only [ε] at hbx hby
      linarith only [H,ht,hL,hz,hn,hbx,hby,mul_pos hk hr]
    exact (min_lt_iff.mp ((mul_lt_mul_left hk).mp hh)).resolve_left (lt_irrefl _)
  apply metric_segment_vertex_comparisons ha hδ (hpin a δ ha.1 haa hδp hδ.2) γ hx hy hs b _ t
  intro P hmatch _ _ _
  exact hlocal P (fun s hs => by
    rw [← hmatch ⟨s,Ioo_subset_Icc_self hs⟩]
    exact hinside ⟨s,Ioo_subset_Icc_self hs⟩)

end
end KKM.OscillatoryHadamard
