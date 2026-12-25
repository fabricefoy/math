import VariationalFlow
import MetricGeodesicChart
import AmbientChartDistance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The normal length chart of the short Christoffel geodesics. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.CurvedNormalChart

open KKM.ShortGeodesicChart KKM.GaussLemma KKM.VariationalFlow KKM.NormalChartLength

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem contDiffOn_one {f : F → F} {D : F → F →L[ℝ] F} {U : Set F}
    (hU : IsOpen U) (hD : ∀ v ∈ U, HasFDerivAt f (D v) v)
    (hc : ContinuousOn D U) : ContDiffOn ℝ 1 f U := by
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr ⟨?_, by simp, ?_⟩
  · exact fun v hv => (hD v hv).differentiableAt.differentiableWithinAt
  · exact contDiffOn_zero.mpr (hc.congr fun v hv => (hD v hv).fderiv)

/-- A metric connection with smooth Christoffel operators gives the
differentiable normal chart of its actual geodesic ODE. Coordinates are
chosen with the tangent inner product at the center. -/
theorem exists_normalChart {m : MetricConnection F} {p : F}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpos : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    (hinner : ∀ v w, m.g p v w = ⟪v, w⟫_ℝ) :
    ∃ c : Data F, c.center = p ∧ c.g = m.g ∧
      c.exp = (fun v => g.endpoint (p, v)) ∧ c.target ⊆ m.domain ∧
      ∀ q, ∀ hq : q ∈ c.target, ∀ t ∈ Icc 0 (1 : ℝ),
        (c.radialCurve hq).pos t = (g.path (p, c.log q) t).1 := by
  obtain ⟨r, hr, D, hDc, hD⟩ := shortExponential_normalDifferential g hΓ (hdom.mem_nhds hp)
  let f := fun v : F => g.endpoint (p, v)
  have hfc : ContDiffOn ℝ 1 f (ball 0 r) :=
    contDiffOn_one isOpen_ball (fun v hv => (hD v hv).1) hDc
  have hf₀ : ContDiffAt ℝ 1 f 0 := hfc.contDiffAt (ball_mem_nhds _ hr)
  let ident : F ≃L[ℝ] F := ContinuousLinearEquiv.refl ℝ F
  have hf' : HasFDerivAt f (ident : F →L[ℝ] F) 0 := g.endpoint_velocity_deriv.hasFDerivAt
  let e := hf₀.toPartialHomeomorph f hf' le_rfl
  have hsource : (0 : F) ∈ e.source := hf₀.mem_toPartialHomeomorph_source hf' le_rfl
  have htarget : f 0 ∈ e.target := e.map_source hsource
  have hfp : f 0 = p := g.endpoint_at_rest
  have hg₀ : ContDiffAt ℝ 1 e.symm (f 0) := hf₀.to_localInverse hf' le_rfl
  obtain ⟨U, hU, hgU⟩ := hg₀.contDiffOn (show (1 : WithTop ℕ∞) ≤ 1 from le_rfl) (by simp)
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hdom.mem_nhds (hfp ▸ hp)))
  have hlogc : ContDiffOn ℝ 1 e.symm (ball (f 0) s) :=
    hgU.mono (fun y hy => (hsU hy).1)
  have hfcont := hf₀.continuousAt
  have hpre : ∀ᶠ v : F in 𝓝 0, f v ∈ ball (f 0) s := hfcont.tendsto.eventually (ball_mem_nhds _ hs)
  let A := christoffelAcceleration m.Γ
  have hquad (x v : F) (a : ℝ) : A (x, a • v) = a ^ 2 • A (x, v) := by
    simp only [A, christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hrad := shortExponential_eventual_radial g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : F) hr)
      (inter_mem (e.open_source.mem_nhds hsource) (inter_mem hpre hrad)))
  let target := e.target ∩ e.symm ⁻¹' ball 0 ρ
  have hto : IsOpen target := e.isOpen_inter_preimage_symm isOpen_ball
  have hexp (v : F) (hv : v ∈ ball 0 ρ) : v ∈ e.source := (hρsub hv).2.1
  have htBall (q : F) (hq : q ∈ target) : q ∈ ball (f 0) s := by
    have h := (hρsub hq.2).2.2.1
    change f (e.symm q) ∈ ball (f 0) s at h
    exact (e.right_inv hq.1) ▸ h
  have htDom : target ⊆ m.domain := fun q hq => (hsU (htBall q hq)).2
  have hlogc' := hlogc.mono (show target ⊆ ball (f 0) s from htBall)
  let c : Data F :=
    { center := p
      radius := ρ
      radius_pos := hρ
      target := target
      target_open := hto
      g := m.g
      g_cont := fun y hy => (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := F)
        (F := F →L[ℝ] F →L[ℝ] ℝ) (m.deriv y (htDom hy))).continuousWithinAt
      g_symm := fun y hy => m.symmetric y (htDom hy)
      g_nonneg := fun y hy => hpos y (htDom hy)
      exp := f
      log := e.symm
      exp_zero := hfp
      exp_maps := fun v hv => ⟨e.map_source (hexp v hv), by
        change e.symm (e v) ∈ ball 0 ρ
        rw [e.left_inv (hexp v hv)]
        exact hv⟩
      log_maps := fun _ hq => hq.2
      left_inv := fun v hv => e.left_inv (hexp v hv)
      right_inv := fun _ hq => e.right_inv hq.1
      dexp := D
      dlog := fderiv ℝ e.symm
      exp_deriv := fun v hv => (hD v (hρsub hv).1).1
      log_deriv := fun q hq => ((hlogc'.contDiffAt (hto.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt
      dexp_cont := hDc.mono (fun _ hv => (hρsub hv).1)
      dlog_cont := hlogc'.continuousOn_fderiv_of_isOpen hto le_rfl
      gauss := fun v hv w => ((hD v (hρsub hv).1).2 w).trans (hinner v w) }
  refine ⟨c, rfl, rfl, rfl, htDom, ?_⟩
  intro q hq t ht
  have hv : c.log q ∈ ball (0 : F) ρ := c.log_maps hq
  exact (hρsub hv).2.2.2 t ht

open KKM.AmbientChartDistance

/-- The local radial geodesic attains the length distance in the larger
metric coordinate domain, and its terminal velocity differentiates
squared distance there. -/
theorem exists_ambient_normalChart {m : MetricConnection F} {p : F}
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hpos : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    (hinner : ∀ v w, m.g p v w = ⟪v, w⟫_ℝ) :
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) p) (c : Data F),
      c.center = p ∧ c.g = m.g ∧ c.exp = (fun v => g.endpoint (p, v)) ∧
      (∀ q, ∀ hq : q ∈ c.target, ∀ t ∈ Icc 0 (1 : ℝ),
        (c.radialCurve hq).pos t = (g.path (p, c.log q) t).1) ∧
      ∀ᶠ q in 𝓝 c.center, q ∈ c.target ∧
        piecewiseLengthDistance c.g m.domain c.center q = ‖c.log q‖ ∧
        HasFDerivAt (fun y => piecewiseLengthDistance c.g m.domain c.center y ^ 2)
          ((2 : ℝ) • c.g q (c.dexp (c.log q) (c.log q))) q := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  obtain ⟨c, hc, hmetric, hexp, hsub, hrad⟩ := exists_normalChart g hΓ hdom hp hpos hinner
  have hg : ContinuousOn c.g m.domain := by
    rw [hmetric]
    intro q hq
    exact (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := F)
      (F := F →L[ℝ] F →L[ℝ] ℝ) (m.deriv q hq)).continuousWithinAt
  refine ⟨g, c, hc, hmetric, hexp, hrad, ?_⟩
  filter_upwards [piecewiseLengthDistance_eq_chartDistance c hsub hg,
    squared_piecewiseLengthDistance_first_variation c hsub hg] with q hq hd
  exact ⟨hq.1, hq.2.trans (c.distance_eq_norm hq.1), hd⟩

section MatrixCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Euclidean (ι : Type*) := EuclideanSpace ℝ ι
private abbrev Coordinates (ι : Type*) := ι → ℝ

private noncomputable def coordinates : Euclidean ι ≃L[ℝ] Coordinates ι :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)

/-- Change the coordinate realization of a bilinear map by continuous
linear maps on its arguments and value. -/
private noncomputable def pullBilinear {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : Euclidean ι →L[ℝ] Coordinates ι) (k : G →L[ℝ] H) :
    (Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] G) →L[ℝ] Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] H :=
  let pre := ((ContinuousLinearMap.compL ℝ (Euclidean ι) (Coordinates ι) G).flip e)
  let post := (ContinuousLinearMap.compL ℝ (Euclidean ι) G H k).comp pre
  (ContinuousLinearMap.compL ℝ (Euclidean ι) (Coordinates ι →L[ℝ] G)
    (Euclidean ι →L[ℝ] H) post).comp
    ((ContinuousLinearMap.compL ℝ (Euclidean ι) (Coordinates ι) (Coordinates ι →L[ℝ] G)).flip e)

omit [DecidableEq ι] in
private theorem pullBilinear_apply {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : Euclidean ι →L[ℝ] Coordinates ι) (k : G →L[ℝ] H)
    (B : Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] G) (v w : Euclidean ι) :
    pullBilinear e k B v w = k (B (e v) (e w)) := rfl

set_option maxHeartbeats 1400000 in
/-- Realize the same matrix metric in Euclidean coordinates. This gives
the tangent inner product used by the normal chart at an orthonormal center. -/
noncomputable def euclideanCoordinateConnectionIn
    (g : Coordinates ι → Matrix ι ι ℝ) (U : Set (Coordinates ι)) (hU : IsOpen U)
    (hpos : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (e : Euclidean ι ≃L[ℝ] Coordinates ι) :
    MetricConnection (Euclidean ι) := by
  let m := coordinateMetricConnection g U hU hpos hd
  let pull := pullBilinear (e : Euclidean ι →L[ℝ] Coordinates ι) (ContinuousLinearMap.id ℝ ℝ)
  let pullΓ := pullBilinear (e : Euclidean ι →L[ℝ] Coordinates ι) (e.symm : Coordinates ι →L[ℝ] Euclidean ι)
  refine ⟨e ⁻¹' U, fun x => pull (m.g (e x)), fun x => pullΓ (m.Γ (e x)),
    fun x => pull.comp ((m.dg (e x)).comp e.toContinuousLinearMap), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hD : HasFDerivAt m.g (m.dg (e x)) (e x) := m.deriv (e x) hx
    have hE : HasFDerivAt (fun x => e x) e.toContinuousLinearMap x :=
      e.toContinuousLinearMap.hasFDerivAt
    have h := HasFDerivAt.comp (𝕜 := ℝ) (F := Coordinates ι)
      (G := Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] ℝ) x hD hE
    have hP : HasFDerivAt (fun B => pull B) pull (m.g (e x)) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] ℝ)
        (F := Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] ℝ) pull
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := Euclidean ι)
      (F := Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] ℝ)
      (G := Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] ℝ) x hP h
  · intro x hx v w
    simpa only [pull, pullBilinear_apply, ContinuousLinearMap.id_apply] using
      m.symmetric (e x) hx (e v) (e w)
  · intro x hx v w
    change e.symm (m.Γ (e x) (e v) (e w)) = e.symm (m.Γ (e x) (e w) (e v))
    rw [m.torsion_free (e x) hx]
  · intro x hx u v w
    change m.dg (e x) (e u) (e v) (e w) =
      m.g (e x) (e (e.symm (m.Γ (e x) (e u) (e v)))) (e w) +
        m.g (e x) (e v) (e (e.symm (m.Γ (e x) (e u) (e w))))
    simp only [e.apply_symm_apply]
    exact m.compatible (e x) hx (e u) (e v) (e w)

/-- The usual Euclidean realization of the coordinate vector space. -/
noncomputable def euclideanCoordinateConnection
    (g : Coordinates ι → Matrix ι ι ℝ) (U : Set (Coordinates ι)) (hU : IsOpen U)
    (hpos : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    MetricConnection (Euclidean ι) :=
  euclideanCoordinateConnectionIn g U hU hpos hd coordinates

set_option maxHeartbeats 900000 in
/-- The matrix data discharge the regularity, positivity and centered
inner-product conditions of the curved normal chart. -/
theorem euclideanCoordinateConnectionIn_normal_hypotheses
    {g : Coordinates ι → Matrix ι ι ℝ} {U : Set (Coordinates ι)} (hU : IsOpen U)
    (hpos : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (e : Euclidean ι ≃L[ℝ] Coordinates ι)
    {p : Euclidean ι} (hp : e p ∈ U)
    (h₃ : ∀ i j, ContDiffAt ℝ 3 (fun x => g x i j) (e p))
    (hinner : ∀ v w, metricPairing g (e p) (e v) (e w) = ⟪v, w⟫_ℝ) :
    let m := euclideanCoordinateConnectionIn g U hU hpos hd e
    ContDiffAt ℝ 2 m.Γ p ∧ IsOpen m.domain ∧ p ∈ m.domain ∧
      (∀ q ∈ m.domain, ∀ v, 0 ≤ m.g q v v) ∧ ∀ v w, m.g p v w = ⟪v, w⟫_ℝ := by
  let pullΓ := pullBilinear (e : Euclidean ι →L[ℝ] Coordinates ι) (e.symm : Coordinates ι →L[ℝ] Euclidean ι)
  have hc : ContDiffAt ℝ 2 (metricChristoffel g) (e p) :=
    metricChristoffel_contDiffAt_succ (hpos _ hp) h₃
  have hd₁ : ContDiffAt ℝ 2 (fun x => metricChristoffel g (e x)) p :=
    hc.comp p e.contDiff.contDiffAt
  have hd₂ : ContDiffAt ℝ 2 (fun B => pullΓ B) (metricChristoffel g (e p)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] Coordinates ι)
      (F := Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] Euclidean ι) pullΓ).contDiffAt
  have hΓ : ContDiffAt ℝ 2 (fun x => pullΓ (metricChristoffel g (e x))) p :=
    ContDiffAt.comp (F := Coordinates ι →L[ℝ] Coordinates ι →L[ℝ] Coordinates ι) p hd₂ hd₁
  refine ⟨hΓ, hU.preimage e.continuous, hp, ?_, hinner⟩
  · intro q hq v
    change 0 ≤ metricPairing g (e q) (e v) (e v)
    rw [metricPairing_eq_dotProduct]
    simpa using (hpos (e q) hq).posSemidef.re_dotProduct_nonneg (e v)

/-- The matrix identity supplies the inner product in the usual Euclidean coordinates. -/
theorem euclideanCoordinateConnection_normal_hypotheses
    {g : Coordinates ι → Matrix ι ι ℝ} {U : Set (Coordinates ι)} (hU : IsOpen U)
    (hpos : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    {p : Euclidean ι} (hp : coordinates p ∈ U)
    (h₃ : ∀ i j, ContDiffAt ℝ 3 (fun x => g x i j) (coordinates p))
    (hunit : g (coordinates p) = 1) :
    let m := euclideanCoordinateConnection g U hU hpos hd
    ContDiffAt ℝ 2 m.Γ p ∧ IsOpen m.domain ∧ p ∈ m.domain ∧
      (∀ q ∈ m.domain, ∀ v, 0 ≤ m.g q v v) ∧ ∀ v w, m.g p v w = ⟪v, w⟫_ℝ := by
  apply euclideanCoordinateConnectionIn_normal_hypotheses hU hpos hd coordinates hp h₃
  intro v w
  rw [metricPairing_eq_dotProduct, hunit, Matrix.one_mulVec]
  simp only [PiLp.inner_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change v i * w i = w i * v i
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- The Euclidean realization of a coordinate metric gives the same
endpoint-selected segments near the center. -/
theorem euclidean_short_segments_agree_in
    {g : Coordinates ι → Matrix ι ι ℝ} {U : Set (Coordinates ι)}
    (hU : IsOpen U) (hpos : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (e : Euclidean ι ≃L[ℝ] Coordinates ι)
    {p : Coordinates ι} (hΓ : ContDiffAt ℝ 1 (metricChristoffel g) p)
    (s : ShortExponential (christoffelAcceleration (metricChristoffel g)) p)
    (j : ShortExponential (christoffelAcceleration (euclideanCoordinateConnectionIn g U hU hpos hd e).Γ)
      (e.symm p)) :
    ∀ᶠ ab in 𝓝 (p, p), ab ∈ s.segmentDomain ∧
      (e.symm ab.1, e.symm ab.2) ∈ j.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), e (j.segment (e.symm ab.1, e.symm ab.2) t) =
        s.segment ab t := by
  let A := christoffelAcceleration (metricChristoffel g)
  let C := christoffelAcceleration (euclideanCoordinateConnectionIn g U hU hpos hd e).Γ
  let P : (Euclidean ι × Euclidean ι) ≃L[ℝ] (Coordinates ι × Coordinates ι) := e.prod e
  have hP (z : Euclidean ι × Euclidean ι) : P (spray C z) = spray A (P z) := by
    apply Prod.ext
    · rfl
    · change e (-(e.symm (metricChristoffel g (e z.1) (e z.2) (e z.2)))) =
        -(metricChristoffel g (e z.1) (e z.2) (e z.2))
      rw [map_neg, e.apply_symm_apply]
  have hSpray : ContDiffAt ℝ 1 (spray A) (p, (0 : Coordinates ι)) := by
    have h := hΓ.comp (p, (0 : Coordinates ι)) contDiffAt_fst
    exact contDiffAt_snd.prodMk (((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg)
  obtain ⟨K, S, hS, hL⟩ := hSpray.exists_lipschitzOnWith
  have hsSource := s.source_open.mem_nhds s.rest_mem
  have hsEndpoint := s.endpointChart.open_source.mem_nhds s.endpointChart_rest_mem
  have hsNear := shortExponential_phase_stays_near s hS
  have hjS : P ⁻¹' S ∈ 𝓝 (e.symm p, (0 : Euclidean ι)) := by
    have h := (P.continuous.continuousAt (x := (e.symm p, (0 : Euclidean ι)))).tendsto
    have hP₀ : P (e.symm p, (0 : Euclidean ι)) = (p, (0 : Coordinates ι)) := by
      simp [P]
    rw [hP₀] at h
    exact h.eventually hS
  have hPre : ∀ᶠ z in 𝓝 (e.symm p, (0 : Euclidean ι)),
      P z ∈ s.source ∧ P z ∈ s.endpointChart.source ∧
        (∀ t ∈ Icc 0 (1 : ℝ), s.path (P z) t ∈ S) ∧
        (∀ t ∈ Icc 0 (1 : ℝ), P (j.path z t) ∈ S) := by
    have h := (P.continuous.continuousAt (x := (e.symm p, (0 : Euclidean ι)))).tendsto
    have hP₀ : P (e.symm p, (0 : Euclidean ι)) = (p, (0 : Coordinates ι)) := by simp [P]
    rw [hP₀] at h
    exact (h.eventually (show ∀ᶠ z in 𝓝 (p, (0 : Coordinates ι)), z ∈ s.source from hsSource)).and
      ((h.eventually (show ∀ᶠ z in 𝓝 (p, (0 : Coordinates ι)), z ∈ s.endpointChart.source from hsEndpoint)).and
        ((h.eventually hsNear).and (shortExponential_phase_stays_near j hjS)))
  have hjinv := j.endpointChart.left_inv j.endpointChart_rest_mem
  rw [j.endpointChart_apply, j.endpoint_at_rest] at hjinv
  have hjlim : Tendsto j.endpointChart.symm (𝓝 (e.symm p, e.symm p))
      (𝓝 (e.symm p, (0 : Euclidean ι))) := by
    have h := (j.endpointChart.continuousOn_symm _ j.endpointChart_base_mem).continuousAt
      (j.endpointChart.open_target.mem_nhds j.endpointChart_base_mem)
    exact hjinv ▸ h.tendsto
  have hpair : Tendsto P.symm (𝓝 (p, p)) (𝓝 (e.symm p, e.symm p)) :=
    P.symm.continuous.continuousAt.tendsto
  have hsd : ∀ᶠ ab in 𝓝 (p, p), ab ∈ s.segmentDomain :=
    s.segmentDomain_open.mem_nhds s.segmentDomain_base
  have hjd : ∀ᶠ ab in 𝓝 (e.symm p, e.symm p), ab ∈ j.segmentDomain :=
    j.segmentDomain_open.mem_nhds j.segmentDomain_base
  filter_upwards [hsd, hpair.eventually hjd, (hjlim.comp hpair).eventually hPre] with ab hab hab' hz
  let z := j.endpointChart.symm (P.symm ab)
  refine ⟨hab, hab', ?_⟩
  have hder_s := s.follows (P z) hz.1
  have hder_j (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => P (j.path z t)) (spray A (P (j.path z t))) (Icc 0 1) t := by
    rw [← hP]
    exact P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (j.follows z hab'.1.2 t ht)
  have heq : EqOn (s.path (P z)) (fun t => P (j.path z t)) (Icc 0 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray A) (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (hder_s t ht).continuousWithinAt)
      (fun t ht => (hder_s t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hz.2.2.1 t (Ico_subset_Icc_self ht))
      (fun t ht => (hder_j t ht).continuousWithinAt)
      (fun t ht => (hder_j t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hz.2.2.2 t (Ico_subset_Icc_self ht))
    rw [s.initial (P z) hz.1, j.initial z hab'.1.2]
  have hpair' : s.endpointChart (P z) = ab := by
    rw [s.endpointChart_apply]
    have hx := j.inverse_initial_position hab'.1.1
    have hy := j.segment_one hab'
    change (j.path z 1).1 = (P.symm ab).2 at hy
    have ht := heq (show (1 : ℝ) ∈ Icc 0 1 by simp)
    change (e z.1, (s.path (P z) 1).1) = ab
    rw [ht]
    have hx' : z.1 = (P.symm ab).1 := hx
    change (e z.1, e (j.path z 1).1) = ab
    rw [hx', hy]
    exact P.apply_symm_apply ab
  have hin := s.endpointChart.left_inv (show P z ∈ s.endpointChart.source from hz.2.1)
  rw [hpair'] at hin
  intro t ht
  change e (j.path z t).1 = (s.path (s.endpointChart.symm ab) t).1
  rw [hin]
  exact (congrArg Prod.fst (heq ht)).symm

/-- The short-segment comparison for the usual Euclidean realization. -/
theorem euclidean_short_segments_agree
    {g : Coordinates ι → Matrix ι ι ℝ} {U : Set (Coordinates ι)}
    (hU : IsOpen U) (hpos : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    {p : Coordinates ι} (hΓ : ContDiffAt ℝ 1 (metricChristoffel g) p)
    (s : ShortExponential (christoffelAcceleration (metricChristoffel g)) p)
    (j : ShortExponential (christoffelAcceleration (euclideanCoordinateConnection g U hU hpos hd).Γ)
      (coordinates.symm p)) :
    ∀ᶠ ab in 𝓝 (p, p), ab ∈ s.segmentDomain ∧
      (coordinates.symm ab.1, coordinates.symm ab.2) ∈ j.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), coordinates (j.segment (coordinates.symm ab.1, coordinates.symm ab.2) t) =
        s.segment ab t :=
  euclidean_short_segments_agree_in hU hpos hd coordinates hΓ s j

end MatrixCoordinates

end KKM.CurvedNormalChart

#print axioms KKM.CurvedNormalChart.exists_normalChart
#print axioms KKM.CurvedNormalChart.exists_ambient_normalChart
#print axioms KKM.CurvedNormalChart.euclideanCoordinateConnection_normal_hypotheses

#print axioms KKM.CurvedNormalChart.euclidean_short_segments_agree
