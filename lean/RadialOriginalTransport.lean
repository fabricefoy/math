import RadialContainment
import OriginalImageChart

open Set Filter
open scoped Topology
open KKM.CoordinateMetricJet KKM.CoordinateRicci KKM.ShortGeodesicChart
open KKM.CurvedNormalChart KKM.GaussLemma KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.EinsteinRadialHull KKM.ShortRadialTriangle KKM.EinsteinRepeatedMinimizingHull
open KKM.MinimizingStageTransfer KKM.HullInterpolation

namespace KKM.RadialOriginalTransport

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Coords ι
local notation "Y" => EuclideanSpace ℝ ι

/-- The radial affine solution, in the metric's Euclidean realization. -/
theorem radial_curve {G : X → Matrix ι ι ℝ} {O : Set X} (hO : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (u : X) (hu : (0,u) ∈ g.source)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (g.path (0,u) t).1 ∈ O) :
    let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
    ∃ C : ChartCurve m.domain (ec 0) (ec (g.endpoint (0,u))),
      (∀ t ∈ Icc (0 : ℝ) 1, C.pos t = ec (g.path (0,u) t).1) ∧
      C.vel 0 = ec u ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt C.vel
        (-(m.Γ (C.pos t) (C.vel t) (C.vel t))) (Icc 0 1) t := by
  let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
  let z : X × X := (0,u)
  have hc : ContinuousOn (g.path z) (Icc (0 : ℝ) 1) :=
    g.continuous_path.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hu,ht⟩)
  let C : ChartCurve m.domain (ec 0) (ec (g.endpoint (0,u))) := {
    pos := fun t => ec (g.path z t).1
    vel := fun t => ec (g.path z t).2
    start := by rw [g.initial z hu]
    finish := rfl
    mem := by
      intro t ht
      change ec.symm (ec (g.path z t).1) ∈ O
      simpa using hs t ht
    deriv := by
      intro t ht
      have h := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
        (g.follows z hu t ht)
      exact ec.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
    vel_cont := ec.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hc) }
  refine ⟨C, fun _ _ => rfl, ?_, ?_⟩
  · change ec (g.path z 0).2 = ec u
    rw [g.initial z hu]
  · intro t ht
    have h := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
      (g.follows z hu t ht)
    have hv := ec.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
    change HasDerivWithinAt C.vel (ec (-(metricChristoffel G (g.path z t).1
      (g.path z t).2 (g.path z t).2))) (Icc 0 1) t at hv
    convert hv using 1

/-- Small radial paths stay in any prescribed open comparison domain. -/
theorem eventually_radial_curve {G : X → Matrix ι ι ℝ} {O : Set X} (hO : IsOpen O)
    (h0 : (0 : X) ∈ O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) (v : X) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
      ∃ C : ChartCurve m.domain (ec 0) (ec (g.endpoint (0,r • v))),
        (∀ t ∈ Icc (0 : ℝ) 1, C.pos t = ec (g.path (0,r • v) t).1) ∧
        C.vel 0 = ec (r • v) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt C.vel
          (-(m.Γ (C.pos t) (C.vel t) (C.vel t))) (Icc 0 1) t := by
  have hs := (radial_phase_tendsto v).eventually
    (g.source_open.mem_nhds g.rest_mem)
  have ht := (radial_phase_tendsto v).eventually (g.stays_near O (hO.mem_nhds h0))
  filter_upwards [(hs.and ht).filter_mono nhdsWithin_le_nhds] with r hr
  exact radial_curve hO hp hd g _ hr.1 hr.2


/-- Reexpress an original-coordinate transition in the Euclidean realization. -/
noncomputable def liftChart (e : PartialHomeomorph X X) : PartialHomeomorph Y Y :=
  ec.symm.toHomeomorph.toPartialHomeomorph.trans
    (e.trans ec.toHomeomorph.toPartialHomeomorph)

omit [DecidableEq ι] in
@[simp] theorem liftChart_apply (e : PartialHomeomorph X X) (x : Y) :
    liftChart e x = ec (e (ec.symm x)) := rfl

omit [DecidableEq ι] in
@[simp] theorem liftChart_symm_apply (e : PartialHomeomorph X X) (x : Y) :
    (liftChart e).symm x = ec (e.symm (ec.symm x)) := rfl

omit [DecidableEq ι] in
theorem liftChart_source (e : PartialHomeomorph X X) :
    (liftChart e).source = ec '' e.source := by
  ext x
  simp [liftChart, PartialHomeomorph.trans_source, PartialHomeomorph.trans_target,
    Set.mem_image, ← ec.symm_apply_eq]
  exact ⟨fun hx => ⟨ec.symm x, hx, ec.apply_symm_apply x⟩,
    fun ⟨y, hy, he⟩ => by simpa only [← he, ec.symm_apply_apply] using hy⟩

omit [DecidableEq ι] in
theorem liftChart_target (e : PartialHomeomorph X X) :
    (liftChart e).target = ec '' e.target := by
  ext x
  simp [liftChart, PartialHomeomorph.trans_source, PartialHomeomorph.trans_target,
    Set.mem_image, ← ec.symm_apply_eq]
  exact ⟨fun hx => ⟨ec.symm x, hx, ec.apply_symm_apply x⟩,
    fun ⟨y, hy, he⟩ => by simpa only [← he, ec.symm_apply_apply] using hy⟩

omit [DecidableEq ι] in
theorem liftChart_smooth (e : PartialHomeomorph X X)
    (he : ContDiffOn ℝ 2 (e : X → X) e.source) :
    ContDiffOn ℝ 2 (liftChart e : Y → Y) (liftChart e).source := by
  apply (liftChart e).open_source.contDiffOn_iff.mpr
  intro x hx
  have hx' : ec.symm x ∈ e.source := by
    rw [liftChart_source] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    simpa using hy
  have hL : ContDiffAt ℝ 2 (fun y : Y => ec.symm y) x :=
    (ec.symm : Y ≃L[ℝ] X).contDiff.contDiffAt
  have hR : ContDiffAt ℝ 2 (fun y : X => ec y) (e (ec.symm x)) :=
    (ec : X ≃L[ℝ] Y).contDiff.contDiffAt
  exact hR.comp x ((he.contDiffAt (e.open_source.mem_nhds hx')).comp x hL)

omit [DecidableEq ι] in
theorem liftChart_deriv (e : PartialHomeomorph X X)
    {x : X} (he : DifferentiableAt ℝ (e : X → X) x) (v : X) :
    fderiv ℝ (liftChart e : Y → Y) (ec x) (ec v) = ec (fderiv ℝ (e : X → X) x v) := by
  have h : HasFDerivAt (liftChart e : Y → Y)
      (ec.toContinuousLinearMap.comp
        ((fderiv ℝ (e : X → X) x).comp ec.symm.toContinuousLinearMap)) (ec x) := by
    have he' : HasFDerivAt (e : X → X) (fderiv ℝ (e : X → X) x) (ec.symm (ec x)) := by
      simpa using he.hasFDerivAt
    have hE : HasFDerivAt (fun y : Y => ec.symm y) ec.symm.toContinuousLinearMap (ec x) :=
      (ec.symm : Y ≃L[ℝ] X).hasFDerivAt
    exact ec.toContinuousLinearMap.hasFDerivAt.comp (ec x) (he'.comp (ec x) hE)
  rw [h.fderiv]
  simp


/-- A coordinate isometry transports the affine geodesic equation. -/
theorem push_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m n : GaussLemma.MetricConnection E) (hm : IsOpen m.domain)
    (q : E → E) (hq : ContDiffOn ℝ 2 q m.domain)
    (hlaw : ∀ x ∈ m.domain, ∀ v w, fderiv ℝ (fderiv ℝ q) x v w +
      n.Γ (q x) (fderiv ℝ q x v) (fderiv ℝ q x w) = fderiv ℝ q x (m.Γ x v w))
    {a b : E} (C : ChartCurve m.domain a b)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt C.vel
      (-(m.Γ (C.pos t) (C.vel t) (C.vel t))) (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => fderiv ℝ q (C.pos s) (C.vel s))
      (-(n.Γ (q (C.pos t)) (fderiv ℝ q (C.pos t) (C.vel t))
        (fderiv ℝ q (C.pos t) (C.vel t)))) (Icc 0 1) t := by
  intro t ht
  have hq' := hq.contDiffAt (hm.mem_nhds (C.mem ht))
  have hh := ((hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t (C.deriv t ht)
  have hv := hh.clm_apply (hC t ht)
  change HasDerivWithinAt (fun s => fderiv ℝ q (C.pos s) (C.vel s))
    (-(n.Γ (q (C.pos t)) (fderiv ℝ q (C.pos t) (C.vel t))
      (fderiv ℝ q (C.pos t) (C.vel t)))) (Icc 0 1) t
  convert hv using 1
  change -(n.Γ (q (C.pos t)) (fderiv ℝ q (C.pos t) (C.vel t))
    (fderiv ℝ q (C.pos t) (C.vel t))) = _
  have hl := hlaw _ (C.mem ht) (C.vel t) (C.vel t)
  simp only [Function.comp_apply, map_neg] at *
  rw [← hl]
  abel


/-- The inverse pullback recovers the original pairing on every vector
    throughout the chart, not just at the marked point. -/
theorem pairing_of_inverse_pullback {G : X → Matrix ι ι ℝ}
    (e : PartialHomeomorph X X)
    (he : ContDiffOn ℝ 2 (e : X → X) e.source)
    (he' : ContDiffOn ℝ 2 (e.symm : X → X) e.target)
    {G' : X → Matrix ι ι ℝ} (hG' : G' = GaussianMetricPullback.pullback G e.symm)
    {x : X} (hx : x ∈ e.source) (v w : X) :
    metricPairing G x v w =
      metricPairing G' (e x) (fderiv ℝ (e : X → X) x v) (fderiv ℝ (e : X → X) x w) := by
  have hq := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hq' := (he'.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by norm_num)
  have hi : (fun y => e.symm (e y)) =ᶠ[𝓝 x] (fun y => y) :=
    (e.open_source.eventually_mem hx).mono fun y hy => e.left_inv hy
  have hd : ∀ u : X, fderiv ℝ (e.symm : X → X) (e x) (fderiv ℝ (e : X → X) x u) = u := by
    have hh := hi.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ ((e.symm : X → X) ∘ (e : X → X)) x = fderiv ℝ id x at hh
    rw [(hq'.hasFDerivAt.comp x hq.hasFDerivAt).fderiv, fderiv_id] at hh
    exact fun u => congrArg (fun L : X →L[ℝ] X => L u) hh
  rw [hG', AnalyticCurvatureJets.pairing_pullback, e.left_inv hx, hd, hd]

/-- Pairing preservation after changing from matrix coordinates to the
    Euclidean-space realization used by ordinary minimizing hulls. -/
theorem liftChart_metric {G G' : X → Matrix ι ι ℝ} {O : Set X}
    (e : PartialHomeomorph X X) (he : ContDiffOn ℝ 2 (e : X → X) e.source)
    (hO : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hT : IsOpen e.target) (hp' : ∀ x ∈ e.target, (G' x).PosDef)
    (hd' : ∀ x ∈ e.target, ∀ i j, DifferentiableAt ℝ (fun y => G' y i j) x)
    (hpair : ∀ x ∈ e.source, ∀ v w, metricPairing G x v w =
      metricPairing G' (e x) (fderiv ℝ (e : X → X) x v) (fderiv ℝ (e : X → X) x w)) :
    let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
    let n := euclideanCoordinateConnectionIn G' e.target hT hp' hd' ec.symm
    ∀ x ∈ (liftChart e).source, ∀ v w, m.g x v w =
      n.g (liftChart e x) (fderiv ℝ (liftChart e : Y → Y) x v)
        (fderiv ℝ (liftChart e : Y → Y) x w) := by
  dsimp only
  intro x hx v w
  obtain ⟨y,hy,rfl⟩ := (liftChart_source e ▸ hx)
  obtain ⟨u,rfl⟩ := ec.surjective v
  obtain ⟨z,rfl⟩ := ec.surjective w
  have h := hpair y hy u z
  have hh := (he.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt (by norm_num)
  rw [liftChart_deriv e hh, liftChart_deriv e hh, liftChart_apply]
  change metricPairing G (ec.symm (ec y)) (ec.symm (ec u)) (ec.symm (ec z)) =
    metricPairing G' (ec.symm (ec (e (ec.symm (ec y)))))
      (ec.symm (ec (fderiv ℝ (e : X → X) y u)))
      (ec.symm (ec (fderiv ℝ (e : X → X) y z)))
  simpa only [ec.symm_apply_apply] using h


theorem liftChart_source_domain (e : PartialHomeomorph X X) {O : Set X} (hs : e.source = O)
    {G : X → Matrix ι ι ℝ} (hO : IsOpen O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) :
    (liftChart e).source = (euclideanCoordinateConnectionIn G O hO hp hd ec.symm).domain := by
  rw [liftChart_source, hs]
  ext x
  change (∃ y ∈ O, ec y = x) ↔ ec.symm x ∈ O
  exact ⟨fun ⟨y,hy,he⟩ => by simpa only [← he, ec.symm_apply_apply] using hy,
    fun hx => ⟨ec.symm x,hx,ec.apply_symm_apply _⟩⟩

theorem liftChart_target_domain (e : PartialHomeomorph X X)
    {G' : X → Matrix ι ι ℝ} (hp' : ∀ x ∈ e.target, (G' x).PosDef)
    (hd' : ∀ x ∈ e.target, ∀ i j, DifferentiableAt ℝ (fun y => G' y i j) x) :
    (liftChart e).target =
      (euclideanCoordinateConnectionIn G' e.target e.open_target hp' hd' ec.symm).domain := by
  rw [liftChart_target]
  ext x
  change (∃ y ∈ e.target, ec y = x) ↔ ec.symm x ∈ e.target
  exact ⟨fun ⟨y,hy,he⟩ => by simpa only [← he, ec.symm_apply_apply] using hy,
    fun hx => ⟨ec.symm x,hx,ec.apply_symm_apply _⟩⟩

theorem euclidean_positive {G : X → Matrix ι ι ℝ} {O : Set X} (hO : IsOpen O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) :
    let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
    ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v := by
  intro m x hx v hv
  change ec.symm x ∈ O at hx
  change 0 < metricPairing G (ec.symm x) (ec.symm v) (ec.symm v)
  have hv' : ec.symm v ≠ 0 := fun h => hv (ec.symm.injective (by simpa using h))
  simpa only [metricPairing_eq_dotProduct, star_trivial] using (hp _ hx).2 _ hv'

/-- A radial solution is carried to the original chart with its actual
    initial tangent, over the whole comparison domain. -/
theorem image_radial_curve {G G' : X → Matrix ι ι ℝ} {O : Set X}
    (hO : IsOpen O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (e : PartialHomeomorph X X) (hs : e.source = O)
    (he : ContDiffOn ℝ 2 (e : X → X) e.source)
    (he' : ContDiffOn ℝ 2 (e.symm : X → X) e.target)
    (hp' : ∀ x ∈ e.target, (G' x).PosDef)
    (hd' : ∀ x ∈ e.target, ∀ i j, DifferentiableAt ℝ (fun y => G' y i j) x)
    (hG' : G' = GaussianMetricPullback.pullback G e.symm)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (h0 : (0 : X) ∈ O) (u : X) (hu : (0,u) ∈ g.source)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, (g.path (0,u) t).1 ∈ O) :
    let n := euclideanCoordinateConnectionIn G' e.target e.open_target hp' hd' ec.symm
    ∃ D : ChartCurve n.domain (ec (e 0)) (ec (e (g.endpoint (0,u)))),
      (∀ t ∈ Icc (0 : ℝ) 1, D.pos t = ec (e (g.path (0,u) t).1)) ∧
      D.vel 0 = ec (fderiv ℝ (e : X → X) 0 u) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D.vel
        (-(n.Γ (D.pos t) (D.vel t) (D.vel t))) (Icc 0 1) t := by
  let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
  let n := euclideanCoordinateConnectionIn G' e.target e.open_target hp' hd' ec.symm
  let q := liftChart e
  have hq0 : q.source = m.domain := liftChart_source_domain e hs hO hp hd
  have hq1 : q.target = n.domain := liftChart_target_domain e hp' hd'
  have hU : IsOpen m.domain := hq0 ▸ q.open_source
  have hV : IsOpen n.domain := hq1 ▸ q.open_target
  have hq : ContDiffOn ℝ 2 (q : Y → Y) m.domain := hq0 ▸ liftChart_smooth e he
  have hq' : ContDiffOn ℝ 2 (q.symm : Y → Y) n.domain := by
    rw [← hq1]
    change ContDiffOn ℝ 2 (fun x : Y => ec (e.symm (ec.symm x))) (liftChart e).target
    rw [liftChart_target]
    have hh := liftChart_smooth e.symm he'
    change ContDiffOn ℝ 2 (fun x : Y => ec (e.symm (ec.symm x))) (liftChart e.symm).source at hh
    rw [liftChart_source] at hh
    exact hh
  have hm : MapsTo (q : Y → Y) m.domain n.domain := by
    rw [← hq0, ← hq1]
    exact fun _ hx => q.map_source hx
  have hm' : MapsTo (q.symm : Y → Y) n.domain m.domain := by
    rw [← hq0, ← hq1]
    exact fun _ hx => q.map_target hx
  have hi : ∀ x ∈ m.domain, q.symm (q x) = x :=
    fun x hx => q.left_inv (hq0.symm ▸ hx)
  have hi' : ∀ x ∈ n.domain, q (q.symm x) = x :=
    fun x hx => q.right_inv (hq1.symm ▸ hx)
  have hpair : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ (q : Y → Y) x v) (fderiv ℝ (q : Y → Y) x w) := by
    rw [← hq0]
    exact liftChart_metric e he hO hp hd e.open_target hp' hd'
      (fun x hx v w => pairing_of_inverse_pullback e he he' hG' hx v w)
  have hsurj := surjective_derivative hU hV (q : Y → Y) (q.symm : Y → Y)
    (hq.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (hq'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hm hm' hi hi'
  have hlaw := metric_connection_law m n hU (q : Y → Y) hq hm hsurj
    (euclidean_positive e.open_target hp' hd') hpair
  obtain ⟨C,hC,hv,hacc⟩ := radial_curve hO hp hd g u hu hstay
  let D := pushCurve hU (q : Y → Y) (hq.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hm C
  have ha := push_affine m n hU (q : Y → Y) hq hlaw C hacc
  have h0' : q (ec 0) = ec (e 0) := by simp [q]
  have h1' : q (ec (g.endpoint (0,u))) = ec (e (g.endpoint (0,u))) := by simp [q]
  dsimp only
  rw [← h0', ← h1']
  refine ⟨D, ?_, ?_, ha⟩
  · intro t ht
    change q (C.pos t) = _
    rw [hC t ht]
    simp [q]
  · change fderiv ℝ (q : Y → Y) (C.pos 0) (C.vel 0) = _
    rw [C.start, hv]
    exact liftChart_deriv e ((he.contDiffAt
      (e.open_source.mem_nhds (hs.symm ▸ h0))).differentiableAt (by norm_num)) u


/-- Exclusion of an interior point transports for all minimizing chords,
    because the inverse preserves the full competitor class. -/
theorem minimizing_exclusion_of_metric {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m n : MetricConnection E) (hU : IsOpen m.domain) (hV : IsOpen n.domain)
    (q q' : E → E) (hq : ContDiffOn ℝ 2 q m.domain) (hq' : ContDiffOn ℝ 2 q' n.domain)
    (hm : MapsTo q m.domain n.domain) (hm' : MapsTo q' n.domain m.domain)
    (hi : ∀ x ∈ m.domain, q' (q x) = x) (hi' : ∀ x ∈ n.domain, q (q' x) = x)
    (hp : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    {a b z : E} (ha : a ∈ m.domain) (hb : b ∈ m.domain) (hz : z ∈ m.domain)
    (hno : ∀ C : ChartCurve m.domain a b, Minimizing m C →
      ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z) :
    ∀ D : ChartCurve n.domain (q a) (q b), Minimizing n D →
      ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q z := by
  have hg' : ∀ y ∈ n.domain, ∀ v w, n.g y v w =
      m.g (q' y) (fderiv ℝ q' y v) (fderiv ℝ q' y w) :=
    inverse_metric_of_maps hU hV q q'
      (hq.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      (hq'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hm hm' hi' m.g n.g hg
  intro D hD t ht he
  have hh := minimizing_of_metric n m hV hU q' q hq' hq hm' hm hi' hi hp hg' D hD
  rw [hi a ha, hi b hb] at hh
  obtain ⟨C,hC,hpos⟩ := hh
  apply hno C hC t ht
  rw [hpos t (Ioo_subset_Icc_self ht), he, hi z hz]


/-- Transfer the ordinary hull, its closure and its excluded chord point on
    the same pair of full metric domains. -/
theorem ordinary_transport {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m n : MetricConnection E) (q : PartialHomeomorph E E)
    (hU : q.source = m.domain) (hV : q.target = n.domain)
    (hq : ContDiffOn ℝ 2 (q : E → E) q.source)
    (hq' : ContDiffOn ℝ 2 (q.symm : E → E) q.target)
    (hp : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hp' : ∀ x ∈ n.domain, ∀ v ≠ 0, 0 < n.g x v v)
    (hg : ∀ x ∈ q.source, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ (q : E → E) x v) (fderiv ℝ (q : E → E) x w))
    (S : Set E) (hS : S ⊆ m.domain)
    (hc : IsCompact (closure (minimizingHull m S)))
    (hs : closure (minimizingHull m S) ⊆ m.domain)
    (hI : (interior (closure (minimizingHull m S))).Nonempty)
    {z : E} (hz : z ∈ closure (minimizingHull m S) \ minimizingHull m S)
    (hno : ∀ a ∈ closure (minimizingHull m S), ∀ b ∈ closure (minimizingHull m S), a ≠ b →
      ∀ C : ChartCurve m.domain a b, Minimizing m C → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z) :
    (∀ k, stage n (q '' S) k = q '' stage m S k) ∧
      minimizingHull n (q '' S) = q '' minimizingHull m S ∧
      IsCompact (closure (minimizingHull n (q '' S))) ∧
      (interior (closure (minimizingHull n (q '' S)))).Nonempty ∧
      ¬ IsClosed (minimizingHull n (q '' S)) ∧
      ∃ z' ∈ closure (minimizingHull n (q '' S)) \ minimizingHull n (q '' S), z' = q z ∧
        ∀ a ∈ closure (minimizingHull n (q '' S)), ∀ b ∈ closure (minimizingHull n (q '' S)),
          a ≠ b → ∀ C : ChartCurve n.domain a b, Minimizing n C →
            ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z' := by
  have hUm : IsOpen m.domain := hU ▸ q.open_source
  have hVn : IsOpen n.domain := hV ▸ q.open_target
  have hm : MapsTo (q : E → E) m.domain n.domain := by
    rw [← hU, ← hV]
    exact fun _ hx => q.map_source hx
  have hm' : MapsTo (q.symm : E → E) n.domain m.domain := by
    rw [← hU, ← hV]
    exact fun _ hx => q.map_target hx
  have hi : ∀ x ∈ m.domain, q.symm (q x) = x := fun x hx => q.left_inv (hU.symm ▸ hx)
  have hi' : ∀ x ∈ n.domain, q (q.symm x) = x := fun x hx => q.right_inv (hV.symm ▸ hx)
  have hg' : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ (q : E → E) x v) (fderiv ℝ (q : E → E) x w) :=
    fun x hx => hg x (hU.symm ▸ hx)
  have hq0 : ContDiffOn ℝ 2 (q : E → E) m.domain := hU ▸ hq
  have hq1 : ContDiffOn ℝ 2 (q.symm : E → E) n.domain := hV ▸ hq'
  have hst : ∀ k, stage n (q '' S) k = q '' stage m S k := fun k =>
    (stages_of_metric m n hUm hVn q q.symm hq0 hq1 hm hm' hi hi' hp hp' hg' hS k).symm
  have hh : minimizingHull n (q '' S) = q '' minimizingHull m S :=
    (hull_of_metric m n hUm hVn q q.symm hq0 hq1 hm hm' hi hi' hp hp' hg' hS).symm
  have hsrc : closure (minimizingHull m S) ⊆ q.source := hU.symm ▸ hs
  have hcl : closure (minimizingHull n (q '' S)) = q '' closure (minimizingHull m S) := by
    rw [hh, closure_image_chart q hc hsrc]
  have hzn : q z ∈ closure (minimizingHull n (q '' S)) \ minimizingHull n (q '' S) := by
    rw [hcl, hh]
    refine ⟨⟨z,hz.1,rfl⟩,?_⟩
    rintro ⟨x,hx,he⟩
    exact hz.2 ((q.injOn (hsrc (subset_closure hx)) (hsrc hz.1) he) ▸ hx)
  refine ⟨hst,hh,?_,?_,?_,q z,hzn,rfl,?_⟩
  · rw [hcl]
    exact hc.image_of_continuousOn (q.continuousOn.mono hsrc)
  · rw [hh, interior_closure_image_chart q hc hsrc]
    exact hI.image _
  · intro hclosed
    exact hzn.2 (hclosed.closure_eq ▸ hzn.1)
  · intro a ha b hb hab
    rw [hcl] at ha hb
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    have hxy : x ≠ y := fun h => hab (congrArg (fun z => q z) h)
    exact minimizing_exclusion_of_metric m n hUm hVn q q.symm hq0 hq1 hm hm' hi hi' hp
      hg' (hs hx) (hs hy) (hs hz.1) (hno x hx y hy hxy)


/-- The radial trapping estimate confines the closure to the *same*
    comparison domain used by the ordinary hull. -/
theorem eventually_closure_in_domain {G : X → Matrix ι ι ℝ} {O : Set X}
    (hO : IsOpen O) (h0 : (0 : X) ∈ O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) 0) (v w : X)
    (hstage : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
      ∀ k, stage m (ec '' radialTriangle g r v w) k =
        ec '' HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) (radialTriangle g r v w) k) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      closure (minimizingHull (euclideanCoordinateConnectionIn G O hO hp hd ec.symm)
        (ec '' radialTriangle g r v w)) ⊆
        (euclideanCoordinateConnectionIn G O hO hp hd ec.symm).domain := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  obtain ⟨K,_,hK⟩ := exists_radialTriangle_slab ec (0 : X →L[ℝ] ℝ) g hΓ v w (by simp) (by simp)
  filter_upwards [hstage,hK,eventually_small hδ K] with r hst hbound hsmall
  let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
  let S := radialTriangle g r v w
  have he : minimizingHull m (ec '' S) = ec '' shortHull g S := by
    change (⋃ k, stage m (ec '' S) k) = ec '' ⋃ k, HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k
    simp only [show ∀ k, stage m (ec '' S) k =
      ec '' HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k from hst, image_iUnion]
  have hcl : closure (ec '' shortHull g S) = ec '' closure (shortHull g S) :=
    (ec.toHomeomorph.image_closure _).symm
  change closure (minimizingHull m (ec '' S)) ⊆ m.domain
  rw [he,hcl]
  rintro _ ⟨x,hx,rfl⟩
  change ec.symm (ec x) ∈ O
  rw [ec.symm_apply_apply]
  apply hsub
  have hn : ‖x‖ ≤ K * r := (hbound.2.2 x hx).1
  simpa only [Metric.mem_ball, dist_zero_right] using hn.trans_lt hsmall


set_option maxHeartbeats 2000000 in
/-- The exact ordinary radial witness transports to the original image of the
    comparison ball. The stages use every affine minimizing chord there.
    The additional curves are the actual transported radial solutions. -/
theorem ordinary_radial_in_original_chart
    {G G' : X → Matrix ι ι ℝ} {O : Set X} {v w : X}
    (h : HasOrdinaryNonclosedRadialHullsIn G O v w)
    (e : PartialHomeomorph X X) (hs : e.source = O)
    (he : ContDiffOn ℝ 2 (e : X → X) e.source)
    (he' : ContDiffOn ℝ 2 (e.symm : X → X) e.target)
    (hp' : ∀ x ∈ e.target, (G' x).PosDef)
    (hd' : ∀ x ∈ e.target, ∀ i j, DifferentiableAt ℝ (fun y => G' y i j) x)
    (hG' : G' = GaussianMetricPullback.pullback G e.symm)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) :
    let n := euclideanCoordinateConnectionIn G' e.target e.open_target hp' hd' ec.symm
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let S := radialTriangle g r v w
        let F := fun x => ec (e x)
        let H := minimizingHull n (F '' S)
        (∀ k, stage n (F '' S) k =
          F '' HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k) ∧
        H = F '' shortHull g S ∧
        closure H = F '' closure (shortHull g S) ∧
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        closure H ⊆ n.domain ∧
        (∃ z ∈ closure H \ H, ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
          ∀ C : ChartCurve n.domain a b, Minimizing n C →
            ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z) ∧
        ∀ d ∈ ({-v, v, w} : Set X),
          ∃ D : ChartCurve n.domain (ec (e 0)) (ec (e (g.endpoint (0,r • d)))),
            (∀ t ∈ Icc (0 : ℝ) 1, D.pos t = ec (e (g.path (0,r • d) t).1)) ∧
            D.vel 0 = ec (fderiv ℝ (e : X → X) 0 (r • d)) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D.vel
              (-(n.Γ (D.pos t) (D.vel t) (D.vel t))) (Icc 0 1) t := by
  obtain ⟨hO,h0,hp,hd,g,hh⟩ := h
  let m := euclideanCoordinateConnectionIn G O hO hp hd ec.symm
  let n := euclideanCoordinateConnectionIn G' e.target e.open_target hp' hd' ec.symm
  let q := liftChart e
  have hq0 : q.source = m.domain := liftChart_source_domain e hs hO hp hd
  have hq1 : q.target = n.domain := liftChart_target_domain e hp' hd'
  have hq : ContDiffOn ℝ 2 (q : Y → Y) q.source := liftChart_smooth e he
  have hq' : ContDiffOn ℝ 2 (q.symm : Y → Y) q.target := by
    change ContDiffOn ℝ 2 (fun x : Y => ec (e.symm (ec.symm x))) (liftChart e).target
    have hh := liftChart_smooth e.symm he'
    change ContDiffOn ℝ 2 (fun x : Y => ec (e.symm (ec.symm x))) (liftChart e.symm).source at hh
    rw [liftChart_source] at hh
    rw [liftChart_target]
    exact hh
  have hg : ∀ x ∈ q.source, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ (q : Y → Y) x v) (fderiv ℝ (q : Y → Y) x w) :=
    liftChart_metric e he hO hp hd e.open_target hp' hd'
      (fun x hx v w => pairing_of_inverse_pullback e he he' hG' hx v w)
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel G) (0 : X) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hp 0 h0) hG
  have hstage : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ k, stage m (ec '' radialTriangle g r v w) k =
      ec '' HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g)
        (radialTriangle g r v w) k := hh.mono (fun _ hr => hr.1)
  have hcl := eventually_closure_in_domain hO h0 hp hd g hΓ v w hstage
  have him (S : Set X) : q '' (ec '' S) = (fun x => ec (e x)) '' S := by
    rw [image_image]
    rfl
  have hcur (d : X) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ D : ChartCurve n.domain (ec (e 0)) (ec (e (g.endpoint (0,r • d)))),
        (∀ t ∈ Icc (0 : ℝ) 1, D.pos t = ec (e (g.path (0,r • d) t).1)) ∧
        D.vel 0 = ec (fderiv ℝ (e : X → X) 0 (r • d)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D.vel
          (-(n.Γ (D.pos t) (D.vel t) (D.vel t))) (Icc 0 1) t := by
    have hu := (radial_phase_tendsto d).eventually (g.source_open.mem_nhds g.rest_mem)
    have ht := (radial_phase_tendsto d).eventually (g.stays_near O (hO.mem_nhds h0))
    filter_upwards [(hu.and ht).filter_mono nhdsWithin_le_nhds] with r hr
    exact image_radial_curve hO hp hd e hs he he' hp' hd' hG' g h0 _ hr.1 hr.2
  refine ⟨g,?_⟩
  filter_upwards [hh,hcl,hcur (-v),hcur v,hcur w] with r hr hdomain hm hv hw
  dsimp only at hr ⊢
  let S := radialTriangle g r v w
  let J := HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) S
  let H := minimizingHull m (ec '' S)
  obtain ⟨hst,hcomp,hint,hn,z,hz,hno⟩ := hr
  have hS : ec '' S ⊆ m.domain := by
    intro x hx
    apply hdomain
    exact subset_closure (mem_iUnion.mpr ⟨0,hx⟩)
  obtain ⟨hst',hh',hc',hi',hn',z',hz',heq,hno'⟩ :=
    ordinary_transport m n q hq0 hq1 hq hq' (euclidean_positive hO hp hd)
      (euclidean_positive e.open_target hp' hd') hg (ec '' S) hS hcomp hdomain hint hz hno
  have hHull : H = ec '' shortHull g S := by
    change (⋃ k, stage m (ec '' S) k) = ec '' ⋃ k, HullStageDescent.stage
      (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k
    simp only [show ∀ k, stage m (ec '' S) k =
      ec '' HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k from hst,
      image_iUnion]
  have hcl' : closure (minimizingHull n (q '' (ec '' S))) ⊆ n.domain := by
    rw [hh', closure_image_chart q hcomp (hq0.symm ▸ hdomain)]
    rintro _ ⟨x,hx,rfl⟩
    exact hq1 ▸ q.map_source (hq0.symm ▸ hdomain hx)
  have hclEq : closure (minimizingHull n (q '' (ec '' S))) =
      (fun x => ec (e x)) '' closure (shortHull g S) := by
    rw [hh', closure_image_chart q hcomp (hq0.symm ▸ hdomain)]
    change q '' closure (minimizingHull m (ec '' S)) = _
    rw [show minimizingHull m (ec '' S) = ec '' shortHull g S from hHull]
    have hec : closure (ec '' shortHull g S) = ec '' closure (shortHull g S) :=
      (ec.toHomeomorph.image_closure _).symm
    rw [hec, him]
  have hst'' : ∀ k, stage n ((fun x => ec (e x)) '' S) k =
      (fun x => ec (e x)) '' HullStageDescent.stage
        (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k := by
    intro k
    rw [← him, hst' k, hst k, him]
  have hh'' : minimizingHull n ((fun x => ec (e x)) '' S) =
      (fun x => ec (e x)) '' shortHull g S := by
    rw [← him, hh', show minimizingHull m (ec '' S) = H from rfl, hHull, him]
  rw [him] at hc' hi' hn' hz' hno' hcl' hclEq
  refine ⟨hst'',hh'',hclEq,hc',hi',hn',hcl',⟨z',hz',hno'⟩,?_⟩
  intro d hd
  rcases hd with (rfl | rfl | rfl)
  · exact hm
  · exact hv
  · exact hw

end KKM.RadialOriginalTransport
