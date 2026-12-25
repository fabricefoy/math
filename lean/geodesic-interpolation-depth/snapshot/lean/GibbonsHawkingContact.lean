import GibbonsHawkingFamilyJet
import ShortChordCones
import HullInterpolation

/-! From the checked Gibbons–Hawking curvature to the full tangent-cone
span at the midpoint of a base chord. -/

open Filter Set Metric
open scoped Topology BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CoordinateCurvature CoordinateRicci CovariantJacobi ParallelJacobi ShortGeodesicChart
open GibbonsHawkingCubic TangentChord GaussLemma VariationalFlow

/-- The base chord has time direction. -/
noncomputable def baseDirection : X := axis 0

/-- The apex direction has the same nonzero component on all spatial axes. -/
noncomputable def apexDirection (c : ℝ) : X := Fin.cases 0 (fun _ => c)

noncomputable def baseJacobi (H : QuadraticPart) (T : CubicJet) : X →L[ℝ] X :=
  curvatureOperator (metricChristoffel (metric H T)) 0 baseDirection

private theorem spatial_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem opposite_coeff (i j : Fin 3) :
    selfDualCoeff i j.succ 0 = -(if i = j then 1 else 0) := by
  rcases spatial_cases i with rfl | rfl | rfl <;>
    rcases spatial_cases j with rfl | rfl | rfl <;>
    first | rfl | (change (0 : ℝ) = -0; simp)

private theorem zero_coeff (i : Fin 3) : selfDualCoeff i 0 0 = 0 := by
  rcases spatial_cases i with rfl | rfl | rfl <;> rfl

private theorem baseJacobi_axis_component (H : QuadraticPart) (T : CubicJet) (i j : Fin 4) :
    baseJacobi H T (axis j) i =
      Fin.cases 0 (fun a => Fin.cases 0 (fun b => H.coeff a b / 2) j) i := by
  have h :
      component (metric H T) j 0 i 0 0 = baseJacobi H T (axis j) i := by
    unfold component baseJacobi baseDirection
    rw [riemann_jacobi, metricPairing_eq_dotProduct]
    have he : metric H T 0 = 1 := metric_zero H T
    rw [he, Matrix.one_mulVec]
    change dotProduct (Pi.single i (1 : ℝ)) _ = _
    simp
  rw [← h, curvature_at_origin, tensorFromSelfDual]
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [zero_coeff]
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [zero_coeff]
    · simp only [Fin.cases_succ, opposite_coeff,
        neg_mul, mul_neg, neg_neg, ite_mul, mul_ite, one_mul, mul_one,
        zero_mul, mul_zero, apply_ite (fun x : ℝ => -x), neg_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, H.symmetric b a]

set_option maxRecDepth 2048 in
/-- The checked tensor identifies the time-base Jacobi operator with
the spatial H/2 block and a zero time row. -/
theorem baseJacobi_apply (H : QuadraticPart) (T : CubicJet) (u : X) :
    baseJacobi H T u = Fin.cases 0 (fun i => ∑ j : Fin 3, (H.coeff i j / 2) * u j.succ) := by
  have hu : ∑ j, u j • axis j = u := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hu]
  rw [map_sum]
  funext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h (j : Fin 4) := baseJacobi_axis_component H T i j
  simp_rw [h]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- With three distinct eigenvalues, the time direction and the first
three spatial Krylov vectors span the entire coordinate space. -/
theorem baseJacobi_span (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (S : Submodule ℝ X) (hv : baseDirection ∈ S) (hw : apexDirection c ∈ S)
    (hJ : ∀ u ∈ S, baseJacobi H T u ∈ S) : S = ⊤ := by
  let θ := fun i => ev i / 2
  let u : Fin 3 → X := ![apexDirection c, baseJacobi H T (apexDirection c),
    baseJacobi H T (baseJacobi H T (apexDirection c))]
  have hu (j : Fin 3) : u j ∈ S := by
    rcases spatial_cases j with rfl | rfl | rfl
    · exact hw
    · exact hJ _ hw
    · exact hJ _ (hJ _ hw)
  have hJapply (z : X) (i : Fin 3) : baseJacobi H T z i.succ = θ i * z i.succ := by
    rw [baseJacobi_apply]
    simp only [Fin.cases_succ, hdiag, ite_div, zero_div, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, θ]
  have huz (j : Fin 3) : u j 0 = 0 := by
    rcases spatial_cases j with rfl | rfl | rfl
    · rfl
    · change baseJacobi H T (apexDirection c) 0 = 0
      rw [baseJacobi_apply]
      rfl
    · change baseJacobi H T (baseJacobi H T (apexDirection c)) 0 = 0
      rw [baseJacobi_apply]
      rfl
  have hucoord (i j : Fin 3) : u j i.succ = c * θ i ^ (j : ℕ) := by
    rcases spatial_cases j with rfl | rfl | rfl
    · change c = c * θ i ^ 0
      ring
    · change baseJacobi H T (apexDirection c) i.succ = c * θ i ^ 1
      rw [hJapply]
      change θ i * c = c * θ i ^ 1
      ring
    · change baseJacobi H T (baseJacobi H T (apexDirection c)) i.succ = c * θ i ^ 2
      rw [hJapply, hJapply]
      change θ i * (θ i * c) = c * θ i ^ 2
      ring
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => c * θ i ^ (j : ℕ)
  have hθ : Function.Injective θ := by
    intro i j h
    apply hev
    dsimp [θ] at h
    linarith only [h]
  have hdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (KKM.HullSpectralAlgebra.cyclic_det_ne_zero θ (fun _ => c) hθ (fun _ => hc))
  apply top_unique
  intro x _
  let cvec := B⁻¹ *ᵥ (fun i : Fin 3 => x i.succ)
  have hrecon : x 0 • baseDirection + ∑ j : Fin 3, cvec j • u j = x := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, huz, baseDirection, axis]
    · have h := congrFun (Matrix.mulVec_mulVec (fun i : Fin 3 => x i.succ) B B⁻¹) k
      rw [Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec] at h
      change (B *ᵥ cvec) k = x k.succ at h
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hucoord, baseDirection, axis,
        Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero, zero_add]
      rw [← h]
      change (∑ j, cvec j * (c * θ k ^ (j : ℕ))) =
        ∑ j : Fin 3, (c * θ k ^ (j : ℕ)) * cvec j
      apply Finset.sum_congr rfl
      intro j _
      change cvec j * (c * θ k ^ (j : ℕ)) = (c * θ k ^ (j : ℕ)) * cvec j
      exact mul_comm _ _
  rw [← hrecon]
  exact S.add_mem (S.smul_mem _ hv) (S.sum_mem fun j _ => S.smul_mem _ (hu j))

private theorem metricChristoffel_smooth_at_origin (H : QuadraticPart) (T : CubicJet) :
    ContDiffAt ℝ 2 (metricChristoffel (metric H T)) (0 : X) := by
  let data := monopole H T
  have h0 : 0 < data.potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  exact metricChristoffel_contDiffAt_succ (data.metric_posDef h0)
    (fun i j => data.metric_smooth_at (ne_of_gt h0) i j _)

private theorem spatial_time_translate (x : X) (a : ℝ) :
    (fun j : Fin 3 => (a • baseDirection + x) j.succ) = fun j => x j.succ := by
  funext j
  simp [Pi.add_apply, Pi.smul_apply, baseDirection, axis, Pi.single_apply, Fin.succ_ne_zero]

private theorem metric_time_translate (H : QuadraticPart) (T : CubicJet) (a : ℝ) (x : X) :
    metric H T (a • baseDirection + x) = metric H T x := by
  have hspace := spatial_time_translate x a
  have hpot : potential H T (a • baseDirection + x) = potential H T x :=
    congrArg (spatialPotential H T) hspace
  have hgauge (i : Fin 4) : gauge H T i (a • baseDirection + x) = gauge H T i x := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrArg (spatialGauge H T j) hspace
  ext i j
  simp only [metric, GibbonsHawkingAnsatz.Monopole.metric, monopole,
    GibbonsHawkingMetric.metricFrom, hpot, hgauge]

/-- The Christoffel operators vanish on the whole time axis. -/
theorem christoffel_time_axis (H : QuadraticPart) (T : CubicJet) (a : ℝ) :
    metricChristoffel (metric H T) (a • baseDirection) = 0 := by
  have h (i j k : Fin 4) : D i (fun y => metric H T y j k) (a • baseDirection) = 0 := by
    let f := fun y : X => metric H T y j k
    have hdiff : DifferentiableAt ℝ f (a • baseDirection) := by
      apply ((monopole H T).metric_smooth_at ?_ j k 1).differentiableAt le_rfl
      change potential H T (a • baseDirection) ≠ 0
      have hp : potential H T (a • baseDirection) = potential H T 0 := by
        have h : potential H T (a • baseDirection + 0) = potential H T 0 :=
          congrArg (spatialPotential H T) (spatial_time_translate 0 a)
        simpa only [add_zero] using h
      rw [hp, potential_at_origin]
      norm_num
    have hshift : HasFDerivAt (fun x : X => a • baseDirection + x)
        (ContinuousLinearMap.id ℝ X) 0 := (hasFDerivAt_id (0 : X)).const_add _
    have hder : HasFDerivAt f (fderiv ℝ f (a • baseDirection)) (0 : X) := by
      have he : HasFDerivAt f (fderiv ℝ f (a • baseDirection)) (a • baseDirection + 0) := by
        simpa only [add_zero] using hdiff.hasFDerivAt
      have heq : f ∘ (fun x : X => a • baseDirection + x) = f := by
        funext x
        exact congrArg (fun g : Matrix (Fin 4) (Fin 4) ℝ => g j k)
          (metric_time_translate H T a x)
      simpa only [heq, ContinuousLinearMap.comp_id] using he.comp 0 hshift
    change fderiv ℝ f (a • baseDirection) (axis i) = 0
    rw [← hder.fderiv]
    exact metric_first H T i j k
  ext u v k
  rw [metricChristoffel_apply]
  simp only [christoffel_zero h, zero_mul, Finset.sum_const_zero, ContinuousLinearMap.zero_apply, Pi.zero_apply]

set_option maxHeartbeats 800000 in
/-- The endpoint-selected short chord between the prescribed time-axis
points is the straight time-axis curve, with its exact phase. -/
theorem short_base_chord_phase (H : QuadraticPart) (T : CubicJet)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝 0,
      let z := ((-r) • baseDirection, (2 * r) • baseDirection)
      let ab := ((-r) • baseDirection, r • baseDirection)
      ab ∈ g.segmentDomain ∧ g.endpointChart.symm ab = z ∧
        ∀ t ∈ Icc 0 (1 : ℝ),
          g.path z t = (((2 * t - 1) * r) • baseDirection, (2 * r) • baseDirection) := by
  let A := christoffelAcceleration (metricChristoffel (metric H T))
  let z := fun r : ℝ => ((-r) • baseDirection, (2 * r) • baseDirection)
  let ab := fun r : ℝ => ((-r) • baseDirection, r • baseDirection)
  let q := fun (r t : ℝ) => (((2 * t - 1) * r) • baseDirection, (2 * r) • baseDirection)
  have hzlim : Tendsto z (𝓝 0) (𝓝 ((0 : X), (0 : X))) := by
    have h : Continuous z := by unfold z; fun_prop
    simpa [z] using (h.continuousAt (x := 0)).tendsto
  have hablim : Tendsto ab (𝓝 0) (𝓝 ((0 : X), (0 : X))) := by
    have h : Continuous ab := by unfold ab; fun_prop
    simpa [ab] using (h.continuousAt (x := 0)).tendsto
  have hcont := (christoffel_spray_contDiffAt (metricChristoffel_smooth_at_origin H T)).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨K, S, hS, hL⟩ := hcont.exists_lipschitzOnWith
  obtain ⟨R, hR, hRS⟩ := Metric.mem_nhds_iff.mp hS
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, |2 * r| * ‖baseDirection‖ < R := by
    apply IsOpen.eventually_mem (s := {r : ℝ | |2 * r| * ‖baseDirection‖ < R}) ?_ ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · simpa using hR
  filter_upwards [hzlim.eventually (g.source_open.mem_nhds g.rest_mem),
    hzlim.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem),
    hablim.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
    hzlim.eventually (shortExponential_phase_stays_near g (ball_mem_nhds _ hR)), hsmall]
    with r hz hs hab hstay hr
  have hqstay (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : q r t ∈ S := by
    apply hRS
    change dist (q r t) ((0 : X), (0 : X)) < R
    simp only [q, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs]
    refine ⟨lt_of_le_of_lt ?_ hr, hr⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht' : |2 * t - 1| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (abs_nonneg r)) (norm_nonneg _)
  have hqder (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivWithinAt (q r) (spray A (q r t)) (Icc 0 1) t := by
    have hscalar : HasDerivAt (fun s : ℝ => (2 * s - 1) * r) (2 * r) t := by
      simpa using ((((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const r)
    have h := (hscalar.smul_const baseDirection).prodMk
      (hasDerivAt_const (x := t) (c := (2 * r) • baseDirection))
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
  have hpair : g.endpointChart (z r) = ab r := by
    rw [g.endpointChart_apply, ShortExponential.endpoint, heq (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
    norm_num [z, ab, q]
  change ab r ∈ g.segmentDomain ∧ g.endpointChart.symm (ab r) = z r ∧ _
  exact ⟨hab, hpair ▸ g.endpointChart.left_inv hs, heq⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
/-- On an actual short chord through the origin with nonzero time velocity,
the checked metric curvature forces full tangent-cone span when the cone
also contains the prescribed spatial apex direction. -/
theorem short_base_chord_full_span (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ z in 𝓝 ((0 : X), (0 : X)), z ∈ g.source ∧
      ∀ Q : Set X,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ t ∈ Ioo 0 (1 : ℝ), (g.path z t).1 = 0 →
          ∀ l : ℝ, l ≠ 0 → (g.path z t).2 = l • baseDirection →
          apexDirection c ∈ tangentCone Q 0 →
          Submodule.span ℝ (tangentCone Q 0) = ⊤ := by
  let data := monopole H T
  let V : Set X := {y | 0 < data.potential y}
  have hV : IsOpen V := isOpen_lt continuous_const data.potential_smooth.continuous
  have h0 : (0 : X) ∈ V := by change 0 < potential H T 0; rw [potential_at_origin]; norm_num
  let M := coordinateMetricConnection data.metric V hV (fun _ hy => data.metric_posDef hy)
    (fun _ hy i j => (data.metric_smooth_at (ne_of_gt hy) i j 1).differentiableAt le_rfl)
  have hΓ := metricChristoffel_smooth_at_origin H T
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, M.Γ x u v = M.Γ x v u :=
    (Filter.eventually_of_mem (hV.mem_nhds h0) fun y hy => M.torsion_free y hy)
  filter_upwards [ShortChordCones.short_chord_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hseg hpath t ht hx l hl hvel hapex
  have ht' := Ioo_subset_Icc_self ht
  have hder : HasDerivWithinAt (fun s : ℝ => (g.path z s).1) (g.path z t).2 (Icc 0 1) t :=
    (g.follows z hz.1 t ht').fst
  have hdf : HasDerivAt (fun s : ℝ => (g.path z s).1) (l • baseDirection) t :=
    hvel ▸ hder.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hshift : HasDerivAt (fun s : ℝ => t + s * l⁻¹) l⁻¹ 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const l⁻¹).const_add t
  have htmem : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), t + s * l⁻¹ ∈ Icc 0 (1 : ℝ) := by
    have h := hshift.continuousAt.preimage_mem_nhds
      (by simpa only [zero_mul, add_zero] using Icc_mem_nhds ht.1 ht.2)
    exact h
  have hbase : baseDirection ∈ tangentCone Q 0 := by
    apply subset_closure
    refine ⟨fun s => (g.path z (t + s * l⁻¹)).1, by simpa using hx, ?_,
      (htmem.mono fun s hs => hpath _ hs).filter_mono nhdsWithin_le_nhds⟩
    have hdf' : HasDerivAt (fun s : ℝ => (g.path z s).1) (l • baseDirection)
        (t + 0 * l⁻¹) := by simpa only [zero_mul, add_zero] using hdf
    have h := hdf'.scomp 0 hshift
    rw [smul_smul, inv_mul_cancel₀ hl, one_smul] at h
    simpa only [Function.comp_apply] using h
  obtain ⟨P, _, _, _, hsigned, _⟩ := hz.2 Q hseg hpath
  have hm := HullContactGeometry.mapsTo_span_of_signed
    (K := tangentCone Q 0) (J := baseJacobi H T) (by
      intro L hL v hv hzv
      have h := hsigned t ht L
      rw [hx, hvel] at h
      have hh := h hL v hv hzv
      rw [curvatureOperator_apply, curvature_smul, ← curvatureOperator_apply] at hh
      change 0 ≤ L (l ^ 2 • baseJacobi H T v) at hh
      rw [map_smul, smul_eq_mul] at hh
      exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero hl))
  exact baseJacobi_span H T ev hev hdiag hc _ (Submodule.subset_span hbase)
    (Submodule.subset_span hapex) hm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
/-- Every sufficiently small prescribed triple forces full cone span at the
origin in any set containing it and closed under the short segment map. -/
theorem prescribed_triple_full_span (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ Q : Set X,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (-r) • baseDirection ∈ Q → r • baseDirection ∈ Q →
      g.endpoint (0, r • apexDirection c) ∈ Q →
      Submodule.span ℝ (tangentCone Q 0) = ⊤ := by
  let z := fun r : ℝ => ((-r) • baseDirection, (2 * r) • baseDirection)
  let a := fun r : ℝ => r • apexDirection c
  let d : ℝ → X × X := fun r => (0, g.endpoint (0, a r))
  have hzlim : Tendsto z (𝓝 0) (𝓝 ((0 : X), (0 : X))) := by
    have h : Continuous z := by unfold z; fun_prop
    simpa [z] using (h.continuousAt (x := 0)).tendsto
  have halim : Tendsto a (𝓝 0) (𝓝 (0 : X)) := by
    have h : Continuous a := by unfold a; fun_prop
    simpa [a] using (h.continuousAt (x := 0)).tendsto
  have hdlim : Tendsto d (𝓝 0) (𝓝 ((0 : X), (0 : X))) := by
    have h := g.endpoint_velocity_deriv.continuousAt.tendsto.comp halim
    simpa only [d, Function.comp_def, g.endpoint_at_rest] using tendsto_const_nhds.prodMk_nhds h
  have hrest : Tendsto (fun r => ((0 : X), a r)) (𝓝 0) (𝓝 ((0 : X), (0 : X))) :=
    tendsto_const_nhds.prodMk_nhds halim
  have hrad := shortExponential_eventual_radial g
    (fun x v l => by simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two])
    ((christoffel_spray_contDiffAt (metricChristoffel_smooth_at_origin H T)).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hsv := hzlim.eventually (short_base_chord_full_span H T ev hev hdiag hc g)
  have hevent := (short_base_chord_phase H T g).and (hsv.and
    ((halim.eventually hrad).and
      ((hrest.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)).and
        (hdlim.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)))))
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hrpos
  obtain ⟨⟨hab, habinv, hphase⟩, hs, hrad', hsource, hd⟩ := hr
  intro Q hseg hneg hpos hapex
  have hbase (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : (g.path (z r) t).1 ∈ Q := by
    have h := hseg _ hab hneg hpos t ht
    rwa [ShortExponential.segment, habinv] at h
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hmiddle := hphase (1 / 2) (Ioo_subset_Icc_self ht)
  have hx : (g.path (z r) (1 / 2)).1 = 0 := by
    simpa [z] using congrArg Prod.fst hmiddle
  have h0 : (0 : X) ∈ Q := hx ▸ hbase _ (Ioo_subset_Icc_self ht)
  have hdInv : g.endpointChart.symm (d r) = (0, a r) :=
    g.endpointChart.left_inv hsource
  have haQ (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      g.endpoint (0, t • a r) ∈ Q := by
    have h := hseg (d r) hd h0 hapex t ht
    rwa [ShortExponential.segment, hdInv, ← hrad' t ht] at h
  have harc : a r ∈ tangentCone Q 0 := by
    apply subset_closure
    refine ⟨fun t => g.endpoint (0, t • a r), ?_, ?_, ?_⟩
    · simpa only [zero_smul] using g.endpoint_at_rest
    · have harg : HasDerivAt (fun t : ℝ => t • a r) (a r) 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (a r)
      have he : HasFDerivAt (fun v : X => g.endpoint (0, v))
          (ContinuousLinearMap.id ℝ X) ((0 : ℝ) • a r) := by
        simpa only [zero_smul] using g.endpoint_velocity_deriv.hasFDerivAt
      simpa only [ContinuousLinearMap.id_apply, Function.comp_apply] using
        he.comp_hasDerivAt 0 harg
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t h₁ h₂
      exact haQ t ⟨le_of_lt h₁, le_of_lt h₂⟩
  have hrgt : 0 < r := hrpos
  have ha : apexDirection c ∈ tangentCone Q 0 := by
    have h := smul_mem_tangentCone h0 (inv_nonneg.mpr hrgt.le) harc
    simpa only [a, smul_smul, inv_mul_cancel₀ hrgt.ne', one_smul] using h
  exact hs.2 Q hseg hbase _ ht hx (2 * r) (mul_ne_zero (by norm_num) hrgt.ne')
    (congrArg Prod.snd hmiddle) ha

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The actual short segments generate interior from every sufficiently small
prescribed triple with a simple diagonal quadratic Hessian. -/
theorem prescribed_triple_interior (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ Q : Set X,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (-r) • baseDirection ∈ Q → r • baseDirection ∈ Q →
      g.endpoint (0, r • apexDirection c) ∈ Q → (interior Q).Nonempty := by
  filter_upwards [prescribed_triple_full_span H T ev hev hdiag hc g,
    (short_base_chord_phase H T g).filter_mono nhdsWithin_le_nhds] with r hspan hphase
  intro Q hseg hneg hpos hapex
  obtain ⟨hab, hinv, hpath⟩ := hphase
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hx := hseg _ hab hneg hpos _ ht
  rw [ShortExponential.segment, hinv, hpath _ ht] at hx
  have h0 : (0 : X) ∈ Q := by simpa using hx
  exact HullInterpolation.interior_of_short_segment_span g
    (christoffel_spray_contDiffAt (metricChristoffel_smooth_at_origin H T))
    (fun x v l => by simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two])
    h0 hseg (hspan Q hseg hneg hpos hapex)

set_option maxRecDepth 2048 in
/-- Both the finite-stage chart hull and its closure have nonempty interior
at every sufficiently small positive radius. -/
theorem prescribed_triple_hull_interior (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      let J := HullInterpolation.shortHull g G
      (interior J).Nonempty ∧ (interior (closure J)).Nonempty := by
  filter_upwards [prescribed_triple_interior H T ev hev hdiag hc g] with r h
  dsimp only
  let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
  have hsub := HullInterpolation.subset_shortHull g G
  have hJ := h _ (HullInterpolation.shortHull_segmentClosed g G)
    (hsub (by simp [G])) (hsub (by simp [G])) (hsub (by simp [G]))
  exact ⟨hJ, hJ.mono (interior_mono subset_closure)⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.baseJacobi_apply
#print axioms KKM.GibbonsHawkingFamily.baseJacobi_span
#print axioms KKM.GibbonsHawkingFamily.short_base_chord_full_span

#print axioms KKM.GibbonsHawkingFamily.christoffel_time_axis
#print axioms KKM.GibbonsHawkingFamily.short_base_chord_phase

#print axioms KKM.GibbonsHawkingFamily.prescribed_triple_full_span


#print axioms KKM.GibbonsHawkingFamily.prescribed_triple_interior
#print axioms KKM.GibbonsHawkingFamily.prescribed_triple_hull_interior
