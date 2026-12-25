import EinsteinHigherTrialMatching
import EinsteinTrialConstraints

/-! Gaussian evolution of the corrected initial data and realization
of the curvature one-jet, with finite spatial indices. -/

open Filter Set
open scoped Topology Matrix BigOperators

namespace KKM.EinsteinHigherTrialEvolution

open CoordinateMetricJet CoordinateRicci CoordinateBianchi ShortGeodesicChart
open EinsteinGaussianEquations AnalyticDirectionalJets
open EinsteinHigherConstraintNormal
open EinsteinTrialConstraints (inverse_partial slice_derivative atTime_coordinates)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {p : ℕ}

set_option maxHeartbeats 1000000 in
private theorem momentum_constraint_eq {h : SpatialMetric (Spatial κ)}
    {t : ℝ} {z : Coords (Spatial κ)}
    (hp : ∀ᶠ y in 𝓝 (atTime t z), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) (atTime t z)) (lam : ℝ)
    (i : Spatial κ) :
    spatialConstraints (slice h t) (secondForm h ∘ atTime t) z lam (some i) =
      momentum h (atTime t z) i := by
  let x := atTime t z
  let g := slice h t
  let K := secondForm h ∘ atTime t
  let C := connection g
  let G := (g z)⁻¹
  have haT (y : Coords (Spatial κ)) : AnalyticAt ℝ (atTime t) y :=
    (spatialLift : Coords (Spatial κ) →L[ℝ] Space (Spatial κ)).analyticAt y |>.add analyticAt_const
  have hgp : ∀ᶠ y in 𝓝 z, (g y).PosDef := (haT z).continuousAt.tendsto.eventually hp
  have hga (i j : (Spatial κ)) : AnalyticAt ℝ (fun y => g y i j) z := (ha i j).comp (haT z)
  have hKa (i j : (Spatial κ)) : AnalyticAt ℝ (fun y => K y i j) z :=
    ((analytic_d (ha i j) (axis none)).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).comp (haT z)
  have hI := EinsteinConstraintNormalForm.analytic_inverse_entry hga (ne_of_gt hgp.self_of_nhds.det_pos)
  have hu := hgp.mono fun _ hy => isUnit_iff_ne_zero.mpr (ne_of_gt hy.det_pos)
  have hGa (i j : (Spatial κ)) : AnalyticAt ℝ (fun y => (h y)⁻¹ i j) x :=
    EinsteinConstraintNormalForm.analytic_inverse_entry ha (ne_of_gt hp.self_of_nhds.det_pos) i j
  have hg (i j : (Spatial κ)) : g z i j = h x i j := rfl
  have hsym (i j : (Spatial κ)) : h x i j = h x j i := by simpa using congrFun (congrFun hp.self_of_nhds.1 j) i
  have hC (a b c : (Spatial κ)) : C a z b c = spatialSymbol h b a c x := by
    simp only [C, connection, christoffelEntry, spatialSymbol, g, slice, hg]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hd (a b c : (Spatial κ)) : metricPartial (slice h t) a b c z =
        D (some a) (fun y => h y b c) x := slice_derivative t z a (ha b c).differentiableAt
    simp only [hd]
    rfl
  have hc (a : (Spatial κ)) : matrixD a g z = (C a z)ᵀ * g z + g z * C a z := by
    ext i j
    have he := metricChristoffel_compatible_entries hgp.self_of_nhds
      (fun i j => hgp.mono fun y hy => by simpa using congrFun (congrFun hy.1 j) i) a i j
    change D a (fun y => g y i j) z = _ at he
    simp only [matrixD, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, C, connection]
    rw [he]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hg, hg, hsym k j, mul_comm]
  have hShape (a i j : (Spatial κ)) :
      D (some a) (fun y => shape h y i j) x =
        (-(C a z * (G * K z)) + G * covTwo C K a z + (G * K z) * C a z) i j := by
    have hs (i j : (Spatial κ)) : DifferentiableAt ℝ (fun y => shape h y i j) x := by
      simp only [shape, Matrix.mul_apply]
      exact DifferentiableAt.sum fun k _ => (hGa i k).differentiableAt.mul
        ((analytic_d (ha k j) (axis none)).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).differentiableAt
    rw [← slice_derivative t z a (hs i j)]
    change matrixD a (fun y => (g y)⁻¹ * K y) z i j = _
    rw [partial_mul a (fun i j => (hI i j).differentiableAt)
      (fun i j => (hKa i j).differentiableAt)]
    rw [inverse_partial (fun i j => (hga i j).differentiableAt)
      (fun i j => (hI i j).differentiableAt) hu a (hc a)]
    apply congrArg (fun A : Mat (Spatial κ) => A i j)
    simp only [G, covTwo, neg_mul, add_mul, mul_sub, mul_assoc]
    abel

  have hdiv (a k i : Spatial κ) :
      spatialShapeDerivative h x a k i = (G * covTwo C K a z) k i := by
    unfold spatialShapeDerivative
    rw [hShape]
    simp only [← hC, show shape h x = G * K z from rfl,
      Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp only [Finset.sum_sub_distrib]
    simp_rw [mul_comm (∑ j, G k j * K z j _)]
    ring
  have htr : D (some i) (mean h) x = Matrix.trace (G * covTwo C K i z) := by
    have hs : DifferentiableAt ℝ (mean h) x := by
      change DifferentiableAt ℝ (fun y => ∑ a, ∑ b,
        ((h y)⁻¹ : Coeff κ) a b * secondForm h y b a) x
      exact DifferentiableAt.sum fun a _ => DifferentiableAt.sum fun b _ =>
        (hGa a b).differentiableAt.mul ((analytic_d (ha b a) (axis none)).div analyticAt_const
          (by norm_num : (2 : ℝ) ≠ 0)).differentiableAt
    rw [← slice_derivative t z i hs]
    change D i (fun y => Matrix.trace ((g y)⁻¹ * K y)) z = _
    exact derivative_metric_trace C g K (fun a b => (hga a b).differentiableAt)
      (fun a b => (hKa a b).differentiableAt) (fun a b => (hI a b).differentiableAt) hu i (hc i)
  have hsym (a b : Spatial κ) : covTwo C K i z a b = covTwo C K i z b a := by
    have hse : ∀ᶠ y in 𝓝 z, (K y)ᵀ = K y := by
      filter_upwards [((haT z).continuousAt.tendsto.eventually hp.eventually_nhds)] with y hy
      ext a b
      change D none (fun u => h u b a) (atTime t y) / 2 =
        D none (fun u => h u a b) (atTime t y) / 2
      rw [(D_congr none (hy.mono fun _ hh => by
        simpa using congrFun (congrFun hh.1 a) b)).self_of_nhds]
    exact congrFun (congrFun (covTwo_symm C K hse i) b) a
  rw [momentum_eq_divergence hp (fun a b => (ha a b).contDiffAt),htr]
  change spatialConstraints g K z lam (some i) = (∑ a, spatialShapeDerivative h x a a i) - _
  simp only [hdiv, Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  unfold spatialConstraints
  simp only [Option.elim_some]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hsym b a]
  simp only [covTwo, matrixD, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    C, connection]
  simp only [G, Finset.sum_add_distrib]
  have hmul (c a b u v : Spatial κ) :
      K z u v * christoffelEntry g c a b z = christoffelEntry g c a b z * K z u v := mul_comm _ _
  simp_rw [hmul]
  ring

/-- Both intrinsic constraints on each Gaussian slice are actual
contractions of the ambient Einstein defect. -/
theorem spatial_constraints_of_gaussian {h : SpatialMetric (Spatial κ)} {t : ℝ}
    {z : Coords (Spatial κ)} (hp : ∀ᶠ y in 𝓝 (atTime t z), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) (atTime t z)) (lam : ℝ) :
    spatialConstraints (slice h t) (secondForm h ∘ atTime t) z lam =
      (fun j => j.elim
        (metricTrace (gaussian h (atTime t z)) (defect h (atTime t z) lam) -
          2 * defect h (atTime t z) lam none none)
        (fun i => defect h (atTime t z) lam (some i) none)) := by
  funext j
  cases j with
  | none => exact scalar_constraint_eq_gaussian hp (fun i j => (ha i j).contDiffAt) lam
  | some i =>
    exact (momentum_constraint_eq hp ha lam i).trans
      (momentum_eq_defect hp (fun a b => (ha a b).contDiffAt) lam i)

private theorem spatial_constraints_congr {h K g L : Coords (Spatial κ) → Coeff κ}
    {x : Coords (Spatial κ)} (lam : ℝ) (hh : h =ᶠ[𝓝 x] g) (hk : K =ᶠ[𝓝 x] L)
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    spatialConstraints h K x lam = spatialConstraints g L x lam := by
  have hp' : ∀ᶠ y in 𝓝 x, (g y).PosDef := (hh.and hp).mono fun _ ⟨he,hp⟩ => he ▸ hp
  have ha' i j := (ha i j).congr_of_eventuallyEq
    (hh.mono fun _ he => (congrFun (congrFun he i) j).symm)
  rw [spatialConstraints_eq_residual hp ha, spatialConstraints_eq_residual hp' ha']
  have hd (i j a : Spatial κ) : D a (fun y => h y i j) =ᶠ[𝓝 x] D a (fun y => g y i j) :=
    D_congr a (hh.mono fun _ hy => congrFun (congrFun hy i) j)
  have kd (i j a : Spatial κ) : D a (fun y => K y i j) x = D a (fun y => L y i j) x :=
    (D_congr a (hk.mono fun _ hy => congrFun (congrFun hy i) j)).self_of_nhds
  have h₂ : metricSecondPart h x = metricSecondPart g x := by
    funext a b i j
    exact (D_congr a (hd i j b)).self_of_nhds
  simp only [hh.self_of_nhds, hk.self_of_nhds, h₂, kd, (hd _ _ _).self_of_nhds]


open AnalyticCurvatureJets (EqJet)

private abbrev Physical (κ : Type) := Option (Spatial κ)

private noncomputable def defectConstraints (h : SpatialMetric (Spatial κ)) (lam : ℝ)
    (x : Space (Spatial κ)) : Physical κ → ℝ :=
  fun j => j.elim (metricTrace (gaussian h x) (defect h x lam) - 2 * defect h x lam none none)
    (fun i => defect h x lam (some i) none)

private theorem defectConstraints_jet_zero {h : SpatialMetric (Spatial κ)} {x : Space (Spatial κ)}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x) {lam : ℝ} {m : ℕ}
    (he : ∀ i j, EqJet m x (fun y => defect h y lam i j) (fun _ => 0))
    (w : List (Physical κ)) (hw : w.length ≤ m) :
    jet axis w (defectConstraints h lam) x = 0 := by
  let B (y : Space (Spatial κ)) (i j : Physical κ) : ℝ := ((gaussian h y)⁻¹ : Mat (Physical κ)) i j
  let E (y : Space (Spatial κ)) : Physical κ → (Physical κ) → ℝ := defect h y lam
  let P := (Physical κ) → (Physical κ) → ℝ
  have hB : AnalyticAt ℝ B x := by
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
    apply EinsteinConstraintNormalForm.analytic_inverse_entry (A := gaussian h) _
      (ne_of_gt (block_posDef _ hp.self_of_nhds).det_pos)
    intro a b
    cases a <;> cases b <;> first | exact analyticAt_const | exact ha _ _
  have heA i j := EinsteinConstraintPropagation.analytic_defect hp
    (fun a b => (ha a b).eventually_analyticAt) lam i j
  have hE : AnalyticAt ℝ E x := AnalyticAt.pi fun i => AnalyticAt.pi (heA i)
  have hZ : Agree axis w x E (fun _ => (0 : P)) :=
    Agree.pi hE analyticAt_const fun i =>
      Agree.pi (AnalyticAt.pi fun j =>
        EinsteinConstraintPropagation.analytic_defect hp
          (fun a b => (ha a b).eventually_analyticAt) lam i j) analyticAt_const
        fun j z hz => he i j z (hz.length_le.trans hw)
  let Φ (b : P × P) : Physical κ → ℝ :=
    fun j => j.elim ((∑ i, ∑ j, b.1 i j * b.2 j i) - 2 * b.2 none none)
      (fun i => b.2 (some i) none)
  have hΦ (u : P × P) : AnalyticAt ℝ Φ u := by
    have h₁ (i j : Physical κ) : AnalyticAt ℝ (fun b : P × P => b.1 i j) u := by
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical κ => ℝ) j).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical κ => (Physical κ) → ℝ) i).analyticAt _).comp
          analyticAt_fst)
    have h₂ (i j : Physical κ) : AnalyticAt ℝ (fun b : P × P => b.2 i j) u := by
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical κ => ℝ) j).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical κ => (Physical κ) → ℝ) i).analyticAt _).comp
          analyticAt_snd)
    apply AnalyticAt.pi
    rintro (_ | i)
    · simpa [Φ] using
        (Finset.analyticAt_sum Finset.univ fun i _ =>
          Finset.analyticAt_sum Finset.univ fun j _ => (h₁ i j).mul (h₂ j i)).sub
          ((analyticAt_const (v := (2 : ℝ))).mul (h₂ none none))
    · simpa [Φ] using h₂ (some i) none
  have hc : Agree axis w x (fun y => (B y, E y)) (fun y => (B y, (0 : P))) :=
    (show Agree axis w x B B from fun _ _ => rfl).prod hZ hB hB hE analyticAt_const
  have hz := hc.comp w (hB.prod hE) (hB.prod analyticAt_const) (hΦ _) w (List.Sublist.refl _)
  have h₀ : Φ ∘ (fun y => (B y, (0 : P))) = fun _ => (0 : Physical κ → ℝ) := by
    funext y i
    cases i <;> simp [Φ, P, Pi.zero_apply]
  rw [h₀, jet_zero] at hz
  have hF : defectConstraints h lam = Φ ∘ (fun y => (B y, E y)) := by
    funext y j
    cases j <;> rfl
  rw [hF]
  exact hz

/-- Restricting the ambient defect to the initial hypersurface preserves
the vanishing residual jets required by the constraint matching theorem. -/
theorem initial_constraint_jets_zero {h : SpatialMetric (Spatial κ)}
    (hp : ∀ᶠ y in 𝓝 (0 : Space (Spatial κ)), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0) {lam : ℝ} {m : ℕ}
    (he : ∀ i j, EqJet m 0 (fun y => defect h y lam i j) (fun _ => 0))
    (w : List (Spatial κ)) (hw : w.length ≤ m) :
    jet axis w (fun z => spatialConstraints (slice h 0) (secondForm h ∘ atTime 0) z lam) 0 = 0 := by
  have hA : ∀ᶠ y in 𝓝 (0 : Space (Spatial κ)), ∀ i j, AnalyticAt ℝ (fun z => h z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ha i j).eventually_analyticAt
  have hl : Tendsto (atTime 0 : Coords (Spatial κ) → Space (Spatial κ)) (𝓝 0) (𝓝 0) := by
    have hc : (atTime 0 : Coords (Spatial κ) → Space (Spatial κ)) = spatialLift := by
      funext z
      simp [atTime]
    rw [hc]
    simpa only [map_zero] using
      ((spatialLift : Coords (Spatial κ) →L[ℝ] Space (Spatial κ)).continuous.continuousAt (x := 0)).tendsto
  have hs : (fun z => spatialConstraints (slice h 0) (secondForm h ∘ atTime 0) z lam) =ᶠ[𝓝 0]
      defectConstraints h lam ∘ atTime 0 :=
    (hl.eventually (hp.eventually_nhds.and hA)).mono fun z hz =>
      spatial_constraints_of_gaussian hz.1 hz.2 lam
  have hD : AnalyticAt ℝ (defectConstraints h lam) (0 : Space (Spatial κ)) := by
    apply AnalyticAt.pi
    rintro (_ | i)
    · have hB := EinsteinConstraintNormalForm.analytic_inverse_entry
          (A := gaussian h) (fun i j => by
            cases i <;> cases j <;> first | exact analyticAt_const | exact ha _ _)
          (ne_of_gt (block_posDef _ hp.self_of_nhds).det_pos)
      have hE i j := EinsteinConstraintPropagation.analytic_defect hp
        (fun a b => (ha a b).eventually_analyticAt) lam i j
      simpa [defectConstraints, metricTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply] using
        (Finset.analyticAt_sum Finset.univ fun i _ =>
           Finset.analyticAt_sum Finset.univ fun j _ => (hB i j).mul (hE j i)).sub
          ((analyticAt_const (v := (2 : ℝ))).mul (hE none none))
    · exact EinsteinConstraintPropagation.analytic_defect hp
        (fun a b => (ha a b).eventually_analyticAt) lam (some i) none
  have hb (i : (Spatial κ)) : spatialLift (axis i) = (axis (some i) : Space (Spatial κ)) := by
    funext j
    cases j <;> simp [spatialLift, axis, Pi.single_apply]
  rw [(congr_jet axis w hs).self_of_nhds]
  have hj := jet_affine axis (axis ∘ some) spatialLift ((0 : ℝ) • (axis none : Space (Spatial κ))) hb w
    (x := (0 : Coords (Spatial κ))) (f := defectConstraints h lam) (by simpa using hD)
  change jet axis w (fun z => defectConstraints h lam (atTime 0 z)) 0 = _
  have hk := defectConstraints_jet_zero hp ha he (w.map some) (by simpa using hw)
  rw [jet_map] at hk
  exact hj.trans (by simpa only [zero_smul, add_zero, map_zero] using hk)

open EinsteinGaussianEvolution (JointOf TangentOf atParameter atParameter_analytic
  atParameter_mem_ball_finite slice_partial boundaryCoordinates spatialInclude solve_evolution)

private abbrev Ambient (κ : Type) (p : ℕ) := JointOf (Spatial κ) p
private abbrev Initial (κ : Type) (p : ℕ) := EinsteinHigherConstraintCauchy.Domain κ p

private noncomputable def pack : Coords (TangentOf (Spatial κ) p) →L[ℝ] Initial κ p :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (i.elim (.inl none) (Sum.elim (fun a => .inl (some a)) Sum.inr))

private noncomputable def initialEmbedding : Initial κ p →L[ℝ] Ambient κ p :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | none => 0
    | some (.inl a) => ContinuousLinearMap.proj (EinsteinHigherConstraintCauchy.physicalIndex a)
    | some (.inr b) => ContinuousLinearMap.proj (some (.inr b))

private theorem pack_boundary (θ : Coords (Fin p)) (z : Coords (Spatial κ)) :
    pack (boundaryCoordinates (atParameter θ (atTime 0 z))) =
      EinsteinHigherConstraintCauchy.atParameter θ z := by
  have hz := (atTime_coordinates 0 z).2
  funext i
  rcases i with _ | (i | i) <;>
    simp [pack, show ∀ (y : Ambient κ p) j, boundaryCoordinates y j = y (some j) from fun _ _ => rfl,
      atParameter,spatialInclude, EinsteinHigherConstraintCauchy.atParameter,
      EinsteinHigherConstraintCauchy.physicalLift,
      show ∀ a, atTime 0 z (some a) = z a from congrFun hz]

private theorem embedding_parameter (θ : Coords (Fin p)) (z : Coords (Spatial κ)) :
    initialEmbedding (EinsteinHigherConstraintCauchy.atParameter θ z) =
      atParameter θ (atTime 0 z) := by
  have hz := atTime_coordinates 0 z
  funext i
  rcases i with _ | (i | i)
  · simpa [initialEmbedding, atParameter, spatialInclude] using hz.1.symm
  · cases i <;>
      simp [initialEmbedding, EinsteinHigherConstraintCauchy.physicalIndex, atParameter,
        spatialInclude, EinsteinHigherConstraintCauchy.atParameter,
        EinsteinHigherConstraintCauchy.physicalLift, show ∀ a, atTime 0 z (some a) = z a from congrFun hz.2]
  · simp [initialEmbedding, atParameter,spatialInclude,
      EinsteinHigherConstraintCauchy.atParameter, EinsteinHigherConstraintCauchy.physicalLift]

private theorem slice_ball {z : Coords (Spatial κ)} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ Metric.ball 0 r) : atTime 0 z ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hz ⊢
  intro i
  cases i with
  | none => simpa [(atTime_coordinates 0 z).1] using hr
  | some a => simpa only [congrFun (atTime_coordinates 0 z).2 a] using hz a

omit [DecidableEq κ] in
private theorem space_ball {x : Space (Spatial κ)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball 0 r) : (fun i => x (some i)) ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx ⊢
  exact fun a => hx (some a)

omit [Fintype κ] in
private theorem timeZero_of_zero {x : Space (Spatial κ)} (hx : x none = 0) :
    atTime 0 (fun i => x (some i)) = x := by
  funext i
  cases i with
  | none => simpa only [(atTime_coordinates 0 _).1] using hx.symm
  | some a => exact congrFun (atTime_coordinates 0 _).2 a

private noncomputable def jointSecondForm (g : Ambient κ p → Coeff κ) (x : Ambient κ p) : Coeff κ :=
  fun i j => D none (fun y => g y i j) x / 2

private theorem secondForm_slice {g : Ambient κ p → Coeff κ} (θ : Coords (Fin p))
    (x : Space (Spatial κ))
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (atParameter θ x)) :
    secondForm (g ∘ atParameter θ) x = jointSecondForm g (atParameter θ x) := by
  funext i j
  exact congrArg (fun q : ℝ => q / 2) (slice_partial (f := fun y => g y i j) θ x none (ha i j))

private theorem evolved_initial_comparison {g k : Ambient κ p → Coeff κ}
    (H K : Initial κ p → Coeff κ) {r : ℝ} (hr : 0 < r) (θ : Coords (Fin p))
    (hθ : θ ∈ Metric.ball 0 r) {z : Coords (Spatial κ)} (hz : z ∈ Metric.ball 0 r)
    (ha : ∀ x ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hi : ∀ x ∈ Metric.ball 0 r, x none = 0 →
      g x = H (pack (boundaryCoordinates x)) ∧ k x = K (pack (boundaryCoordinates x)))
    (hk : ∀ x ∈ Metric.ball 0 r, ∀ i j, D none (fun y => g y i j) x = 2 * k x i j) :
    (slice (g ∘ atParameter θ) 0 =ᶠ[𝓝 z] H ∘ EinsteinHigherConstraintCauchy.atParameter θ) ∧
    (secondForm (g ∘ atParameter θ) ∘ atTime 0 =ᶠ[𝓝 z]
      K ∘ EinsteinHigherConstraintCauchy.atParameter θ) := by
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hz
  have hj (w : Coords (Spatial κ)) (hw : w ∈ Metric.ball 0 r) : atParameter θ (atTime 0 w) ∈ Metric.ball 0 r :=
    (atParameter_mem_ball_finite hr).mpr ⟨slice_ball hr hw,hθ⟩
  have ht (w : Coords (Spatial κ)) : atParameter θ (atTime 0 w) none = 0 := by
    simp [atParameter, spatialInclude, (atTime_coordinates 0 w).1]
  constructor
  · filter_upwards [hnear] with w hw
    exact ((hi _ (hj w hw) (ht w)).1).trans (congrArg H (pack_boundary θ w))
  · filter_upwards [hnear] with w hw
    rw [Function.comp_apply, secondForm_slice θ (atTime 0 w)
      (fun i j => (ha _ (hj w hw) i j).differentiableAt)]
    funext i j
    rw [jointSecondForm, hk _ (hj w hw) i j, (hi _ (hj w hw) (ht w)).2, pack_boundary θ w]
    change 2 * K (EinsteinHigherConstraintCauchy.atParameter θ w) i j / 2 =
      K (EinsteinHigherConstraintCauchy.atParameter θ w) i j
    ring

set_option maxHeartbeats 1100000 in
/-- Evolve the constraint-corrected initial data. The ambient Einstein
equation follows from the intrinsic constraints by Bianchi propagation. -/
theorem evolve_corrected_data (H K : Initial κ p → Coeff κ) (lam : ℝ) {s : ℝ} (hs : 0 < s)
    (hI : H 0 = 1)
    (hdata : ∀ x ∈ Metric.ball 0 s, (H x).PosDef ∧ (K x).IsHermitian ∧
      ∀ i j, AnalyticAt ℝ (fun y => H y i j) x ∧ AnalyticAt ℝ (fun y => K y i j) x)
    (hcon : ∀ θ z, EinsteinHigherConstraintCauchy.atParameter θ z ∈ Metric.ball 0 s →
      spatialConstraints (H ∘ EinsteinHigherConstraintCauchy.atParameter θ)
        (K ∘ EinsteinHigherConstraintCauchy.atParameter θ) z lam = 0) :
    ∃ (r : ℝ) (g : Ambient κ p → Coeff κ), 0 < r ∧ r ≤ s ∧
      (∀ x ∈ Metric.ball 0 r, (g x).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun y => g y i j) x) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (g ∘ atParameter θ) x lam = 0) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ z ∈ Metric.ball 0 r,
        (slice (g ∘ atParameter θ) 0 =ᶠ[𝓝 z] H ∘ EinsteinHigherConstraintCauchy.atParameter θ) ∧
        (secondForm (g ∘ atParameter θ) ∘ atTime 0 =ᶠ[𝓝 z]
          K ∘ EinsteinHigherConstraintCauchy.atParameter θ) := by
  have h0 := hdata 0 (Metric.mem_ball_self hs)
  have hPack : AnalyticAt ℝ (pack : Coords (TangentOf (Spatial κ) p) → Initial κ p) 0 :=
    (pack (κ := κ) (p := p)).analyticAt _
  have hA (i j : Spatial κ) : AnalyticAt ℝ (fun y => H (pack y) i j) 0 :=
    AnalyticAt.comp (f := pack) (g := fun y => H y i j)
      (by rw [map_zero]; exact (h0.2.2 i j).1) hPack
  have kA (i j : Spatial κ) : AnalyticAt ℝ (fun y => K (pack y) i j) 0 :=
    AnalyticAt.comp (f := pack) (g := fun y => K y i j)
      (by rw [map_zero]; exact (h0.2.2 i j).2) hPack
  have hN : ∀ᶠ y in 𝓝 (0 : Coords (TangentOf (Spatial κ) p)), pack y ∈ Metric.ball 0 s :=
    pack.continuous.continuousAt.tendsto.eventually
      (by rw [map_zero]; exact Metric.ball_mem_nhds _ hs)
  obtain ⟨t,g,k,_,ht,hreg,hinit,htan⟩ := solve_evolution lam (H ∘ pack) (K ∘ pack) hA kA
    (hN.mono fun _ hy => (hdata _ hy).1.1) (hN.mono fun _ hy => (hdata _ hy).2.1)
    (by rwa [Function.comp_apply, map_zero])
  let r := min s t
  have hr : 0 < r := lt_min hs ht
  have hrt : r ≤ t := min_le_right _ _
  have hrs : r ≤ s := min_le_left _ _
  have hR y (hy : y ∈ Metric.ball 0 r) := hreg y (Metric.ball_subset_ball hrt hy)
  have hA y (hy : y ∈ Metric.ball 0 r) i j := ((hR y hy).2.2 i j).1
  have hInit θ (hθ : θ ∈ Metric.ball 0 r) z (hz : z ∈ Metric.ball 0 r) :=
    evolved_initial_comparison H K hr θ hθ hz hA
      (fun x hx => hinit x (Metric.ball_subset_ball hrt hx))
      (fun y hy i j => ((hR y hy).2.2 i j).2.2.2.1)
  refine ⟨r,g,hr,hrs,fun y hy => ⟨(hR y hy).1,hA y hy⟩,?_,hInit⟩
  intro θ x hx
  obtain ⟨hxb,hθ⟩ := (atParameter_mem_ball_finite hr).1 hx
  have hm (y : Space (Spatial κ)) (hy : y ∈ Metric.ball 0 r) := (atParameter_mem_ball_finite hr).2 ⟨hy,hθ⟩
  have hp y (hy : y ∈ Metric.ball 0 r) := (hR _ (hm y hy)).1
  have ha (i j : Spatial κ) y (hy : y ∈ Metric.ball 0 r) :
      AnalyticAt ℝ (fun z => (g ∘ atParameter θ) z i j) y :=
    (hA _ (hm y hy) i j).comp (f := atParameter θ) (atParameter_analytic θ y)
  have hT y (hy : y ∈ Metric.ball 0 r) i j :=
    sub_eq_zero.mpr (htan θ y (Metric.ball_subset_ball hrt (hm y hy)) i j)
  have hzero y (hy : y ∈ Metric.ball 0 r) (hy0 : y none = 0) :
      (spatialScalar (g ∘ atParameter θ) y + squareNorm (g ∘ atParameter θ) y -
        mean (g ∘ atParameter θ) y ^ 2 - ((Fintype.card (Spatial κ) : ℝ) - 1) * lam = 0) ∧
      ∀ i, momentum (g ∘ atParameter θ) y i = 0 := by
    let z : Coords (Spatial κ) := fun a => y (some a)
    have hz := space_ball hr hy
    have hzy : atTime 0 z = y := timeZero_of_zero hy0
    have hJ := hInit θ hθ z hz
    have hNy : ∀ᶠ w in 𝓝 y, w ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hy
    have hpn : ∀ᶠ w in 𝓝 y, ((g ∘ atParameter θ) w).PosDef :=
      hNy.mono fun w hw => hp w hw
    have hcs : spatialConstraints (slice (g ∘ atParameter θ) 0)
        (secondForm (g ∘ atParameter θ) ∘ atTime 0) z lam = 0 := by
      rw [spatial_constraints_congr lam hJ.1 hJ.2]
      · exact hcon θ z ((EinsteinHigherConstraintCauchy.atParameter_mem_ball hs).2
          ⟨Metric.ball_subset_ball hrs hz,Metric.ball_subset_ball hrs hθ⟩)
      · have hNz : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hz
        exact hNz.mono fun w hw => hp _ (slice_ball hr hw)
      · intro i j
        exact ((ha i j _ (slice_ball hr hz)).comp (f := atTime 0)
          (spatialLift.analyticAt z |>.add analyticAt_const)).contDiffAt
    have hpos : ∀ᶠ w in 𝓝 (atTime 0 z), ((g ∘ atParameter θ) w).PosDef := by rwa [hzy]
    have han i j := ha i j _ (slice_ball hr hz)
    have hc₁ := scalar_constraint_eq_gaussian hpos (fun a b => (han a b).contDiffAt) lam
    dsimp only at hc₁
    rw [hcs,hzy] at hc₁
    refine ⟨(hamiltonian_eq_defect hpn (fun a b => (ha a b y hy).contDiffAt) lam).symm.trans
      hc₁.symm,fun i => ?_⟩
    have hc₂ := momentum_constraint_eq hpos han lam i
    rw [hcs,hzy] at hc₂
    exact hc₂.symm
  exact EinsteinConstraintPropagation.propagate_initial_constraints hr hp ha hT
    (fun y hy hy0 => (hzero y hy hy0).1) (fun y hy hy0 => (hzero y hy hy0).2) x hxb

private theorem spatial_jet_match {f g : Space (Spatial κ) → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (w : List (Physical κ)) (hw : none ∉ w)
    (he : ∀ z : List (Spatial κ), z.length = w.length →
      jet axis z (f ∘ atTime 0) 0 = jet axis z (g ∘ atTime 0) 0) :
    jet axis w f 0 = jet axis w g 0 := by
  have hmap : ∀ (w : List (Physical κ)), none ∉ w → (w.filterMap id).map some = w := by
    intro w hw
    induction w with
    | nil => rfl
    | cons a w ih =>
      have hwt : none ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
      cases a with
      | none => exact (hw (List.mem_cons_self ..)).elim
      | some a => simp [ih hwt]
  let t := w.filterMap id
  have ht : t.map some = w := hmap w hw
  have hl : t.length = w.length := by simpa only [List.length_map] using congrArg List.length ht
  have hslice (F : Space (Spatial κ) → ℝ) (hF : AnalyticAt ℝ F 0) :
      jet axis t (F ∘ atTime 0) 0 = jet axis (t.map some) F 0 := by
    rw [jet_map]
    have hj := jet_affine axis (axis ∘ some) spatialLift (0 • axis none)
      (fun i => by funext j; cases j <;> simp [spatialLift,axis,Pi.single_apply])
      t (x := (0 : Coords (Spatial κ))) (f := F) (by simpa using hF)
    change jet axis t (fun z => F (spatialLift z + 0 • axis none)) 0 = _
    simpa only [zero_smul,add_zero,map_zero] using hj
  rw [← ht, ← hslice f hf, ← hslice g hg]
  exact he t hl

set_option maxHeartbeats 1800000 in
/-- Solve the Gaussian trial problem using one correction for every finite
order of jet matching. -/
theorem realize_gaussian_trial_matching (g : JointOf (Spatial κ) p → Coeff κ) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 0, (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) :
    ∃ (r : ℝ) (h : JointOf (Spatial κ) p → Coeff κ), 0 < r ∧
      (∀ y ∈ Metric.ball 0 r, (h y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => h z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (h ∘ atParameter θ) x lam = 0) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ m : ℕ,
        (∀ i j, EqJet m 0 (fun y => defect (g ∘ atParameter θ) y lam i j) (fun _ => 0)) →
        ∀ i j, EqJet (m+2) 0 (fun y => gaussian (h ∘ atParameter θ) y i j)
          (fun y => gaussian (g ∘ atParameter θ) y i j) := by
  let G := g ∘ initialEmbedding
  let L := jointSecondForm g ∘ initialEmbedding
  have hEmb : AnalyticAt ℝ (initialEmbedding : Initial κ p → Ambient κ p) 0 :=
    (initialEmbedding (κ := κ) (p := p)).analyticAt _
  have hB : Tendsto (initialEmbedding : Initial κ p → Ambient κ p) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using hEmb.continuousAt.tendsto
  have gG0 : G 0 = 1 := by simpa only [G, Function.comp_apply, map_zero] using gI
  have gGa i j : AnalyticAt ℝ (fun y => G y i j) 0 :=
    AnalyticAt.comp (f := initialEmbedding) (g := fun y => g y i j)
      (by rw [map_zero]; exact ga i j) hEmb
  have gLa i j : AnalyticAt ℝ (fun y => L y i j) 0 :=
    AnalyticAt.comp (f := initialEmbedding) (g := fun y => jointSecondForm g y i j)
      (by
        rw [map_zero]
        exact (analytic_d (ga i j) (axis none)).div analyticAt_const
          (by norm_num : (2 : ℝ) ≠ 0)) hEmb
  have hGp : ∀ᶠ y in 𝓝 (0 : Initial κ p), (G y).IsHermitian :=
    (hB.eventually gp).mono fun _ hy => hy.1
  have hLs : ∀ᶠ y in 𝓝 (0 : Initial κ p), (L y).IsHermitian := by
    filter_upwards [hB.eventually gp.eventually_nhds] with y hy
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,L,Function.comp_apply,jointSecondForm]
    rw [(D_congr none (hy.mono fun _ hb => by
      simpa using congrFun (congrFun hb.1 i) j)).self_of_nhds]
  obtain ⟨s,H,K,hs,hI,hData,hCon,hMatch⟩ :=
    EinsteinHigherTrialMatching.correct_trial_data_all G L lam gGa gLa hGp hLs gG0
  obtain ⟨t,h,ht,hts,hReg,hEin,hInit⟩ := evolve_corrected_data H K lam hs hI hData hCon
  have gA : ∀ᶠ x in 𝓝 (0 : Ambient κ p), ∀ i j, AnalyticAt ℝ (fun y => g y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ga i j).eventually_analyticAt
  obtain ⟨d,hd,hdB⟩ := Metric.eventually_nhds_iff_ball.mp (gp.and gA)
  let r := min t d
  have hr : 0 < r := lt_min ht hd
  have hrt : r ≤ t := min_le_left _ _
  have hrd : r ≤ d := min_le_right _ _
  refine ⟨r,h,hr,fun x hx => hReg x (Metric.ball_subset_ball hrt hx),
    fun θ x hx => hEin θ x (Metric.ball_subset_ball hrt hx),?_⟩
  intro θ hθ m hv
  let hθ' := h ∘ atParameter θ
  let gθ' := g ∘ atParameter θ
  have hθt := Metric.ball_subset_ball hrt hθ
  have hPt y (hy : y ∈ Metric.ball (0 : Space (Spatial κ)) r) :=
    (atParameter_mem_ball_finite ht).2 ⟨Metric.ball_subset_ball hrt hy,hθt⟩
  have hPd y (hy : y ∈ Metric.ball (0 : Space (Spatial κ)) r) :=
    (atParameter_mem_ball_finite hd).2 ⟨Metric.ball_subset_ball hrd hy,Metric.ball_subset_ball hrd hθ⟩
  have hN : ∀ᶠ y in 𝓝 (0 : Space (Spatial κ)), y ∈ Metric.ball 0 r := Metric.ball_mem_nhds _ hr
  have hP := hN.mono fun y hy => (hReg _ (hPt y hy)).1
  have hA : ∀ᶠ y in 𝓝 (0 : Space (Spatial κ)), ∀ i j, AnalyticAt ℝ (fun z => hθ' z i j) y :=
    hN.mono fun y hy i j => ((hReg _ (hPt y hy)).2 i j).comp (f := atParameter θ) (atParameter_analytic θ y)
  have gP := hN.mono fun y hy => (hdB _ (hPd y hy)).1
  have gA' : ∀ᶠ y in 𝓝 (0 : Space (Spatial κ)), ∀ i j, AnalyticAt ℝ (fun z => gθ' z i j) y :=
    hN.mono fun y hy i j => ((hdB _ (hPd y hy)).2 i j).comp (f := atParameter θ) (atParameter_analytic θ y)
  have hG : slice gθ' 0 =ᶠ[𝓝 (0 : Coords (Spatial κ))]
      G ∘ EinsteinHigherConstraintCauchy.atParameter θ :=
    .of_forall fun z => (congrArg g (embedding_parameter θ z)).symm
  have hL : secondForm gθ' ∘ atTime 0 =ᶠ[𝓝 (0 : Coords (Spatial κ))]
      L ∘ EinsteinHigherConstraintCauchy.atParameter θ := by
    filter_upwards [(Metric.ball_mem_nhds (0 : Coords (Spatial κ)) hr)] with z hz
    rw [Function.comp_apply,secondForm_slice θ (atTime 0 z)
      (fun i j => ((hdB _ (hPd _ (slice_ball hr hz))).2 i j).differentiableAt)]
    exact (congrArg (jointSecondForm g) (embedding_parameter θ z)).symm
  have hres (w : List (Spatial κ)) (hw : w.length ≤ m) :
      jet axis w (fun z => spatialConstraints (G ∘ EinsteinHigherConstraintCauchy.atParameter θ)
        (L ∘ EinsteinHigherConstraintCauchy.atParameter θ) z lam) 0 = 0 := by
    have hc : (fun z => spatialConstraints (slice gθ' 0) (secondForm gθ' ∘ atTime 0) z lam)
        =ᶠ[𝓝 0] (fun z => spatialConstraints (G ∘ EinsteinHigherConstraintCauchy.atParameter θ)
          (L ∘ EinsteinHigherConstraintCauchy.atParameter θ) z lam) := by
      filter_upwards [hG.eventually_nhds, hL.eventually_nhds,
        Metric.ball_mem_nhds (0 : Coords (Spatial κ)) hr] with z hz hz' hzr
      refine spatial_constraints_congr lam hz hz' ?_ ?_
      · have hNz : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hzr
        exact hNz.mono fun w hw => (hdB _ (hPd _ (slice_ball hr hw))).1
      · intro i j
        exact (((hdB _ (hPd _ (slice_ball hr hzr))).2 i j).comp (f := atParameter θ ∘ atTime 0)
          ((atParameter_analytic θ (atTime 0 z)).comp
            (spatialLift.analyticAt z |>.add analyticAt_const))).contDiffAt
    rw [← (congr_jet axis w hc).self_of_nhds]
    exact initial_constraint_jets_zero gP gA'.self_of_nhds hv w hw
  have hIC := hInit θ hθt 0 (Metric.mem_ball_self ht)
  have hM := hMatch θ (Metric.ball_subset_ball hts hθt) m hres
  have hMI w (hw : none ∉ w) (hLen : w.length ≤ m+2) (i j : Spatial κ) :
      jet axis w (fun y => hθ' y i j) 0 = jet axis w (fun y => gθ' y i j) 0 := by
    apply spatial_jet_match (hA.self_of_nhds i j) (gA'.self_of_nhds i j) w hw
    intro z hz
    have hl := (congr_jet axis z (hIC.1.mono fun _ hh => congrFun (congrFun hh i) j)).self_of_nhds
    have hrj := (congr_jet axis z (hG.mono fun _ hh => congrFun (congrFun hh i) j)).self_of_nhds
    exact hl.trans ((hM.1 z (hz.trans_le hLen) i j).trans hrj.symm)
  have hKI w (hw : none ∉ w) (hLen : w.length ≤ m+1) (i j : Spatial κ) :
      jet axis w (fun y => secondForm hθ' y i j) 0 = jet axis w (fun y => secondForm gθ' y i j) 0 := by
    have hK (f : Space (Spatial κ) → Coeff κ) (hf : AnalyticAt ℝ (fun y => f y i j) 0) :
        AnalyticAt ℝ (fun y => secondForm f y i j) 0 :=
      (analytic_d hf (axis none)).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
    apply spatial_jet_match (hK _ (hA.self_of_nhds i j)) (hK _ (gA'.self_of_nhds i j)) w hw
    intro z hz
    have hl := (congr_jet axis z (hIC.2.mono fun _ hh => congrFun (congrFun hh i) j)).self_of_nhds
    have hrj := (congr_jet axis z (hL.mono fun _ hh => congrFun (congrFun hh i) j)).self_of_nhds
    exact hl.trans ((hM.2 z (hz.trans_le hLen) i j).trans hrj.symm)
  exact fun i j w hw => EinsteinGaussianMatching.gaussian_jet_matching (lam := lam) m hP gP hA gA'
    (hN.mono fun y hy a b => congrFun (congrFun (hEin θ y (hPt y hy)) (some a)) (some b))
    hMI hKI (fun w hw i j => (hv (some i) (some j) w hw).trans (jet_zero axis w 0)) w hw i j

/-- When the central trial metric is Einstein, the same Gaussian
realization recovers that metric on a neighborhood. The vanishing
defect supplies compatibility at every order at the central parameter. -/
theorem realize_gaussian_trial (g : JointOf (Spatial κ) p → Coeff κ) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 0, (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : ∀ᶠ y in 𝓝 (0 : Space (Spatial κ)), defect (g ∘ atParameter 0) y lam = 0) :
    ∃ r > 0, ∃ h : JointOf (Spatial κ) p → Coeff κ,
      (∀ y ∈ Metric.ball 0 r, (h y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => h z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (h ∘ atParameter θ) x lam = 0) ∧
      EqOn (gaussian (h ∘ atParameter 0)) (gaussian (g ∘ atParameter 0)) (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ m : ℕ,
        (∀ i j, EqJet m 0 (fun y => defect (g ∘ atParameter θ) y lam i j) (fun _ => 0)) →
        ∀ i j, EqJet (m+2) 0 (fun y => gaussian (h ∘ atParameter θ) y i j)
          (fun y => gaussian (g ∘ atParameter θ) y i j) := by
  obtain ⟨s,h,hs,hReg,hEin,hMatch⟩ := realize_gaussian_trial_matching g lam gI gp ga
  have hθ : (0 : Coords (Fin p)) ∈ Metric.ball 0 s := Metric.mem_ball_self hs
  have hAt : atParameter (0 : Coords (Fin p)) (0 : Space (Spatial κ)) = 0 := by
    funext a
    rcases a with _ | (i | j) <;> simp [atParameter,spatialInclude]
  have hc (i j : Physical κ) :
      (fun y => gaussian (h ∘ atParameter 0) y i j) =ᶠ[𝓝 0]
        (fun y => gaussian (g ∘ atParameter 0) y i j) := by
    have hf (i j : Spatial κ) : AnalyticAt ℝ (fun y => h y i j) 0 :=
      (hReg 0 (Metric.mem_ball_self hs)).2 i j
    apply AnalyticCurvatureJets.germ_eq_of_all_jets
    · cases i <;> cases j <;> first | exact analyticAt_const |
        exact (hf _ _).comp_of_eq' (atParameter_analytic 0 0) hAt
    · cases i <;> cases j <;> first | exact analyticAt_const |
        exact (ga _ _).comp_of_eq' (atParameter_analytic 0 0) hAt
    · intro w
      exact hMatch 0 hθ w.length
        (fun a b z _ => (congr_jet axis z (gcentral.mono
          fun _ hy => congrFun (congrFun hy a) b)).self_of_nhds)
        i j w (by omega)
  have heq : gaussian (h ∘ atParameter 0) =ᶠ[𝓝 (0 : Space (Spatial κ))]
      gaussian (g ∘ atParameter 0) :=
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hc i j).mono
      fun _ hy => funext fun i => funext fun j => hy i j
  obtain ⟨t,ht,htB⟩ := Metric.eventually_nhds_iff_ball.mp heq
  refine ⟨min s t,lt_min hs ht,h,fun y hy => hReg y (Metric.ball_subset_ball (min_le_left _ _) hy),
    fun θ x hx => hEin θ x (Metric.ball_subset_ball (min_le_left _ _) hx),
    fun y hy => htB y (Metric.ball_subset_ball (min_le_right _ _) hy),
    fun θ hθ => hMatch θ (Metric.ball_subset_ball (min_le_left _ _) hθ)⟩

/-- A first-order compatible trial metric determines curvature and its
first covariant derivative in the Gaussian chart. -/
theorem realize_gaussian_trial_one_jet (g : JointOf (Spatial κ) p → Coeff κ) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 0, (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) :
    ∃ (r : ℝ) (h : JointOf (Spatial κ) p → Coeff κ), 0 < r ∧
      (∀ y ∈ Metric.ball 0 r, (h y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => h z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (h ∘ atParameter θ) x lam = 0) ∧
      ∀ θ ∈ Metric.ball 0 r,
        (∀ i j, EqJet 1 0 (fun y => defect (g ∘ atParameter θ) y lam i j) (fun _ => 0)) →
        let H := gaussian (h ∘ atParameter θ)
        let G := gaussian (g ∘ atParameter θ)
        (∀ i j, EqJet 3 0 (fun y => H y i j) (fun y => G y i j)) ∧
        (∀ i j, curvature (connection H) i j 0 = curvature (connection G) i j 0) ∧
        (∀ m i j, covCurvature (connection H) m i j 0 = covCurvature (connection G) m i j 0) := by
  obtain ⟨s,h,hs,hReg,hEin,hMatch⟩ := realize_gaussian_trial_matching g lam gI gp ga
  have gA : ∀ᶠ x in 𝓝 (0 : Ambient κ p), ∀ i j, AnalyticAt ℝ (fun y => g y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ga i j).eventually_analyticAt
  obtain ⟨d,hd,hD⟩ := Metric.eventually_nhds_iff_ball.mp (gp.and gA)
  let r := min s d
  refine ⟨r,h,lt_min hs hd,fun x hx => hReg x (Metric.ball_subset_ball (min_le_left _ _) hx),
    fun θ x hx => hEin θ x (Metric.ball_subset_ball (min_le_left _ _) hx),?_⟩
  intro θ hθ hdef
  have hθs := Metric.ball_subset_ball (min_le_left _ _) hθ
  have hθd := Metric.ball_subset_ball (min_le_right _ _) hθ
  have hf := hReg _ ((atParameter_mem_ball_finite (ι := Spatial κ) hs).2
    ⟨Metric.mem_ball_self hs,hθs⟩)
  have hg := hD _ ((atParameter_mem_ball_finite (ι := Spatial κ) hd).2
    ⟨Metric.mem_ball_self hd,hθd⟩)
  have hj := hMatch θ hθs 1 hdef
  exact ⟨hj,AnalyticCurvatureJets.curvature_one_jet
    (block_posDef _ hf.1) (block_posDef _ hg.1)
    (fun i j => by
      cases i <;> cases j <;> first | exact analyticAt_const |
        exact (hf.2 _ _).comp (f := atParameter θ) (atParameter_analytic θ 0))
    (fun i j => by
      cases i <;> cases j <;> first | exact analyticAt_const |
        exact (hg.2 _ _).comp (f := atParameter θ) (atParameter_analytic θ 0)) hj⟩

/-- In ambient dimension five the evolved Einstein metric realizes the
trial curvature tensor and its first covariant derivative. -/
theorem realize_gaussian_trial_one_jet_five (g : JointOf (Spatial (Fin 2)) p → Coeff (Fin 2)) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 0, (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) :
    ∃ (r : ℝ) (h : JointOf (Spatial (Fin 2)) p → Coeff (Fin 2)), 0 < r ∧
      (∀ y ∈ Metric.ball 0 r, (h y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => h z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (h ∘ atParameter θ) x lam = 0) ∧
      ∀ θ ∈ Metric.ball 0 r,
        (∀ i j, EqJet 1 0 (fun y => defect (g ∘ atParameter θ) y lam i j) (fun _ => 0)) →
        let H := gaussian (h ∘ atParameter θ)
        let G := gaussian (g ∘ atParameter θ)
        (∀ i j, EqJet 3 0 (fun y => H y i j) (fun y => G y i j)) ∧
        (∀ i j, curvature (connection H) i j 0 = curvature (connection G) i j 0) ∧
        (∀ m i j, covCurvature (connection H) m i j 0 = covCurvature (connection G) m i j 0) :=
  realize_gaussian_trial_one_jet g lam gI gp ga

end KKM.EinsteinHigherTrialEvolution

#print axioms KKM.EinsteinHigherTrialEvolution.realize_gaussian_trial_one_jet
#print axioms KKM.EinsteinHigherTrialEvolution.realize_gaussian_trial_one_jet_five
