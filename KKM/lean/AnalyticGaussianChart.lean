import EinsteinGaussianMatching
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Analytic normal-geodesic coordinates for a family of metrics in an
analytic coordinate neighborhood of a fixed hypersurface. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.AnalyticGaussianChart

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart
open EinsteinGaussianEvolution (Spatial JointOf TangentOf boundaryCoordinates firstOrder_initial)
open EinsteinGaussianEquations (Space)
open AnalyticDirectionalJets (d analytic_d)

abbrev Physical := Option Spatial
abbrev MetricFamilyOf (ι : Type) (p : ℕ) := JointOf ι p → Mat (Option ι)
abbrev IndexOf (ι : Type) (p : ℕ) := Option (TangentOf ι p)
abbrev MetricFamily := MetricFamilyOf Spatial
abbrev Index := IndexOf Spatial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def lift (i : (Option ι)) : (IndexOf ι p) := i.map Sum.inl

noncomputable def physical (p : ℕ) : (JointOf ι p) →L[ℝ] Space ι :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (lift i)

private noncomputable def initialPoint (p : ℕ) : Coords ((TangentOf ι p)) →L[ℝ] (JointOf ι p) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | none => 0
    | some k => ContinuousLinearMap.proj k

omit [Fintype ι] in
theorem physical_axis (i : (Option ι)) : physical p (axis (lift i)) = axis i := by
  ext j
  cases i <;> cases j <;> simp [physical, lift, axis, Pi.single_apply]

/-- The directional derivative of the parameter-frozen metric in a
physical direction is the corresponding derivative of the family. -/
private theorem partial_atParameter {g : (MetricFamilyOf ι p)} {θ : Coords (Fin p)}
    {x : Space ι} (i j k : (Option ι))
    (ha : DifferentiableAt ℝ (fun y => g y j k) (EinsteinGaussianEvolution.atParameter θ x)) :
    metricPartial (g ∘ EinsteinGaussianEvolution.atParameter θ) i j k x =
      D (lift i) (fun y => g y j k) (EinsteinGaussianEvolution.atParameter θ x) := by
  have h := EinsteinGaussianEvolution.slice_partial (a := i) (θ := θ) (x := x) ha
  exact h

noncomputable def familySymbol {p : ℕ} (g : (MetricFamilyOf ι p))
    (k i j : (Option ι)) (y : (JointOf ι p)) : ℝ :=
  (∑ l, (g y)⁻¹ k l * (D (lift i) (fun z => g z j l) y +
    D (lift j) (fun z => g z i l) y - D (lift l) (fun z => g z i j) y)) / 2

private theorem familySymbol_analytic {g : (MetricFamilyOf ι p)} {y : (JointOf ι p)}
    (hp : (g y).PosDef) (ha : ∀ i j, AnalyticAt ℝ (fun z => g z i j) y) (k i j : (Option ι)) :
    AnalyticAt ℝ (familySymbol g k i j) y := by
  unfold familySymbol
  apply AnalyticAt.div _ analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
  apply Finset.analyticAt_sum
  intro l _
  exact (EinsteinConstraintNormalForm.analytic_inverse_entry ha (ne_of_gt hp.det_pos) k l).mul
    (((analytic_d (ha j l) (axis (lift i))).add
      (analytic_d (ha i l) (axis (lift j)))).sub (analytic_d (ha i j) (axis (lift l))))

theorem familySymbol_atParameter {g : (MetricFamilyOf ι p)} {θ : Coords (Fin p)}
    {x : Space ι} (ha : ∀ i j, DifferentiableAt ℝ (fun y => g y i j)
      (EinsteinGaussianEvolution.atParameter θ x)) (k i j : (Option ι)) :
    familySymbol g k i j (EinsteinGaussianEvolution.atParameter θ x) =
      christoffelEntry (g ∘ EinsteinGaussianEvolution.atParameter θ) k i j x := by
  unfold familySymbol christoffelEntry
  simp_rw [partial_atParameter _ _ _ (ha _ _)]
  rfl

private theorem analytic_root_near_one :
    ∃ s : ℝ → ℝ, AnalyticAt ℝ s 1 ∧ s 1 = 1 ∧ ∀ᶠ x in 𝓝 (1 : ℝ), s x ^ 2 = x := by
  let f (x : ℝ) := x + x^2 / 4
  have hf : AnalyticAt ℝ f 0 := analyticAt_id.add
    ((analyticAt_id.pow 2).div analyticAt_const (by norm_num))
  have hfd : HasDerivAt f 1 0 := by
    convert (hasDerivAt_id (0 : ℝ)).add (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 4) using 1
    norm_num
  have hD : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    convert hfd.hasFDerivAt using 1
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  have hs : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    rw [← hD.fderiv]
    exact (hf.contDiffAt (n := (1 : WithTop ℕ∞))).hasStrictFDerivAt le_rfl
  let e := hs.toPartialHomeomorph f
  have hs0 : (0 : ℝ) ∈ e.source := hs.mem_toPartialHomeomorph_source
  have ht0 : (0 : ℝ) ∈ e.target := by simpa [e, f] using hs.image_mem_toPartialHomeomorph_target
  have hinv : AnalyticAt ℝ e.symm 0 := by
    have hd : fderiv ℝ e 0 = ((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ) := hD.fderiv
    have ha := e.analyticAt_symm' hs0 (show AnalyticAt ℝ e 0 from hf) hd
    simpa [e, f] using ha
  let s (x : ℝ) := 1 + e.symm (x - 1) / 2
  have hE : e.symm 0 = 0 := by
    have h := e.left_inv hs0
    change e.symm (f 0) = 0 at h
    simpa [f] using h
  refine ⟨s, ?_, by simp [s, hE], ?_⟩
  · have hd : AnalyticAt ℝ (fun x : ℝ => x - 1) 1 := analyticAt_id.sub analyticAt_const
    have h := hinv.comp_of_eq (f := fun x : ℝ => x - 1) hd (by norm_num)
    exact analyticAt_const.add (h.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0))
  · have hmem : ∀ᶠ x in 𝓝 (1 : ℝ), x - 1 ∈ e.target :=
      ((continuous_id.sub continuous_const).continuousAt.tendsto).eventually
        (show e.target ∈ 𝓝 (1 - 1 : ℝ) from by rw [sub_self]; exact e.open_target.mem_nhds ht0)
    filter_upwards [hmem] with x hx
    have h := e.right_inv hx
    change f (e.symm (x - 1)) = x - 1 at h
    unfold s f at *
    nlinarith only [h]



noncomputable def pair (A : Mat (Option ι)) (u v : Space ι) : ℝ :=
  u ⬝ᵥ (A *ᵥ v)

/-- The inward unit normal to the coordinate hypersurface is analytic in
the spatial variables and in the parameters. -/
theorem analytic_unit_normal {g : (MetricFamilyOf ι p)} (hg : g 0 = 1)
    (hp : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), (g y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun z => g z i j) 0) :
    ∃ n : Coords ((TangentOf ι p)) → Space ι, AnalyticAt ℝ n 0 ∧ n 0 = axis none ∧
      (∀ z, g (initialPoint p z) = 1 → n z = axis none) ∧
      ∀ᶠ z in 𝓝 (0 : Coords ((TangentOf ι p))),
        pair (g (initialPoint p z)) (n z) (n z) = 1 ∧
          ∀ a : ι, pair (g (initialPoint p z)) (axis (some a)) (n z) = 0 := by
  obtain ⟨s, hsa, hs1, hs⟩ := analytic_root_near_one
  let A := g ∘ initialPoint p
  have hA : A 0 = 1 := by simp [A, hg]
  have hAa (i j : (Option ι)) : AnalyticAt ℝ (fun y => A y i j) 0 :=
    (ha i j).comp_of_eq' ((initialPoint (ι := ι) p).analyticAt (0 : Coords (TangentOf ι p))) (map_zero _)
  have hI (i j : (Option ι)) : AnalyticAt ℝ (fun y => (A y)⁻¹ i j) 0 :=
    EinsteinConstraintNormalForm.analytic_inverse_entry hAa (by simp [hA]) i j
  let a (z : Coords ((TangentOf ι p))) := (A z)⁻¹ none none
  have ha0 : a 0 = 1 := by simp [a, hA]
  have hsn : AnalyticAt ℝ (s ∘ a) 0 := hsa.comp_of_eq' (hI none none) ha0
  let n (z : Coords ((TangentOf ι p))) (i : (Option ι)) := (s (a z))⁻¹ * (A z)⁻¹ i none
  have hn : AnalyticAt ℝ n 0 := by
    apply AnalyticAt.pi
    intro i
    exact (hsn.inv (by simp [ha0, hs1])).mul (hI i none)
  have hn0 : n 0 = axis none := by ext i; simp [n, ha0, hs1, hA, axis, Matrix.one_apply, Pi.single_apply]
  have hid (z) (hz : A z = 1) : n z = axis none := by
    have ha1 : a z = 1 := by simp [a, hz]
    ext i
    simp [n, ha1, hs1, hz, axis, Matrix.one_apply, Pi.single_apply]
  refine ⟨n, hn, hn0, hid, ?_⟩
  have ht : Tendsto (initialPoint (ι := ι) p) (𝓝 0) (𝓝 0) := by
    have hc := ((initialPoint p).continuous.continuousAt (x := (0 : Coords ((TangentOf ι p))))).tendsto
    rwa [map_zero] at hc
  have hpn : ∀ᶠ z in 𝓝 (0 : Coords ((TangentOf ι p))), (A z).PosDef := ht.eventually hp
  have hta : Tendsto a (𝓝 0) (𝓝 1) := by
    rw [← ha0]
    exact (hI none none).continuousAt.tendsto
  have hsqr := hta.eventually hs
  have hne : ∀ᶠ z in 𝓝 0, s (a z) ≠ 0 :=
    hsn.continuousAt.eventually_ne (by simp [ha0, hs1])
  filter_upwards [hpn, hsqr, hne] with z hz hsz hnz
  have hvec : n z = (s (a z))⁻¹ • ((A z)⁻¹ *ᵥ axis none) := by
    ext i
    simp [n, Matrix.mulVec, dotProduct, axis, Pi.single_apply, mul_ite]
  have he : A z *ᵥ n z = (s (a z))⁻¹ • axis none := by
    rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hz.det_pos)), Matrix.one_mulVec]
  change pair (A z) (n z) (n z) = 1 ∧ ∀ i : ι, pair (A z) (axis (some i)) (n z) = 0
  constructor
  · simp only [pair, he, dotProduct, axis, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single (none : (Option ι))]
    · simp only [ite_true, mul_one, n]
      change (s (a z))⁻¹ * a z * (s (a z))⁻¹ = 1
      conv_lhs =>
        arg 1
        arg 2
        rw [← hsz]
      field_simp
      ring
    · intro b _ hb
      simp [hb]
    · simp
  · intro i
    simp [pair, he, dotProduct, axis, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

private abbrev FlowStateOf (ι : Type) (p : ℕ) := Coords (Bool × (IndexOf ι p))

private noncomputable def flowProj (p : ℕ) (b : Bool) : (FlowStateOf ι p) →L[ℝ] (JointOf ι p) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (b,i)

def extendNormal (v : Space ι) : (JointOf ι p)
  | none => v none
  | some (.inl i) => v (some i)
  | some (.inr _) => 0

noncomputable def acceleration (g : (MetricFamilyOf ι p)) (q v : (JointOf ι p)) : (JointOf ι p) :=
  extendNormal (fun k => -(∑ i, ∑ j, familySymbol g k i j q * v (lift i) * v (lift j)))

private noncomputable def flowRHS (g : (MetricFamilyOf ι p)) (z : (FlowStateOf ι p)) : (FlowStateOf ι p)
  | (false, i) => z (true,i)
  | (true, i) => acceleration g (flowProj p false z) (flowProj p true z) i

private theorem flowRHS_analytic {g : (MetricFamilyOf ι p)} {z : (FlowStateOf ι p)}
    (hp : (g (flowProj p false z)).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (flowProj p false z)) :
    AnalyticAt ℝ (flowRHS g) z := by
  have hacc (k : (Option ι)) :
      AnalyticAt ℝ (fun y : (FlowStateOf ι p) =>
        -(∑ i, ∑ j, familySymbol g k i j (flowProj p false y) * y (true,lift i) * y (true,lift j))) z := by
    apply AnalyticAt.neg
    refine Finset.analyticAt_sum _ fun i _ => Finset.analyticAt_sum _ fun j _ => ?_
    exact (((familySymbol_analytic hp ha k i j).comp ((flowProj p false).analyticAt z)).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool × (IndexOf ι p) => ℝ) (true,lift i)).analyticAt z)).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool × (IndexOf ι p) => ℝ) (true,lift j)).analyticAt z)
  apply AnalyticAt.pi
  rintro ⟨b,i⟩
  cases b with
  | false => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool × (IndexOf ι p) => ℝ) (true,i)).analyticAt z
  | true =>
    rcases i with _ | (i | i)
    · exact hacc none
    · exact hacc (some i)
    · exact analyticAt_const

/-- Solve the analytic geodesic initial value problem in the physical
variables while giving each parameter coordinate zero acceleration. -/
private theorem analytic_normal_flow {g : (MetricFamilyOf ι p)} (hg : (g 0).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    {n : Coords ((TangentOf ι p)) → Space ι} (hn : AnalyticAt ℝ n 0) :
    ∃ (q v : (JointOf ι p) → (JointOf ι p)), AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ v 0 ∧
      (∀ y : (JointOf ι p), y none = 0 →
        q y = y ∧ v y = extendNormal (n (boundaryCoordinates y))) ∧
      ∀ᶠ y in 𝓝 (0 : (JointOf ι p)),
        fderiv ℝ q y (axis none) = v y ∧
        fderiv ℝ v y (axis none) = acceleration g (q y) (v y) := by
  let u₀ (y : Coords ((TangentOf ι p))) : (FlowStateOf ι p)
    | (false,i) => initialPoint p y i
    | (true,i) => extendNormal (n y) i
  have hIa (a : (Option ι)) : AnalyticAt ℝ (fun y => n y a) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Option ι) => ℝ) a).analyticAt _).comp hn
  have h0 : AnalyticAt ℝ u₀ 0 := by
    apply AnalyticAt.pi
    rintro ⟨b,i⟩
    cases b with
    | false => exact (((ContinuousLinearMap.proj (R := ℝ) i)).comp (initialPoint p)).analyticAt _
    | true =>
      rcases i with _ | (i | i)
      · exact hIa none
      · exact hIa (some i)
      · exact analyticAt_const
  have hzero : flowProj p false (u₀ 0) = 0 := by ext i; simp [u₀, flowProj]
  let select : Fin 0 → (TangentOf ι p) := Fin.elim0
  let F (a : (FlowStateOf ι p) × (Fin 0 → (FlowStateOf ι p))) := flowRHS g a.1
  have hF : AnalyticAt ℝ F (u₀ 0, fun i => fderiv ℝ u₀ 0 (axis (select i))) := by
    apply AnalyticAt.comp (f := Prod.fst) (g := flowRHS g) _ analyticAt_fst
    exact flowRHS_analytic (by rw [hzero]; exact hg) (by rw [hzero]; exact ha)
  obtain ⟨U,hU,hi,he⟩ := firstOrder_initial select u₀ F h0 hF
  refine ⟨flowProj p false ∘ U, flowProj p true ∘ U, ((flowProj p false).analyticAt _).comp hU,
    ((flowProj p true).analyticAt _).comp hU, ?_, ?_⟩
  · intro y hy
    constructor
    · ext i
      rw [Function.comp_apply, hi y hy]
      cases i
      · exact hy.symm
      · rfl
    · rw [Function.comp_apply, hi y hy]
      rfl
  · filter_upwards [he, hU.eventually_analyticAt] with y hy hu
    have hD (b : Bool) : fderiv ℝ (flowProj p b ∘ U) y (axis none) =
        flowProj p b (fderiv ℝ U y (axis none)) := by
      rw [((flowProj p b).hasFDerivAt.comp y hu.differentiableAt.hasFDerivAt).fderiv]
      rfl
    rw [hD false, hD true, hy]
    exact ⟨rfl,rfl⟩


open EinsteinGaussianEvolution (timeLine timeLine_mem timeLine_none timeLine_some timeLine_self deriv_timeLine
  atParameter)

noncomputable def parameters (x : (JointOf ι p)) : Coords (Fin p) :=
  fun i => x (some (.inr i))

omit [Fintype ι] [DecidableEq ι] in
theorem atParameter_physical (x : (JointOf ι p)) : atParameter (parameters x) (physical p x) = x := by
  ext a
  rcases a with _ | (i | i) <;>
    simp [atParameter, EinsteinGaussianEvolution.spatialInclude, parameters, physical, lift]

omit [DecidableEq ι] in
private theorem initialPoint_boundary {x : (JointOf ι p)} (hx : x none = 0) :
    initialPoint p (boundaryCoordinates x) = x := by
  ext a
  cases a
  · exact hx.symm
  · rfl

theorem time_const {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℝ} (hr : 0 < r) {f : Space σ → ℝ}
    (ha : ∀ y ∈ Metric.ball 0 r, DifferentiableAt ℝ f y)
    (he : ∀ y ∈ Metric.ball 0 r, D none f y = 0) {x : Space σ}
    (hx : x ∈ Metric.ball 0 r) : f x = f (timeLine x 0) := by
  have ht0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have htx : x none ∈ Ioo (-r) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hx none)
  have hline (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (fun s => f (timeLine x s)) 0 t := by
    have h := timeLine_mem hr hx ht
    simpa only [he _ h] using deriv_timeLine x t (ha _ h)
  simpa only [timeLine_self] using
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => (hline t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hline t ht).deriv) htx ht0

omit [DecidableEq ι] in
private theorem analytic_projection (a : (IndexOf ι p)) {q : (JointOf ι p) → (JointOf ι p)} {x : (JointOf ι p)}
    (ha : AnalyticAt ℝ q x) : AnalyticAt ℝ (fun y => q y a) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (IndexOf ι p) => ℝ) a).analyticAt _).comp ha

private theorem projection_partial (a b : (IndexOf ι p)) {q : (JointOf ι p) → (JointOf ι p)} {x : (JointOf ι p)}
    (ha : DifferentiableAt ℝ q x) : D a (fun y => q y b) x = fderiv ℝ q x (axis a) b := by
  let L : (JointOf ι p) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
  change fderiv ℝ (L ∘ q) x (axis a) = _
  rw [(L.hasFDerivAt.comp x ha.hasFDerivAt).fderiv]
  rfl

private theorem flow_freezes_parameters {r : ℝ} (hr : 0 < r) {g : (MetricFamilyOf ι p)}
    {q v : (JointOf ι p) → (JointOf ι p)} {n : Coords ((TangentOf ι p)) → Space ι}
    (hq : AnalyticOnNhd ℝ q (Metric.ball 0 r)) (hv : AnalyticOnNhd ℝ v (Metric.ball 0 r))
    (hi : ∀ y : (JointOf ι p), y none = 0 →
      q y = y ∧ v y = extendNormal (n (boundaryCoordinates y)))
    (he : ∀ y ∈ Metric.ball 0 r, fderiv ℝ q y (axis none) = v y ∧
      fderiv ℝ v y (axis none) = acceleration g (q y) (v y)) :
    ∀ x ∈ Metric.ball 0 r, parameters (q x) = parameters x := by
  have hz (a : Fin p) (x : (JointOf ι p)) (hx : x ∈ Metric.ball 0 r) : v x (some (.inr a)) = 0 := by
    rw [time_const hr (f := fun y => v y (some (.inr a))) (fun y hy =>
      (analytic_projection _ (hv y hy)).differentiableAt) (fun y hy => by
      rw [projection_partial _ _ (hv y hy).differentiableAt, (he y hy).2]
      rfl) hx]
    rw [(hi (timeLine x 0) (timeLine_none _ _)).2]
    rfl
  intro x hx
  funext a
  change q x (some (.inr a)) = x (some (.inr a))
  rw [time_const hr (f := fun y => q y (some (.inr a))) (fun y hy =>
    (analytic_projection _ (hq y hy)).differentiableAt) (fun y hy => by
    rw [projection_partial _ _ (hq y hy).differentiableAt, (he y hy).1]
    exact hz a y hy) hx]
  rw [(hi (timeLine x 0) (timeLine_none _ _)).1]
  exact timeLine_some _ _ _

private theorem flow_derivative_zero {r : ℝ} (hr : 0 < r) {q v : (JointOf ι p) → (JointOf ι p)}
    {n : Coords ((TangentOf ι p)) → Space ι} (hn : n 0 = axis none)
    (ha : AnalyticOnNhd ℝ q (Metric.ball 0 r))
    (hi : ∀ y : (JointOf ι p), y none = 0 →
      q y = y ∧ v y = extendNormal (n (boundaryCoordinates y)))
    (he : fderiv ℝ q 0 (axis none) = v 0) :
    fderiv ℝ q 0 = ContinuousLinearMap.id ℝ ((JointOf ι p)) := by
  have h0 : (0 : (JointOf ι p)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have heq (a : (IndexOf ι p)) : fderiv ℝ q 0 (axis a) = axis a := by
    cases a with
    | none =>
      rw [he, (hi 0 rfl).2, map_zero, hn]
      ext a
      rcases a with _ | (i | i) <;> simp [extendNormal, axis, Pi.single_apply]
    | some a =>
      have h := AnalyticCauchyMatching.derivative_on_slice (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : (IndexOf ι p) => ℝ) none) (axis (some a))
        (by simp [axis, Pi.single_apply]) Metric.isOpen_ball ha (fun _ _ => analyticAt_id)
        (fun y _ hy => (hi y hy).1) 0 h0 rfl
      simpa [d] using h
  ext1 z
  have hz : (∑ a, z a • axis a) = z := by
    ext a
    simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [← hz, map_sum]
  simp only [map_smul, heq, hz, ContinuousLinearMap.id_apply]

/-- Normal geodesic coordinates on a common neighborhood of the physical
and parameter variables. The chart fixes the initial hypersurface and
each parameter. Its derivative at the marked reference point is the
identity, and the local inverse is analytic there. -/
theorem exists_analytic_normal_chart {g : (MetricFamilyOf ι p)} (hg : g 0 = 1)
    (hp : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), (g y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun z => g z i j) 0) :
    ∃ (e : PartialHomeomorph ((JointOf ι p)) ((JointOf ι p))) (v : (JointOf ι p) → (JointOf ι p))
      (n : Coords ((TangentOf ι p)) → Space ι) (r : ℝ),
      0 < r ∧ e 0 = 0 ∧ fderiv ℝ e 0 = ContinuousLinearMap.id ℝ ((JointOf ι p)) ∧
      AnalyticAt ℝ e.symm 0 ∧
      (∀ y ∈ Metric.ball 0 r, y ∈ e.source ∧ AnalyticAt ℝ e y ∧ AnalyticAt ℝ v y ∧
        parameters (e y) = parameters y ∧
        fderiv ℝ e y (axis none) = v y ∧
        fderiv ℝ v y (axis none) = acceleration g (e y) (v y)) ∧
      (∀ y ∈ Metric.ball 0 r, y none = 0 → e y = y ∧
        v y = extendNormal (n (boundaryCoordinates y)) ∧
        (g y = 1 → v y = axis none) ∧
        pair (g y) (n (boundaryCoordinates y)) (n (boundaryCoordinates y)) = 1 ∧
        ∀ i : ι, pair (g y) (axis (some i)) (n (boundaryCoordinates y)) = 0) := by
  obtain ⟨n,hn,hn0,hid,hunit⟩ := analytic_unit_normal hg hp ha
  obtain ⟨q,v,hq,hv,hi,he⟩ := analytic_normal_flow hp.self_of_nhds ha hn
  have hb : Tendsto (boundaryCoordinates (τ := (TangentOf ι p))) (𝓝 (0 : (JointOf ι p))) (𝓝 0) := by
    have hc := ((boundaryCoordinates (τ := (TangentOf ι p))).continuous.continuousAt
      (x := (0 : (JointOf ι p)))).tendsto
    rwa [map_zero] at hc
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hq.eventually_analyticAt.and (hv.eventually_analyticAt.and (he.and (hb.eventually hunit))))
  have hD := flow_derivative_zero hr hn0 (fun y hy => (hball y hy).1) hi he.self_of_nhds.1
  have hs : HasStrictFDerivAt q ((ContinuousLinearEquiv.refl ℝ ((JointOf ι p))) : (JointOf ι p) →L[ℝ] (JointOf ι p)) 0 := by
    change HasStrictFDerivAt q (ContinuousLinearMap.id ℝ ((JointOf ι p))) 0
    rw [← hD]
    exact (hq.contDiffAt (n := (1 : WithTop ℕ∞))).hasStrictFDerivAt le_rfl
  let e := hs.toPartialHomeomorph q
  have hsrc : (0 : (JointOf ι p)) ∈ e.source := hs.mem_toPartialHomeomorph_source
  have hq0 : q 0 = 0 := (hi 0 rfl).1
  have hinv : AnalyticAt ℝ e.symm 0 := by
    rw [← hq0]
    exact e.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℝ ((JointOf ι p))) hsrc hq hD
  obtain ⟨s,hs',hsub⟩ := Metric.eventually_nhds_iff_ball.mp
    (e.open_source.mem_nhds hsrc : e.source ∈ 𝓝 (0 : (JointOf ι p)))
  have hpar := flow_freezes_parameters hr (fun y hy => (hball y hy).1)
    (fun y hy => (hball y hy).2.1) hi (fun y hy => (hball y hy).2.2.1)
  refine ⟨e,v,n,min r s,lt_min hr hs',hq0,hD,hinv,?_,?_⟩
  · intro y hy
    have hyr := Metric.ball_subset_ball (min_le_left r s) hy
    have hys := Metric.ball_subset_ball (min_le_right r s) hy
    exact ⟨hsub y hys,(hball y hyr).1,(hball y hyr).2.1,hpar y hyr,(hball y hyr).2.2.1⟩
  · intro y hy ht
    have hyr := Metric.ball_subset_ball (min_le_left r s) hy
    have hu := (hball y hyr).2.2.2
    rw [initialPoint_boundary ht] at hu
    refine ⟨(hi y ht).1,(hi y ht).2,?_,hu⟩
    intro hey
    rw [(hi y ht).2, hid _ (by rwa [initialPoint_boundary ht])]
    ext a
    rcases a with _ | (i | i) <;> simp [extendNormal, axis, Pi.single_apply]

end KKM.AnalyticGaussianChart

#print axioms KKM.AnalyticGaussianChart.exists_analytic_normal_chart
