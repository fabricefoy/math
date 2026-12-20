import CauchyKowalevskiCoordinateSeries
import EinsteinConstraintCauchy
import EinsteinGaussianEquations

/-! Local analytic evolution of Gaussian initial data. Time is the `none`
coordinate. The Cauchy system differentiates only in the physical spatial
directions, with all other coordinates treated as passive parameters. -/

open Filter Set
open scoped BigOperators Topology Matrix

namespace KKM.EinsteinGaussianEvolution

open CoordinateMetricJet CoordinateRicci EinsteinGaussianEquations
open CauchyKowalevskiRecurrence

section CauchyData

variable {τ μ δ : Type*} [Fintype τ] [Fintype μ] [Fintype δ]
  [DecidableEq τ] [DecidableEq μ] [DecidableEq δ] [Nonempty μ]

private noncomputable def selectCoordinates {a b : Type*} [Fintype a] [Fintype b]
    (f : b → a) : Coords a →L[ℝ] Coords b :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (f i)

/-- Delete the time coordinate. -/
noncomputable def boundaryCoordinates : Coords (Option τ) →L[ℝ] Coords τ :=
  selectCoordinates some

private theorem boundary_timeAxis :
    boundaryCoordinates (axis (none : Option τ)) = 0 := by
  ext i
  simp [boundaryCoordinates, selectCoordinates, axis, Pi.single_apply]

private theorem boundary_spaceAxis (i : τ) :
    boundaryCoordinates (axis (some i)) = axis i := by
  ext j
  simp [boundaryCoordinates, selectCoordinates, axis, Pi.single_apply]

private noncomputable def boundaryLift : Coords τ →L[ℝ] Coords (Option τ) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | none => 0
    | some j => ContinuousLinearMap.proj j

omit [Fintype τ] [DecidableEq τ] in
private theorem boundaryLift_apply (y : Coords τ) (i : Option τ) :
    boundaryLift y i = i.elim 0 y := by
  cases i <;> rfl

omit [Fintype τ] in
private theorem boundaryLift_spaceAxis (i : τ) :
    boundaryLift (axis i) = axis (some i) := by
  ext j
  cases j <;> simp [boundaryLift_apply, axis, Pi.single_apply]

private theorem unit_axis {a : Type*} [Fintype a] [DecidableEq a] (i : a) :
    coordinateUnit i = axis i := by
  funext j
  simp [coordinateUnit, axis, Pi.single_apply]

omit [DecidableEq μ] [DecidableEq δ] in
/-- The centered theorem with analytic initial data and explicit coordinate
dependence of the right hand side. -/
theorem firstOrder_initial_with_coordinates (d : δ → τ) (u₀ : Coords τ → Coords μ)
    (G : Coords (Option τ) × Coords μ × (δ → Coords μ) → Coords μ)
    (h₀ : AnalyticAt ℝ u₀ 0)
    (hG : AnalyticAt ℝ G (0,u₀ 0, fun i => fderiv ℝ u₀ 0 (axis (d i)))) :
    ∃ U : Coords (Option τ) → Coords μ, AnalyticAt ℝ U 0 ∧
      (∀ x, x none = 0 → U x = u₀ (boundaryCoordinates x)) ∧
      ∀ᶠ x in 𝓝 (0 : Coords (Option τ)),
        fderiv ℝ U x (axis none) = G (x,U x, fun i => fderiv ℝ U x (axis (some (d i)))) := by
  let X : Coords (Arguments τ μ δ) →L[ℝ] Coords (Option τ) :=
    selectCoordinates Sum.inl
  let V : Coords (Arguments τ μ δ) →L[ℝ] Coords μ :=
    selectCoordinates (fun j => Sum.inr (Sum.inl j))
  let W (i : δ) : Coords (Arguments τ μ δ) →L[ℝ] Coords μ :=
    selectCoordinates (fun j => Sum.inr (Sum.inr (i,j)))
  let z (s : Coords (Arguments τ μ δ)) := boundaryCoordinates (X s)
  let J (y : Coords τ) (i : δ) := fderiv ℝ u₀ y (axis (d i))
  let L (s : Coords (Arguments τ μ δ)) :=
    (X s,u₀ (z s) + V s, fun i => J (z s) i + W i s)
  have hz : AnalyticAt ℝ z 0 := (boundaryCoordinates.comp X).analyticAt _
  have hz0 : z 0 = 0 := by simp [z]
  have hj (i : δ) : AnalyticAt ℝ (fun y => J y i) 0 :=
    ((ContinuousLinearMap.apply ℝ (Coords μ) (axis (d i))).analyticAt _).comp h₀.fderiv
  have hl : AnalyticAt ℝ L 0 :=
    (X.analyticAt 0).prod (((h₀.comp_of_eq' hz hz0).add (V.analyticAt 0)).prod
      (.pi fun i => ((hj i).comp_of_eq' hz hz0).add ((W i).analyticAt 0)))
  have hl0 : L 0 = (0,u₀ 0, J 0) := by simp [L, hz0]
  obtain ⟨Y, hY, hY0, hYeq⟩ :=
    centered_analytic_cauchy d (G ∘ L) (hG.comp_of_eq' hl hl0)
  let H (x : Coords (Option τ)) := u₀ (boundaryCoordinates x)
  let U (x : Coords (Option τ)) := H x + Y x
  have hHa : AnalyticAt ℝ H 0 := h₀.comp_of_eq'
    ((boundaryCoordinates (τ := τ)).analyticAt (0 : Coords (Option τ)))
    (map_zero _)
  refine ⟨U, hHa.add hY, fun x h => by simp [U, H, hY0 x h], ?_⟩
  have hNear : Tendsto (boundaryCoordinates : Coords (Option τ) → Coords τ) (𝓝 0) (𝓝 0) :=
    (boundaryCoordinates (τ := τ)).map_zero ▸
      (boundaryCoordinates (τ := τ)).continuous.continuousAt.tendsto
  filter_upwards [hYeq, hY.eventually_analyticAt, hNear.eventually h₀.eventually_analyticAt]
    with x hx hya hza
  have hder : fderiv ℝ U x =
      (fderiv ℝ u₀ (boundaryCoordinates x)).comp boundaryCoordinates + fderiv ℝ Y x :=
    (((hza.differentiableAt.hasFDerivAt).comp x (boundaryCoordinates (τ := τ)).hasFDerivAt).add
      hya.differentiableAt.hasFDerivAt).fderiv
  have hinput : L (centeredInput d Y x) =
      (x,U x, fun i => fderiv ℝ U x (axis (some (d i)))) := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    rw [hder]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, boundary_spaceAxis]
    change J (boundaryCoordinates x) i + fderiv ℝ Y x (coordinateUnit (some (d i))) =
      J (boundaryCoordinates x) i + fderiv ℝ Y x (axis (some (d i)))
    rw [unit_axis]
  calc
    _ = fderiv ℝ Y x (coordinateUnit none) := by
      rw [hder, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, boundary_timeAxis,
        map_zero, zero_add, unit_axis]
    _ = G (L (centeredInput d Y x)) := hx
    _ = _ := congrArg G hinput

omit [DecidableEq μ] [DecidableEq δ] in
/-- The centered theorem with analytic nonzero initial data. The right hand
side receives the value and the selected physical tangential derivatives. -/
theorem firstOrder_initial (d : δ → τ) (u₀ : Coords τ → Coords μ)
    (G : Coords μ × (δ → Coords μ) → Coords μ)
    (h₀ : AnalyticAt ℝ u₀ 0)
    (hG : AnalyticAt ℝ G (u₀ 0, fun i => fderiv ℝ u₀ 0 (axis (d i)))) :
    ∃ U : Coords (Option τ) → Coords μ, AnalyticAt ℝ U 0 ∧
      (∀ x, x none = 0 → U x = u₀ (boundaryCoordinates x)) ∧
      ∀ᶠ x in 𝓝 (0 : Coords (Option τ)),
        fderiv ℝ U x (axis none) = G (U x, fun i => fderiv ℝ U x (axis (some (d i)))) := by
  exact firstOrder_initial_with_coordinates d u₀ (fun a => G a.2) h₀ (AnalyticAt.comp (f := Prod.snd) hG analyticAt_snd)

end CauchyData

section Compatibility

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

noncomputable def timeLine (x : Coords (Option τ)) (t : ℝ) : Coords (Option τ) :=
  boundaryLift (boundaryCoordinates x) + t • axis none

@[simp] theorem timeLine_none (x : Coords (Option τ)) (t : ℝ) :
    timeLine x t none = t := by
  simp [timeLine, boundaryLift_apply, axis]

@[simp] theorem timeLine_some (x : Coords (Option τ)) (t : ℝ) (i : τ) :
    timeLine x t (some i) = x (some i) := by
  simp [timeLine, boundaryLift_apply, boundaryCoordinates, selectCoordinates, axis, Pi.single_apply]

theorem timeLine_self (x : Coords (Option τ)) : timeLine x (x none) = x := by
  funext i
  cases i <;> simp

theorem timeLine_mem {x : Coords (Option τ)} {r t : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball 0 r) (ht : t ∈ Ioo (-r) r) :
    timeLine x t ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx ⊢
  intro i
  cases i with
  | none => simpa only [timeLine_none, Real.norm_eq_abs] using (abs_lt.mpr ht)
  | some i => simpa only [timeLine_some] using hx (some i)

theorem deriv_timeLine {f : Coords (Option τ) → ℝ} (x : Coords (Option τ))
    (t : ℝ) (hf : DifferentiableAt ℝ f (timeLine x t)) :
    HasDerivAt (fun s => f (timeLine x s)) (D none f (timeLine x t)) t := by
  have ht : HasDerivAt (timeLine x) (axis none) t := by
    change HasDerivAt (fun s : ℝ => boundaryLift (boundaryCoordinates x) + s • axis none) _ t
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (axis (none : Option τ))).const_add
        (boundaryLift (boundaryCoordinates x)))
  exact hf.hasFDerivAt.comp_hasDerivAt t ht

private theorem boundary_partial {f : Coords (Option τ) → ℝ} (i : τ) (y : Coords τ)
    (hf : DifferentiableAt ℝ f (boundaryLift y)) :
    D i (fun q => f (boundaryLift q)) y = D (some i) f (boundaryLift y) := by
  change fderiv ℝ (f ∘ boundaryLift) y (axis i) = fderiv ℝ f (boundaryLift y) (axis (some i))
  rw [(hf.hasFDerivAt.comp y (boundaryLift (τ := τ)).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, boundaryLift_spaceAxis]

/-- The extra derivative variable stays equal to the actual spatial
derivative. This uses the equations on the whole time interval. -/
theorem spatial_derivative_persists {r : ℝ} (hr : 0 < r) (i : τ)
    {h k P : Coords (Option τ) → ℝ} {h₀ : Coords τ → ℝ}
    (ha : ∀ x ∈ Metric.ball 0 r, AnalyticAt ℝ h x ∧ AnalyticAt ℝ k x ∧ AnalyticAt ℝ P x)
    (he : ∀ x ∈ Metric.ball 0 r, D none h x = 2 * k x ∧
      D none P x = 2 * D (some i) k x)
    (hi : ∀ x ∈ Metric.ball 0 r, x none = 0 →
      h x = h₀ (boundaryCoordinates x) ∧ P x = D i h₀ (boundaryCoordinates x)) :
    ∀ x ∈ Metric.ball 0 r, P x = D (some i) h x := by
  intro x hx
  let err (z : Coords (Option τ)) := P z - D (some i) h z
  have ht0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htx : x none ∈ Ioo (-r) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hx none)
  have hea (z) (hz : z ∈ Metric.ball 0 r) : AnalyticAt ℝ err z :=
    (ha z hz).2.2.sub
      (((ContinuousLinearMap.apply ℝ ℝ (axis (some i))).analyticAt _).comp (ha z hz).1.fderiv)
  have hed (z) (hz : z ∈ Metric.ball 0 r) : D none err z = 0 := by
    have hd : D none h =ᶠ[𝓝 z] fun q => 2 * k q :=
      (show ∀ᶠ q in 𝓝 z, q ∈ Metric.ball 0 r from Metric.isOpen_ball.mem_nhds hz).mono
        fun q hq => (he q hq).1
    have hmix := (D2_swap_near none (some i) (ha z hz).1.contDiffAt).self_of_nhds
    unfold err
    rw [D_sub none (ha z hz).2.2.differentiableAt
      (D_diff _ (ha z hz).1.contDiffAt), (he z hz).2]
    change 2 * D (some i) k z - D2 none (some i) h z = 0
    rw [hmix]
    change 2 * D (some i) k z - D (some i) (D none h) z = 0
    rw [(D_congr (some i) hd).self_of_nhds, D_scale _ _ (ha z hz).2.1.differentiableAt, sub_self]
  have hline (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (fun s => err (timeLine x s)) 0 t := by
    have hz := timeLine_mem hr hx ht
    simpa only [hed _ hz] using deriv_timeLine x t (hea _ hz).differentiableAt
  have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun t ht => (hline t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hline t ht).deriv) htx ht0
  have hz : boundaryLift (boundaryCoordinates x) ∈ Metric.ball 0 r := by
    simpa [timeLine] using timeLine_mem hr hx ht0
  have hinit : (fun y => h (boundaryLift y)) =ᶠ[𝓝 (boundaryCoordinates x)] h₀ := by
    have hb : Tendsto (boundaryLift : Coords τ → Coords (Option τ))
        (𝓝 (boundaryCoordinates x)) (𝓝 (boundaryLift (boundaryCoordinates x))) :=
      boundaryLift.continuous.continuousAt.tendsto
    filter_upwards [hb.eventually (Metric.isOpen_ball.mem_nhds hz)] with y hy
    simpa [boundaryCoordinates, selectCoordinates, boundaryLift_apply] using
      (hi (boundaryLift y) hy (by simp [boundaryLift_apply])).1
  have hbase : err (timeLine x 0) = 0 := by
    simp only [timeLine, zero_smul, add_zero, err]
    rw [← boundary_partial i (boundaryCoordinates x) (ha _ hz).1.differentiableAt,
      (D_congr i hinit).self_of_nhds]
    have hh := (hi (boundaryLift (boundaryCoordinates x)) hz
      (by simp [boundaryLift_apply])).2
    have hh' : boundaryCoordinates (boundaryLift (boundaryCoordinates x)) =
        boundaryCoordinates x := by rfl
    rw [hh, hh', sub_self]
  rw [timeLine_self, hbase] at heq
  exact sub_eq_zero.mp heq

end Compatibility

section RicciSymmetry

open CoordinateCurvature ShortGeodesicChart

private theorem axis_pair_left {a : Type*} [Fintype a] [DecidableEq a]
    (g : Coords a → Mat a) (x : Coords a) (u : Coords a) (i : a) :
    metricPairing g x (axis i) u = ((g x).mulVec u) i := by
  rw [metricPairing_eq_dotProduct]
  simp [dotProduct, axis, Pi.single_apply, ite_mul]

/-- Curvature endomorphisms in the coordinate connection are metric-skew. -/
theorem coordinate_curvature_metric_skew {a : Type*} [Fintype a] [DecidableEq a]
    {g : Coords a → Mat a} {x : Coords a}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (i j : a) :
    (g x) * curvature (connection g) i j x +
      (curvature (connection g) i j x)ᵀ * g x = 0 := by
  have hdiff : ∀ᶠ y in 𝓝 x, ∀ k l, DifferentiableAt ℝ (fun z => g z k l) y :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun l =>
      near_diff (hs k l) (by norm_num)
  obtain ⟨O, hO, hOpen, hx⟩ := eventually_nhds_iff.mp (hp.and hdiff)
  let m := coordinateMetricConnection g O hOpen
    (fun _ hz => (hO _ hz).1) (fun _ hz => (hO _ hz).2)
  have hΓ := (metricChristoffel_contDiffAt hp.self_of_nhds hs).differentiableAt (by norm_num)
  let R := curvature (connection g) i j x
  have hR (k l : a) : R k l =
      riemann (metricChristoffel g) x (axis i) (axis j) (axis l) k :=
    curvature_apply hΓ i j l k
  change g x * R + Rᵀ * g x = 0
  ext k l
  have he := riemann_metric_skew m (hOpen.mem_nhds hx)
    (metricPairing_contDiffAt hs) hΓ (axis i) (axis j) (axis l) (axis k)
  change metricPairing g x (riemann (metricChristoffel g) x (axis i) (axis j) (axis l))
      (axis k) + metricPairing g x (axis l)
        (riemann (metricChristoffel g) x (axis i) (axis j) (axis k)) = 0 at he
  have hsym : ∀ a b, g x a b = g x b a := fun a b => by
    simpa using congrFun (congrFun hp.self_of_nhds.1 b) a
  have hleft : metricPairing g x
      (riemann (metricChristoffel g) x (axis i) (axis j) (axis l)) (axis k) =
      (g x * R) k l := by
    have hh := m.symmetric x hx (riemann (metricChristoffel g) x (axis i) (axis j) (axis l)) (axis k)
    change metricPairing g x _ (axis k) = metricPairing g x (axis k) _ at hh
    rw [hh, axis_pair_left]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hR]
  have hright : metricPairing g x (axis l)
      (riemann (metricChristoffel g) x (axis i) (axis j) (axis k)) =
      (Rᵀ * g x) k l := by
    rw [axis_pair_left]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hR]
    apply Finset.sum_congr rfl
    intro b _
    rw [hsym l b, mul_comm]
  rw [hleft, hright] at he
  simpa only [Matrix.add_apply, Matrix.zero_apply] using he

/-- Ricci symmetry from the first Bianchi identity and the trace of a
metric-skew endomorphism. -/
theorem ricci_symm {a : Type*} [Fintype a] [DecidableEq a]
    {g : Coords a → Mat a} {x : Coords a}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (i j : a) :
    ricci g x (axis i) (axis j) = ricci g x (axis j) (axis i) := by
  have hdiff : ∀ᶠ y in 𝓝 x, ∀ k l, DifferentiableAt ℝ (fun z => g z k l) y :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun l =>
      near_diff (hs k l) (by norm_num)
  obtain ⟨O, hO, hOpen, hx⟩ := eventually_nhds_iff.mp (hp.and hdiff)
  let m := coordinateMetricConnection g O hOpen
    (fun _ hz => (hO _ hz).1) (fun _ hz => (hO _ hz).2)
  have hΓ := (metricChristoffel_contDiffAt hp.self_of_nhds hs).differentiableAt (by norm_num)
  let R := curvature (connection g) i j x
  have hR (k l : a) : R k l =
      riemann (metricChristoffel g) x (axis i) (axis j) (axis l) k :=
    curvature_apply hΓ i j l k
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_gt hp.self_of_nhds.det_pos)
  have hskew : (g x) * R + Rᵀ * (g x) = 0 :=
    coordinate_curvature_metric_skew hp hs i j
  have hneg : (g x) * R = -(Rᵀ * (g x)) := eq_neg_of_add_eq_zero_left hskew
  have htrace : R.trace = 0 := by
    have he : R = -((g x)⁻¹ * Rᵀ * g x) := by
      have hh := congrArg (fun M : Mat a => (g x)⁻¹ * M) hneg
      change (g x)⁻¹ * (g x * R) = (g x)⁻¹ * -(Rᵀ * g x) at hh
      rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_neg,
        ← Matrix.mul_assoc] at hh
    have htr := congrArg Matrix.trace he
    rw [Matrix.trace_neg, Matrix.trace_mul_comm ((g x)⁻¹ * Rᵀ) (g x),
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, Matrix.trace_transpose] at htr
    linarith
  have hb (k : a) := riemann_bianchi hΓ
    (Filter.eventually_of_mem (hOpen.mem_nhds hx) fun y hy => m.torsion_free y hy)
    (axis k) (axis i) (axis j)
  have hsums : ricci g x (axis i) (axis j) + R.trace -
      ricci g x (axis j) (axis i) = 0 := by
    unfold ricci Matrix.trace
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k _
    have he := congrFun (hb k) k
    simp only [Pi.add_apply, Pi.zero_apply, riemann_swap _ _ (axis j) (axis k),
      Pi.neg_apply] at he
    rw [Matrix.diag_apply, hR]
    linarith
  linarith

end RicciSymmetry

section FiniteEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity persists locally for a continuous symmetric matrix
field whose value at the base point is the identity. -/
theorem posDef_near_one {E : Type*} [TopologicalSpace E] {x : E} {g : E → Mat ι}
    (hI : g x = 1) (hs : ∀ᶠ y in 𝓝 x, (g y).IsHermitian)
    (ha : ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∀ᶠ y in 𝓝 x, (g y).PosDef := by
  let n : ℝ := Fintype.card ι
  let ε : ℝ := 1 / (2 * (n+1))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hnε : n * ε ≤ 1/2 := by
    dsimp [ε]
    rw [mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hclose (i j : ι) : ∀ᶠ y in 𝓝 x, |(g y - 1) i j| < ε :=
    ((ha i j).sub continuousAt_const).abs.eventually_lt continuousAt_const (by simp [hI, hε])
  filter_upwards [hs, Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hclose i j]
    with y hy hclose'
  refine ⟨hy,fun v hv => ?_⟩
  let T := ∑ i, (v i)^2
  let A : Mat ι := g y - 1
  have hT : 0 < T := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  have hterm (i j : ι) :
      -(ε/2) * (v i ^ 2 + v j ^ 2) ≤ v i * (A i j * v j) := by
    have hL := mul_le_mul_of_nonneg_right (le_of_lt (hclose' i j)) (abs_nonneg (v i * v j))
    have hR : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have hB : |v i * (A i j * v j)| ≤ ε * ((v i ^ 2 + v j ^ 2) / 2) := by
      rw [mul_left_comm, abs_mul]
      exact hL.trans (mul_le_mul_of_nonneg_left hR hε.le)
    linarith [neg_abs_le (v i * (A i j * v j))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hterm i j
  have hs₁ : (∑ i, ∑ j : ι, -(ε/2) * (v i)^2) = -(ε/2) * (n * T) := calc
    _ = ∑ i, (-(ε/2) * n) * (v i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      ring
    _ = _ := by rw [← Finset.mul_sum]; dsimp [T]; ring
  have hs₂ : (∑ i : ι, ∑ j, -(ε/2) * (v j)^2) = -(ε/2) * (n * T) := by
    rw [Finset.sum_comm]
    exact hs₁
  simp only [mul_add, Finset.sum_add_distrib, hs₁, hs₂] at hsum
  have hbound : -(n * ε) * T ≤ ∑ i, ∑ j, v i * (A i j * v j) := by linarith only [hsum]
  have hcalc : star v ⬝ᵥ (g y *ᵥ v) = T + ∑ i, ∑ j, v i * (A i j * v j) := by
    rw [show g y = 1 + A from by simp [A], Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
    simp [T, dotProduct, Matrix.mulVec, Finset.mul_sum, pow_two]
  rw [hcalc]
  have hh := mul_le_mul_of_nonneg_right hnε hT.le
  nlinarith only [hbound, hh, hT]

end FiniteEvolution

abbrev Spatial := Fin 3
abbrev TagOf (ι : Type) := Option (Option ι)
abbrev StateOf (ι : Type) := Coords (TagOf ι × ι × ι)
abbrev JetInputOf (ι : Type) := StateOf ι × (ι → StateOf ι)
abbrev TangentOf (ι : Type) (p : ℕ) := ι ⊕ Fin p
abbrev JointOf (ι : Type) (p : ℕ) := Coords (Option (TangentOf ι p))
abbrev Tag := TagOf Spatial
abbrev State := StateOf Spatial
abbrev JetInput := JetInputOf Spatial
abbrev Tangent := TangentOf Spatial
abbrev Joint := JointOf Spatial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hTag : TagOf ι := none
def kTag : TagOf ι := some none
def pTag (a : ι) : TagOf ι := some (some a)

/-- Read the symmetric part so the Cauchy system stays in the space of
Riemannian metric and second-form entries. -/
noncomputable def entry (b : TagOf ι) (i j : ι) : StateOf ι →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TagOf ι × ι × ι => ℝ)
    (b,i,j) + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TagOf ι × ι × ι => ℝ) (b,j,i))

omit [DecidableEq ι] in
theorem entry_apply (b : TagOf ι) (i j : ι) (u : StateOf ι) :
    entry b i j u = (u (b,i,j) + u (b,j,i)) / 2 := by
  simp [entry, div_eq_mul_inv, mul_comm]
  ring

omit [DecidableEq ι] in
private theorem entry_symm (b : TagOf ι) (i j : ι) (u : StateOf ι) :
    entry b i j u = entry b j i u := by
  simp only [entry_apply, add_comm]

noncomputable def metricAt (u : StateOf ι) : Mat ι := fun i j => entry hTag i j u
noncomputable def formAt (u : StateOf ι) : Mat ι := fun i j => entry kTag i j u

private noncomputable def symbol (k i j : ι) (u : StateOf ι) : ℝ :=
  (∑ l, (metricAt u)⁻¹ k l * (entry (pTag i) j l u +
    entry (pTag j) i l u - entry (pTag l) i j u)) / 2

set_option maxHeartbeats 1000000 in
private theorem symbol_analytic {u : StateOf ι} (hdet : (metricAt u).det ≠ 0)
    (k i j : ι) : AnalyticAt ℝ (symbol k i j) u := by
  unfold symbol
  apply AnalyticAt.div _ analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
  apply Finset.analyticAt_sum
  intro l _
  exact (EinsteinConstraintNormalForm.analytic_inverse_entry
    (fun i j => (entry hTag i j).analyticAt _) hdet k l).mul
    ((((entry (pTag i) j l).analyticAt _).add ((entry (pTag j) i l).analyticAt _)).sub
      ((entry (pTag l) i j).analyticAt _))

/-- This is the spatial Ricci formula using the first-order state and its
spatial derivatives. The derivative of the finite-dimensional symbol map
accounts for the inverse metric derivative as well. -/
private noncomputable def ricciAt (z : JetInputOf ι) (i j : ι) : ℝ :=
  ∑ a, (fderiv ℝ (symbol a i j) z.1 (z.2 a) -
    fderiv ℝ (symbol a a j) z.1 (z.2 i) +
    ∑ b, (symbol a a b z.1 * symbol b i j z.1 -
      symbol a i b z.1 * symbol b a j z.1))

private theorem ricciAt_analytic {z : JetInputOf ι} (hdet : (metricAt z.1).det ≠ 0)
    (i j : ι) : AnalyticAt ℝ (fun z => ricciAt z i j) z := by
  have hval (a b c : ι) : AnalyticAt ℝ (fun y : JetInputOf ι => symbol a b c y.1) z :=
    (symbol_analytic hdet a b c).comp analyticAt_fst
  have hdiff (a b c k : ι) :
      AnalyticAt ℝ (fun y : JetInputOf ι => fderiv ℝ (symbol a b c) y.1 (y.2 k)) z := by
    let ev : ((StateOf ι) →L[ℝ] ℝ) →L[ℝ] (StateOf ι) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
    let proj : (ι → (StateOf ι)) →L[ℝ] (StateOf ι) := ContinuousLinearMap.proj k
    exact (ev.analyticAt_bilinear _).comp
      (((symbol_analytic hdet a b c).fderiv.comp analyticAt_fst).prod
        ((proj.analyticAt _).comp analyticAt_snd))
  unfold ricciAt
  refine Finset.analyticAt_sum _ fun a _ => ((hdiff a i j a).sub (hdiff a a j i)).add ?_
  exact Finset.analyticAt_sum _ fun b _ =>
    ((hval a a b).mul (hval b i j)).sub ((hval a i b).mul (hval b a j))

private noncomputable def shapeAt (u : StateOf ι) : Mat ι := (metricAt u)⁻¹ * formAt u

noncomputable def rawEvolution (lam : ℝ) (z : JetInputOf ι) (i j : ι) : ℝ :=
  ricciAt z i j - lam * metricAt z.1 i j -
    (∑ a, shapeAt z.1 a a) * formAt z.1 i j +
    2 * (formAt z.1 * shapeAt z.1) i j

theorem rawEvolution_analytic (lam : ℝ) {z : JetInputOf ι}
    (hdet : (metricAt z.1).det ≠ 0) (i j : ι) :
    AnalyticAt ℝ (fun q => rawEvolution lam q i j) z := by
  have hK (i j : ι) : AnalyticAt ℝ (fun q : JetInputOf ι => formAt q.1 i j) z :=
    ((entry kTag i j).analyticAt _).comp analyticAt_fst
  have hH (i j : ι) : AnalyticAt ℝ (fun q : JetInputOf ι => metricAt q.1 i j) z :=
    ((entry hTag i j).analyticAt _).comp analyticAt_fst
  have hInv (i j : ι) : AnalyticAt ℝ (fun q : JetInputOf ι => (metricAt q.1)⁻¹ i j) z :=
    EinsteinConstraintNormalForm.analytic_inverse_entry hH hdet i j
  have hS (i j : ι) : AnalyticAt ℝ (fun q : JetInputOf ι => shapeAt q.1 i j) z := by
    unfold shapeAt
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_sum _ fun a _ => (hInv i a).mul (hK a j)
  have hQ : AnalyticAt ℝ (fun q : JetInputOf ι => (formAt q.1 * shapeAt q.1) i j) z := by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_sum _ fun a _ => (hK i a).mul (hS a j)
  exact (((ricciAt_analytic hdet i j).sub (analyticAt_const.mul (hH i j))).sub
    ((Finset.analyticAt_sum _ fun a _ => hS a a).mul (hK i j))).add (analyticAt_const.mul hQ)

private noncomputable def rhs (lam : ℝ) (z : JetInputOf ι) : StateOf ι
  | (none,i,j) => 2 * formAt z.1 i j
  | (some none,i,j) => (rawEvolution lam z i j + rawEvolution lam z j i) / 2
  | (some (some a),i,j) => 2 * formAt (z.2 a) i j

private theorem rhs_analytic (lam : ℝ) {z : JetInputOf ι} (hdet : (metricAt z.1).det ≠ 0) :
    AnalyticAt ℝ (rhs lam) z := by
  apply AnalyticAt.pi
  rintro ⟨b,i,j⟩
  rcases b with _ | (_ | a)
  · exact analyticAt_const.mul (((entry kTag i j).analyticAt _).comp analyticAt_fst)
  · exact ((rawEvolution_analytic lam hdet i j).add
      (rawEvolution_analytic lam hdet j i)).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
  · exact analyticAt_const.mul (((entry kTag i j).analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => (StateOf ι)) a).analyticAt _).comp
        analyticAt_snd))

private theorem entry_rhs_h (lam : ℝ) (z : JetInputOf ι) (i j : ι) :
    entry hTag i j (rhs lam z) = 2 * formAt z.1 i j := by
  simp only [entry_apply, hTag, rhs, formAt]
  ring

private theorem entry_rhs_k (lam : ℝ) (z : JetInputOf ι) (i j : ι) :
    entry kTag i j (rhs lam z) = (rawEvolution lam z i j + rawEvolution lam z j i) / 2 := by
  simp only [entry_apply, kTag, rhs]
  ring

private theorem entry_rhs_p (lam : ℝ) (z : JetInputOf ι) (a i j : ι) :
    entry (pTag a) i j (rhs lam z) = 2 * formAt (z.2 a) i j := by
  simp only [entry_apply, pTag, rhs, formAt]
  ring

omit [DecidableEq ι] in
private theorem partial_entry {a : Type*} [Fintype a] [DecidableEq a]
    {u : Coords a → (StateOf ι)} {x : Coords a} (hu : DifferentiableAt ℝ u x)
    (q : a) (b : TagOf ι) (i j : ι) :
    D q (fun y => entry b i j (u y)) x = entry b i j (fderiv ℝ u x (axis q)) := by
  change fderiv ℝ ((entry b i j) ∘ u) x (axis q) = _
  rw [((entry b i j).hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl


private noncomputable def initial {p : ℕ}
    (h₀ k₀ : Coords ((TangentOf ι p)) → Mat ι) (y : Coords ((TangentOf ι p))) : StateOf ι
  | (none,i,j) => h₀ y i j
  | (some none,i,j) => k₀ y i j
  | (some (some a),i,j) => D (Sum.inl a) (fun y => h₀ y i j) y

private theorem initial_analytic {p : ℕ} {h₀ k₀ : Coords ((TangentOf ι p)) → Mat ι}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h₀ y i j) 0)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => k₀ y i j) 0) :
    AnalyticAt ℝ (initial h₀ k₀) 0 := by
  apply AnalyticAt.pi
  rintro ⟨b,i,j⟩
  rcases b with _ | (_ | a)
  · exact hh i j
  · exact hk i j
  · exact ((ContinuousLinearMap.apply ℝ ℝ (axis (Sum.inl a : (TangentOf ι p)))).analyticAt _).comp
      (hh i j).fderiv

omit [Fintype ι] [DecidableEq ι] in
private theorem hermitian_entry {A : Mat ι} (h : A.IsHermitian) (i j : ι) :
    A i j = A j i := by
  simpa using congrFun (congrFun h j) i

private theorem initial_metric {p : ℕ} {h₀ k₀ : Coords ((TangentOf ι p)) → Mat ι}
    {y : Coords ((TangentOf ι p))} (hs : (h₀ y).IsHermitian) :
    metricAt (initial h₀ k₀ y) = h₀ y := by
  ext i j
  simp [metricAt, entry_apply, initial, hTag, hermitian_entry hs j i, ← two_mul]

private theorem initial_form {p : ℕ} {h₀ k₀ : Coords ((TangentOf ι p)) → Mat ι}
    {y : Coords ((TangentOf ι p))} (hs : (k₀ y).IsHermitian) :
    formAt (initial h₀ k₀ y) = k₀ y := by
  ext i j
  simp [formAt, entry_apply, initial, kTag, hermitian_entry hs j i, ← two_mul]

private theorem initial_spatial {p : ℕ} {h₀ k₀ : Coords ((TangentOf ι p)) → Mat ι}
    {y : Coords ((TangentOf ι p))} (hs : ∀ᶠ z in 𝓝 y, (h₀ z).IsHermitian)
    (a i j : ι) :
    entry (pTag a) i j (initial h₀ k₀ y) = D (Sum.inl a) (fun z => h₀ z i j) y := by
  have hD := (D_congr (Sum.inl a) (hs.mono fun _ h => hermitian_entry h j i)).self_of_nhds
  simp [entry_apply, pTag, initial, hD, ← two_mul]

noncomputable def spatialInclude (p : ℕ) : Space ι →L[ℝ] (JointOf ι p) :=
  ContinuousLinearMap.pi fun a =>
    match a with
    | none => ContinuousLinearMap.proj none
    | some (.inl i) => ContinuousLinearMap.proj (some i)
    | some (.inr _) => 0

/-- Insert the passive parameters without altering time or any spatial
coordinate. -/
noncomputable def atParameter {p : ℕ} (θ : Coords (Fin p)) (x : Space ι) : JointOf ι p :=
  spatialInclude p x + fun a =>
    match a with
    | some (.inr i) => θ i
    | _ => 0

omit [DecidableEq ι] in
theorem atParameter_analytic {p : ℕ} (θ : Coords (Fin p)) (x : Space ι) :
    AnalyticAt ℝ (atParameter θ) x :=
  ((spatialInclude p).analyticAt x).add analyticAt_const

omit [DecidableEq ι] in
theorem atParameter_mem_ball_finite {p : ℕ} {r : ℝ} (hr : 0 < r) {θ : Coords (Fin p)}
    {x : Space ι} :
    atParameter θ x ∈ Metric.ball 0 r ↔ x ∈ Metric.ball 0 r ∧ θ ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
  constructor
  · intro h
    constructor
    · intro a
      cases a with
      | none => simpa [atParameter, spatialInclude] using h none
      | some i => simpa [atParameter, spatialInclude] using h (some (Sum.inl i))
    · intro i
      simpa [atParameter, spatialInclude] using h (some (Sum.inr i))
  · rintro ⟨hx, hθ⟩ a
    rcases a with _ | (i | j)
    · simpa [atParameter, spatialInclude] using hx none
    · simpa [atParameter, spatialInclude] using hx (some i)
    · simpa [atParameter, spatialInclude] using hθ j

theorem atParameter_mem_ball {p : ℕ} {r : ℝ} (hr : 0 < r) {θ : Coords (Fin p)}
    {x : Space Spatial} :
    atParameter θ x ∈ Metric.ball 0 r ↔ x ∈ Metric.ball 0 r ∧ θ ∈ Metric.ball 0 r :=
  atParameter_mem_ball_finite hr

omit [Fintype ι] in
private theorem spatialInclude_axis (p : ℕ) (a : Option ι) :
    spatialInclude p (axis a) = axis (a.map Sum.inl) := by
  funext q
  cases a <;> rcases q with _ | (i | j) <;>
    simp [spatialInclude, axis, Pi.single_apply]

omit [DecidableEq ι] in
private theorem atParameter_hasFDerivAt {p : ℕ} (θ : Coords (Fin p)) (x : Space ι) :
    HasFDerivAt (atParameter θ) (spatialInclude p) x :=
  (spatialInclude (ι := ι) p).hasFDerivAt.add_const _

theorem slice_partial {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : JointOf ι p → E} (θ : Coords (Fin p)) (x : Space ι) (a : Option ι)
    (hf : DifferentiableAt ℝ f (atParameter θ x)) :
    fderiv ℝ (f ∘ atParameter θ) x (axis a) =
      fderiv ℝ f (atParameter θ x) (axis (a.map Sum.inl)) := by
  rw [(hf.hasFDerivAt.comp x (atParameter_hasFDerivAt θ x)).fderiv,
    ContinuousLinearMap.comp_apply, spatialInclude_axis]

noncomputable def jet {a : Type*} [Fintype a] [DecidableEq a]
    (d : ι → a) (U : Coords a → (StateOf ι)) (x : Coords a) : JetInputOf ι :=
  (U x, fun i => fderiv ℝ U x (axis (d i)))

theorem ricciAt_correct {u : Space ι → (StateOf ι)} {x : Space ι}
    (hu : AnalyticAt ℝ u x)
    (hp : ((metricAt ∘ u) x).PosDef)
    (he : ∀ᶠ y in 𝓝 x, ∀ a i j,
      entry (pTag a) i j (u y) = D (some a) (fun y => metricAt (u y) i j) y)
    (i j : ι) : ricciAt (jet some u x) i j = spatialRicci (metricAt ∘ u) x i j := by
  have hv (a b c : ι) : (fun y => symbol a b c (u y)) =ᶠ[𝓝 x]
      spatialSymbol (metricAt ∘ u) a b c := by
    filter_upwards [he] with y hy
    simp only [symbol, spatialSymbol, Function.comp_apply, hy]
  have hd (q a b c : ι) :
      fderiv ℝ (symbol a b c) (u x) (fderiv ℝ u x (axis (some q))) =
        D (some q) (spatialSymbol (metricAt ∘ u) a b c) x := by
    rw [← (D_congr (some q) (hv a b c)).self_of_nhds]
    change _ = fderiv ℝ (symbol a b c ∘ u) x (axis (some q))
    have hh := symbol_analytic (ne_of_gt hp.det_pos) a b c
    rw [(hh.differentiableAt.hasFDerivAt.comp x hu.differentiableAt.hasFDerivAt).fderiv]
    rfl
  simp only [ricciAt, jet, spatialRicci, hd, (hv _ _ _).self_of_nhds]

private theorem tangential_of_state {u : Space ι → (StateOf ι)} {x : Space ι}
    (lam : ℝ) (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ u y)
    (hp : ∀ᶠ y in 𝓝 x, (metricAt (u y)).PosDef)
    (he : ∀ᶠ y in 𝓝 x, fderiv ℝ u y (axis none) = rhs lam (jet some u y))
    (hP : ∀ᶠ y in 𝓝 x, ∀ a i j,
      entry (pTag a) i j (u y) = D (some a) (fun y => metricAt (u y) i j) y)
    (i j : ι) :
    ricci (gaussian (metricAt ∘ u)) x (axis (some i)) (axis (some j)) =
      lam * metricAt (u x) i j := by
  let h := metricAt ∘ u
  let K := formAt ∘ u
  have hs (a b : ι) : ContDiffAt ℝ 2 (fun y => h y a b) x :=
    (((entry hTag a b).analyticAt _).comp ha.self_of_nhds).contDiffAt
  have hf : ∀ᶠ y in 𝓝 x, ∀ a b, secondForm h y a b = K y a b := by
    filter_upwards [ha, he] with y hy hEy
    intro a b
    unfold secondForm
    change D none (fun z => entry hTag a b (u z)) y / 2 = _
    rw [partial_entry hy.differentiableAt, hEy, entry_rhs_h]
    change 2 * K y a b / 2 = K y a b
    ring
  have hd (a b : ι) : D none (fun y => secondForm h y a b) x =
      D none (fun y => K y a b) x :=
    (D_congr none (hf.mono fun _ hy => hy a b)).self_of_nhds
  have hform : secondForm h x = K x := by
    ext a b
    exact hf.self_of_nhds a b
  have hraw (a b : ι) : rawEvolution lam (jet some u x) a b =
      ricci (gaussian h) x (axis (some a)) (axis (some b)) +
        D none (fun y => K y a b) x - lam * h x a b := by
    rw [ricci_tangential (h := h) hp hs a b, hd]
    unfold rawEvolution
    rw [ricciAt_correct ha.self_of_nhds hp.self_of_nhds hP a b]
    change spatialRicci h x a b - lam * h x a b -
        (∑ z, ((h x)⁻¹ * K x) z z) * K x a b +
        2 * (K x * ((h x)⁻¹ * K x)) a b = _
    unfold mean formSquare shape
    rw [hform]
    ring
  have hsym : rawEvolution lam (jet some u x) j i = rawEvolution lam (jet some u x) i j := by
    have hRic := ricci_symm (g := gaussian h) (hp.mono fun y hy => block_posDef (h y) hy)
      (gaussian_smooth (h := h) hs) (some j) (some i)
    rw [hraw j i, hraw i j, hRic]
    rw [show (fun y => K y j i) = (fun y => K y i j)
      from funext fun y => entry_symm kTag j i (u y),
      show h x j i = h x i j from entry_symm hTag j i (u x)]
  have hK : D none (fun y => K y i j) x = rawEvolution lam (jet some u x) i j := by
    change D none (fun y => entry kTag i j (u y)) x = _
    rw [partial_entry ha.self_of_nhds.differentiableAt, he.self_of_nhds, entry_rhs_k, hsym]
    ring
  have hid := hraw i j
  rw [hK] at hid
  change ricci (gaussian h) x (axis (some i)) (axis (some j)) = lam * h x i j
  linarith

/-- Evolve analytic symmetric Gaussian initial data normalized by
`h₀(0)=I`. Physical spatial directions in the equation are exactly the
left summands. The ball is common to time, space, and the passive
parameters. For each fixed parameter, the actual Gaussian metric has the
prescribed tangential Ricci entries throughout that ball. -/
theorem solve_evolution [Nonempty ι] {p : ℕ} (lam : ℝ)
    (h₀ k₀ : Coords ((TangentOf ι p)) → Mat ι)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h₀ y i j) 0)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => k₀ y i j) 0)
    (hhS : ∀ᶠ y in 𝓝 0, (h₀ y).IsHermitian)
    (hkS : ∀ᶠ y in 𝓝 0, (k₀ y).IsHermitian) (hI : h₀ 0 = 1) :
    ∃ (r : ℝ) (h K : JointOf ι p → Mat ι) (P : ι → (JointOf ι p) → Mat ι),
      0 < r ∧
      (∀ x ∈ Metric.ball 0 r, (h x).PosDef ∧ (K x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => h y i j) x ∧ AnalyticAt ℝ (fun y => K y i j) x ∧
          (∀ a, AnalyticAt ℝ (fun y => P a y i j) x) ∧
          D none (fun y => h y i j) x = 2 * K x i j ∧
          ∀ a, P a x i j = D (some (Sum.inl a)) (fun y => h y i j) x) ∧
      (∀ x ∈ Metric.ball 0 r, x none = 0 →
        h x = h₀ (boundaryCoordinates x) ∧ K x = k₀ (boundaryCoordinates x)) ∧
      ∀ (θ : Coords (Fin p)) (x : Space ι), atParameter θ x ∈ Metric.ball 0 r →
        ∀ i j, ricci (gaussian (h ∘ atParameter θ)) x (axis (some i)) (axis (some j)) =
          lam * h (atParameter θ x) i j := by
  let d : ι → (TangentOf ι p) := Sum.inl
  have hstart : metricAt (initial h₀ k₀ 0) = 1 :=
    (initial_metric hhS.self_of_nhds).trans hI
  obtain ⟨u, hu, hi, he⟩ := firstOrder_initial d (initial h₀ k₀) (rhs lam)
    (initial_analytic hh hk) (rhs_analytic lam (by simp [hstart]))
  let h := metricAt ∘ u
  let K := formAt ∘ u
  let P (a : ι) (x : JointOf ι p) : Mat ι := fun i j => entry (pTag a) i j (u x)
  have h0 : h 0 = 1 := by
    change metricAt (u 0) = 1
    rw [hi 0 rfl, map_zero, hstart]
  have hhA (i j : ι) : AnalyticAt ℝ (fun x => h x i j) 0 :=
    ((entry hTag i j).analyticAt _).comp hu
  have hs (b : TagOf ι) (x : JointOf ι p) : Matrix.IsHermitian (fun i j => entry b i j (u x)) := by
    ext i j
    simpa using entry_symm b j i (u x)
  have hPos := posDef_near_one h0 (.of_forall (hs hTag)) (fun i j => (hhA i j).continuousAt)
  have hb : Tendsto (boundaryCoordinates : JointOf ι p → Coords ((TangentOf ι p))) (𝓝 0) (𝓝 0) :=
    (boundaryCoordinates (τ := (TangentOf ι p))).map_zero ▸
      (boundaryCoordinates (τ := (TangentOf ι p))).continuous.continuousAt.tendsto
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hu.eventually_analyticAt.and (he.and (hPos.and
      ((hb.eventually hhS.eventually_nhds).and (hb.eventually hkS)))))
  have ha (b : TagOf ι) (i j : ι) (x : JointOf ι p) (hx : x ∈ Metric.ball 0 r) :
      AnalyticAt ℝ (fun y => entry b i j (u y)) x :=
    ((entry b i j).analyticAt _).comp (ball x hx).1
  have ht (x : JointOf ι p) (hx : x ∈ Metric.ball 0 r) (i j : ι) :
      D none (fun y => h y i j) x = 2 * K x i j := by
    exact (partial_entry (ball x hx).1.differentiableAt none hTag i j).trans
      ((congrArg (entry hTag i j) (ball x hx).2.1).trans (entry_rhs_h lam _ i j))
  have hSpatial (a i j : ι) (x : JointOf ι p) (hx : x ∈ Metric.ball 0 r) :
      P a x i j = D (some (d a)) (fun y => h y i j) x := by
    apply spatial_derivative_persists hr (d a)
      (h₀ := fun y => h₀ y i j) (k := fun y => K y i j) _ _ _ x hx
    · exact fun y hy => ⟨ha hTag i j y hy, ha kTag i j y hy, ha (pTag a) i j y hy⟩
    · intro y hy
      refine ⟨ht y hy i j, ?_⟩
      rw [show D none (fun z => P a z i j) y =
          entry (pTag a) i j (fderiv ℝ u y (axis none)) from
        partial_entry (ball y hy).1.differentiableAt none (pTag a) i j,
        (ball y hy).2.1, entry_rhs_p]
      rw [show D (some (d a)) (fun z => K z i j) y =
          entry kTag i j (fderiv ℝ u y (axis (some (d a)))) from
        partial_entry (ball y hy).1.differentiableAt (some (d a)) kTag i j]
      rfl
    · intro y hy hzero
      have hy0 := hi y hzero
      have hn := (ball y hy).2.2.2.1
      change metricAt (u y) i j = _ ∧ entry (pTag a) i j (u y) = _
      rw [hy0, initial_metric hn.self_of_nhds, initial_spatial hn]
      exact ⟨rfl, rfl⟩
  refine ⟨r, h, K, P, hr, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨(ball x hx).2.2.1, hs kTag x, fun i j => ?_⟩
    exact ⟨ha hTag i j x hx, ha kTag i j x hx, fun a => ha (pTag a) i j x hx,
      ht x hx i j, fun a => hSpatial a i j x hx⟩
  · intro x hx hxt
    change metricAt (u x) = _ ∧ formAt (u x) = _
    rw [hi x hxt, initial_metric (ball x hx).2.2.2.1.self_of_nhds,
      initial_form (ball x hx).2.2.2.2]
    exact ⟨rfl, rfl⟩
  · intro θ x hx i j
    let v := u ∘ atParameter θ
    have hn : ∀ᶠ y in 𝓝 x, atParameter θ y ∈ Metric.ball 0 r :=
      ((atParameter_hasFDerivAt θ x).continuousAt.tendsto).eventually
        (Metric.isOpen_ball.mem_nhds hx)
    have hea : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ v y := by
      filter_upwards [hn] with y hy
      exact (ball _ hy).1.comp
        (((spatialInclude p).analyticAt y).add analyticAt_const)
    have hep : ∀ᶠ y in 𝓝 x, (metricAt (v y)).PosDef :=
      hn.mono fun y hy => (ball _ hy).2.2.1
    have heq : ∀ᶠ y in 𝓝 x, fderiv ℝ v y (axis none) = rhs lam (jet some v y) := by
      filter_upwards [hn] with y hy
      rw [show fderiv ℝ v y (axis none) = _ from
        slice_partial θ y none (ball _ hy).1.differentiableAt]
      have hJ : jet some v y = jet (fun a => some (d a)) u (atParameter θ y) := by
        refine Prod.ext rfl (funext fun a => ?_)
        exact slice_partial θ y (some a) (ball _ hy).1.differentiableAt
      rw [hJ]
      exact (ball _ hy).2.1
    have heP : ∀ᶠ y in 𝓝 x, ∀ a i j,
        entry (pTag a) i j (v y) = D (some a) (fun y => metricAt (v y) i j) y := by
      filter_upwards [hn] with y hy
      intro a i j
      rw [show D (some a) (fun y => metricAt (v y) i j) y = _ from
        slice_partial (f := fun z => h z i j) θ y (some a)
          (ha hTag i j _ hy).differentiableAt]
      exact hSpatial a i j _ hy
    exact tangential_of_state lam hea hep heq heP i j

end KKM.EinsteinGaussianEvolution
