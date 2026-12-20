import AnalyticCauchyUniqueness
import CoordinateBianchi

/-! Gaussian constraint propagation from the coordinate contracted Bianchi identity. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinConstraintPropagation

open CoordinateMetricJet CoordinateRicci EinsteinGaussianEquations
  AnalyticCauchyUniqueness ShortGeodesicChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariant derivative of a covariant two-tensor in the Gaussian chart. -/
noncomputable def covDerivative (h : SpatialMetric ι) (E : Space ι → Mat (Option ι))
    (a b j : Option ι) (x : Space ι) : ℝ :=
  D a (fun y => E y b j) x -
    ∑ k, (Γ h k a b x * E x k j + Γ h k a j x * E x b k)

noncomputable def divergence (h : SpatialMetric ι) (E : Space ι → Mat (Option ι))
    (j : Option ι) (x : Space ι) : ℝ :=
  ∑ a, ∑ b, (gaussian h x)⁻¹ b a * covDerivative h E a b j x

/-- The contracted Bianchi equation, in defect rather than Einstein-tensor form. -/
def ContractedBianchiAt (h : SpatialMetric ι) (E : Space ι → Mat (Option ι))
    (x : Space ι) : Prop :=
  ∀ j, divergence h E j x =
    (1 / 2) * D j (fun y => metricTrace (gaussian h y) (E y)) x

private theorem trace_eq_normal {h : SpatialMetric ι} {E : Space ι → Mat (Option ι)}
    {x : Space ι} (hp : (h x).PosDef) (hz : ∀ a b, E x (some a) (some b) = 0) :
    metricTrace (gaussian h x) (E x) = E x none none := by
  simp [metricTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    block_inv (h x) hp, Fintype.sum_option, gaussian, block, hz]

/-- The two evolution equations obtained by contracting the Bianchi identity
when the spatial components of the defect vanish. -/
theorem gaussian_reduction {h : SpatialMetric ι} {E : Space ι → Mat (Option ι)}
    {x : Space ι} (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hz : ∀ᶠ y in 𝓝 x, ∀ a b, E y (some a) (some b) = 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i, E y none (some i) = E y (some i) none)
    (hb : ContractedBianchiAt h E x) :
    D none (fun y => E y none none) x =
      -2 * (mean h x * E x none none +
        ∑ a, ∑ b, (h x)⁻¹ b a * (D (some a) (fun y => E y (some b) none) x -
          ∑ k, spatialSymbol h k a b x * E x (some k) none)) ∧
    ∀ i, D none (fun y => E y (some i) none) x =
      (1 / 2) * D (some i) (fun y => E y none none) x -
        mean h x * E x (some i) none := by
  let A (y : Space ι) := E y none none
  let B (i : ι) (y : Space ι) := E y (some i) none
  have htrace (j : Option ι) :
      D j (fun y => metricTrace (gaussian h y) (E y)) x = D j A x :=
    (D_congr j ((hp.and hz).mono fun _ h => trace_eq_normal h.1 h.2)).self_of_nhds
  have hzero := hz.self_of_nhds
  have hsym := hs.self_of_nhds
  have hDzero (a : Option ι) (b j : ι) :
      D a (fun y => E y (some b) (some j)) x = 0 := by
    rw [(D_congr a (hz.mono fun _ h => h b j)).self_of_nhds]
    exact congrFun (D_const a 0) x
  have hDsym (a : Option ι) (i : ι) : D a (fun y => E y none (some i)) x = D a (B i) x :=
    (D_congr a (hs.mono fun _ h => h i)).self_of_nhds
  obtain ⟨h00, h0t, ht0, hK, hS, hS', hΓ⟩ := symbols hp
  have hnn : covDerivative h E none none none x = D none A x := by
    simp [covDerivative, h00, A]
  have hni (i : ι) : covDerivative h E none none (some i) x =
      D none (B i) x - ∑ k, shape h x k i * B k x := by
    simp [covDerivative, Fintype.sum_option, h00, h0t, hS, hDsym, hsym, B]
  have habn (a b : ι) : covDerivative h E (some a) (some b) none x =
      D (some a) (B b) x + secondForm h x a b * A x -
        ∑ k, spatialSymbol h k a b x * B k x := by
    simp [covDerivative, Fintype.sum_option, hK, ht0, hΓ, hS', hzero, A, B]
    ring
  have habi (a b i : ι) : covDerivative h E (some a) (some b) (some i) x =
      secondForm h x a b * B i x + secondForm h x a i * B b x := by
    simp [covDerivative, Fintype.sum_option, hK, hΓ, hDzero, hsym, hzero, B, add_comm]
  have hd (j : Option ι) : divergence h E j x = covDerivative h E none none j x +
      ∑ a, ∑ b, (h x)⁻¹ b a * covDerivative h E (some a) (some b) j x := by
    have hi : (gaussian h x)⁻¹ = block ((h x)⁻¹) := block_inv _ hp.self_of_nhds
    simp [divergence, hi, Fintype.sum_option, block]
  have hmean (z : ℝ) :
      (∑ a, ∑ b, (h x)⁻¹ b a * (secondForm h x a b * z)) = mean h x * z := by
    simp only [mean, shape, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_comm
  have hshape (i : ι) :
      (∑ a, ∑ b, (h x)⁻¹ b a * (secondForm h x a i * B b x)) =
        ∑ b, shape h x b i * B b x := by
    rw [Finset.sum_comm]
    simp [shape, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  have he₀ := hb none
  rw [hd, hnn, htrace] at he₀
  simp_rw [habn, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hmean] at he₀
  refine ⟨?_, fun i => ?_⟩
  · simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith only [he₀]
  · have he := hb (some i)
    rw [hd, hni, htrace] at he
    simp_rw [habi, mul_add, Finset.sum_add_distrib, hmean, hshape] at he
    linarith only [he]

omit [DecidableEq ι] in
private theorem analytic_sum {κ : Type*} {f : κ → Space ι → ℝ} {x : Space ι}
    (s : Finset κ) (hf : ∀ k, AnalyticAt ℝ (f k) x) :
    AnalyticAt ℝ (fun y => ∑ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (v := (0 : ℝ)) (x := x))
  | insert a s hs ih => simp only [Finset.sum_insert hs]; exact (hf a).add ih

private theorem jet_sum {κ : Type*} {f : κ → Space ι → ℝ} {O : Set (Space ι)}
    {n : ℕ} (s : Finset κ) (hf : ∀ k, AnalyticOnNhd ℝ (f k) O)
    (hz : ∀ k, SliceZero O n (f k)) : SliceZero O n (fun y => ∑ k ∈ s, f k y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₀ (k : ℕ) : timeJet k (fun _ : Space ι => (0 : ℝ)) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [time_succ, ih]
        exact D_const none 0
    simp only [Finset.sum_empty]
    intro k _ x _ _
    simp [h₀]
  | insert a s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (hz a).add (hf a) (fun x hx => analytic_sum s (fun k => hf k x hx)) ih

private theorem analytic_gaussian_symbol {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (k a b : Option ι) : AnalyticAt ℝ (Γ h k a b) x := by
  have hg (i j : Option ι) : AnalyticAt ℝ (fun y => gaussian h y i j) x := by
    cases i <;> cases j <;> first | exact analyticAt_const | exact ha _ _
  have hd : (gaussian h x).det ≠ 0 := ne_of_gt (block_posDef _ hp.self_of_nhds).det_pos
  unfold Γ christoffelEntry
  exact (analytic_sum Finset.univ fun l =>
    (EinsteinConstraintNormalForm.analytic_inverse_entry hg hd k l).mul
      (((partial_analytic (hg b l) a).add (partial_analytic (hg a l) b)).sub
        (partial_analytic (hg a b) l))).div analyticAt_const (by norm_num)

theorem analytic_defect {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ i j, ∀ᶠ y in 𝓝 x, AnalyticAt ℝ (fun z => h z i j) y)
    (lam : ℝ) (i j : Option ι) :
    AnalyticAt ℝ (fun y => defect h y lam i j) x := by
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y := by
    simpa only [Filter.eventually_all] using ha
  have hs (a b c : Option ι) := analytic_gaussian_symbol hp hAll.self_of_nhds a b c
  have hg : AnalyticAt ℝ (fun y => gaussian h y i j) x := by
    cases i <;> cases j <;> first | exact analyticAt_const | exact hAll.self_of_nhds _ _
  refine ((analytic_sum Finset.univ fun a =>
    ((partial_analytic (hs a i j) a).sub (partial_analytic (hs a a j) i)).add
      (analytic_sum Finset.univ fun k =>
        ((hs a a k).mul (hs k i j)).sub ((hs a i k).mul (hs k a j)))).sub
    ((analyticAt_const (v := lam)).mul hg)).congr ?_
  filter_upwards [hp, hAll] with y hy hya
  simp only [defect, gaussian_ricci_formula hy (fun a b => (hya a b).contDiffAt) i j,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply]

/-- The actual analytic Gaussian metric satisfies the contracted Bianchi
identity for its Einstein defect. -/
theorem gaussian_contracted_bianchi {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (lam : ℝ) : ContractedBianchiAt h (fun y => defect h y lam) x := by
  let g := gaussian h
  let C := connection g
  let F (y : Space ι) : Mat (Option ι) := fun i j => ricci g y (axis i) (axis j)
  let E (y : Space ι) : Mat (Option ι) := fun i j => defect h y lam i j
  have hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef := hp.mono fun y hy => block_posDef _ hy
  have hu := hpos.mono fun _ hy => isUnit_iff_ne_zero.mpr (ne_of_gt hy.det_pos)
  have hga : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => g z i j) y := ha.mono fun _ hy i j => by
    cases i <;> cases j <;> first | exact analyticAt_const | exact hy _ _
  have hg : EntryDiff g x := fun i j => (hga.self_of_nhds i j).differentiableAt
  have hI : EntryDiff (fun y => (g y)⁻¹) x := fun i j =>
    (EinsteinConstraintNormalForm.analytic_inverse_entry hga.self_of_nhds
      (ne_of_gt hpos.self_of_nhds.det_pos) i j).differentiableAt
  have hEa (i j : Option ι) := analytic_defect hp (fun a b => ha.mono fun _ hy => hy a b) lam i j
  have hE : EntryDiff E x := fun i j => (hEa i j).differentiableAt
  have hF : EntryDiff F x := fun i j =>
    (show DifferentiableAt ℝ (fun y => defect h y 0 i j) x from
      (analytic_defect hp (fun a b => ha.mono fun _ hy => hy a b) 0 i j).differentiableAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [defect, F, g])
  have hs' (y : Space ι) (hy : (g y).PosDef) (i j : Option ι) : g y i j = g y j i := by
    simpa using congrFun (congrFun hy.1 j) i
  have hc (m : Option ι) : matrixD m g x = (C m x)ᵀ * g x + g x * C m x := by
    ext i j
    have he := metricChristoffel_compatible_entries hpos.self_of_nhds
      (fun i j => hpos.mono fun y hy => hs' y hy i j) m i j
    change D m (fun y => g y i j) x = _ at he
    simp only [matrixD, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, C, connection]
    rw [he]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hs' x hpos.self_of_nhds k j, mul_comm]
  have ht (i j k : Option ι) : C i x k j = C j x k i := by
    unfold C connection christoffelEntry
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    have hh : metricPartial g l i j x = metricPartial g l j i x :=
      (D_congr l (hpos.mono fun y hy => hs' y hy i j)).self_of_nhds
    rw [hh, add_comm (metricPartial g i j l x)]
  have hC (i k l : Option ι) : ContDiffAt ℝ 2 (fun y => C i y k l) x :=
    christoffelEntry_contDiffAt_succ hpos.self_of_nhds (fun a b => (hga.self_of_nhds a b).contDiffAt) k i l
  have hR (i j : Option ι) : EntryDiff (curvature C i j) x := by
    intro a b
    change DifferentiableAt ℝ (fun y => D i (fun z => C j z a b) y -
      D j (fun z => C i z a b) y + ∑ k, C i y a k * C j y k b -
        ∑ k, C j y a k * C i y k b) x
    have hd (i a b : Option ι) := (hC i a b).differentiableAt (by norm_num)
    exact (((D_diff i (hC j a b)).sub (D_diff j (hC i a b))).add
      (DifferentiableAt.sum fun k _ => (hd i a k).mul (hd j k b))).sub
      (DifferentiableAt.sum fun k _ => (hd j a k).mul (hd i k b))
  have hsk : ∀ᶠ y in 𝓝 x, ∀ i j,
      g y * curvature C i j y + (curvature C i j y)ᵀ * g y = 0 := by
    have he : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, (g z).PosDef := hpos.eventually_nhds
    filter_upwards [he, hga] with y hpy hay
    exact EinsteinGaussianEvolution.coordinate_curvature_metric_skew hpy (fun a b => (hay a b).contDiffAt)
  have htrace : ∀ᶠ y in 𝓝 x, ∀ j b, F y j b = ∑ a, curvature C a j y a b := by
    filter_upwards [hpos, hga] with y hy hay j b
    have hD := (metricChristoffel_contDiffAt hy (fun a b => (hay a b).contDiffAt)).differentiableAt (by norm_num)
    exact Finset.sum_congr rfl fun a _ => (curvature_apply hD a j b a).symm
  have hsym : ∀ᶠ y in 𝓝 x, (F y)ᵀ = F y := by
    filter_upwards [hpos.eventually_nhds, hga] with y hy hay
    ext i j
    exact EinsteinGaussianEvolution.ricci_symm hy (fun a b => (hay a b).contDiffAt) j i
  have hInvSym : ((g x)⁻¹)ᵀ = (g x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact hs' x hpos.self_of_nhds j i
  let T (m i j : Option ι) := CoordinateBianchi.covCurvature C m i j x
  have hTS (m i j : Option ι) : T m i j * (g x)⁻¹ = -((g x)⁻¹ * (T m i j)ᵀ) := by
    have hL := congrArg (fun M : Mat (Option ι) => (g x)⁻¹ * M * (g x)⁻¹)
      (CoordinateBianchi.covCurvature_metric_skew C g hg hR hc hsk m i j)
    change (g x)⁻¹ * (g x * T m i j + (T m i j)ᵀ * g x) * (g x)⁻¹ =
      (g x)⁻¹ * 0 * (g x)⁻¹ at hL
    rw [mul_add, add_mul, ← mul_assoc (g x)⁻¹ (g x),
      Matrix.nonsing_inv_mul _ hu.self_of_nhds, one_mul, mul_assoc (g x)⁻¹ ((T m i j)ᵀ * g x),
      mul_assoc (T m i j)ᵀ (g x), Matrix.mul_nonsing_inv _ hu.self_of_nhds,
      mul_one, mul_zero, zero_mul] at hL
    exact eq_neg_of_add_eq_zero_left hL
  have hEF (m : Option ι) : CoordinateBianchi.covTwo C E m x = CoordinateBianchi.covTwo C F m x :=
    CoordinateBianchi.covTwo_sub_const_mul_metric C g F hg hF m (hc m) lam
  have hcd (m b j : Option ι) :
      covDerivative h E m b j x = CoordinateBianchi.covTwo C E m x b j := by
    simp only [covDerivative, CoordinateBianchi.covTwo, matrixD, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, connection, C, g, Γ, Finset.sum_add_distrib]
    have he : (∑ k, christoffelEntry (gaussian h) k m j x * E x b k) =
        ∑ k, E x b k * christoffelEntry (gaussian h) k m j x :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [he]
    ring
  intro j
  have he := CoordinateBianchi.double_contraction T (fun m => CoordinateBianchi.covTwo C F m x)
    (g x)⁻¹ hInvSym (CoordinateBianchi.differential_bianchi hC ht)
    (fun m i j => CoordinateBianchi.covCurvature_swap C m i j x) hTS
    (CoordinateBianchi.trace_covCurvature C F htrace hR)
    (fun m a b => congrFun (congrFun (CoordinateBianchi.covTwo_symm C F hsym m) b) a) j
  simp_rw [← hEF] at he
  have hscalar := CoordinateBianchi.derivative_metric_trace C g E hg hE hI hu j (hc j)
  change divergence h E j x = (1 / 2) * D j (fun y => ((g y)⁻¹ * E y).trace) x
  rw [hscalar]
  unfold divergence
  simp_rw [hcd]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at *
  have hh : (∑ i, ∑ b, (g x)⁻¹ i b * CoordinateBianchi.covTwo C E j x b i) =
      ∑ i, ∑ b, (g x)⁻¹ b i * CoordinateBianchi.covTwo C E j x i b :=
    Finset.sum_comm
  rw [hh]
  linarith only [he]

private theorem homogeneous_defects {h : SpatialMetric ι} {E : Space ι → Mat (Option ι)}
    {r : ℝ} (hr : 0 < r) (hp : ∀ x ∈ Metric.ball 0 r, (h x).PosDef)
    (ha : ∀ i j, AnalyticOnNhd ℝ (fun y => h y i j) (Metric.ball 0 r))
    (he : ∀ i j, AnalyticOnNhd ℝ (fun y => E y i j) (Metric.ball 0 r))
    (hz : ∀ x ∈ Metric.ball 0 r, ∀ a b, E x (some a) (some b) = 0)
    (hs : ∀ x ∈ Metric.ball 0 r, ∀ i, E x none (some i) = E x (some i) none)
    (hb : ∀ x ∈ Metric.ball 0 r, ContractedBianchiAt h E x)
    (hi : ∀ (i : Option ι) x, x ∈ Metric.ball 0 r → x none = 0 → E x i none = 0) :
    ∀ (i : Option ι) x, x ∈ Metric.ball 0 r → E x i none = 0 := by
  let O : Set (Space ι) := Metric.ball 0 r
  let u (i : Option ι) (y : Space ι) := E y i none
  let m := mean h
  let v (a b : ι) (y : Space ι) := (h y)⁻¹ b a
  let c (a b k : ι) := spatialSymbol h k a b
  have hu (i : Option ι) : AnalyticOnNhd ℝ (u i) O := he i none
  have hv (a b : ι) : AnalyticOnNhd ℝ (v a b) O := fun x hx =>
    EinsteinConstraintNormalForm.analytic_inverse_entry
      (fun i j => ha i j x hx) (ne_of_gt (hp x hx).det_pos) b a
  have hm : AnalyticOnNhd ℝ m O := fun x hx => by
    unfold m mean shape
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, secondForm]
    exact analytic_sum Finset.univ fun b => analytic_sum Finset.univ fun a =>
      (hv a b x hx).mul ((partial_analytic (ha a b x hx) none).div analyticAt_const (by norm_num))
  have hc (a b k : ι) : AnalyticOnNhd ℝ (c a b k) O := fun x hx => by
    unfold c spatialSymbol
    exact (analytic_sum Finset.univ fun l => (hv l k x hx).mul
      (((partial_analytic (ha b l x hx) (some a)).add
        (partial_analytic (ha a l x hx) (some b))).sub
        (partial_analytic (ha a b x hx) (some l)))).div analyticAt_const (by norm_num)
  have hC (a : ℝ) : AnalyticOnNhd ℝ (fun _ : Space ι => a) O := fun _ _ => analyticAt_const
  have hnear (x : Space ι) (hx : x ∈ O) : ∀ᶠ y in 𝓝 x, y ∈ O := Metric.isOpen_ball.mem_nhds hx
  have hcompat (x : Space ι) (hx : x ∈ O) :=
    gaussian_reduction ((hnear x hx).mono (fun y hy => hp y hy))
      ((hnear x hx).mono (fun y hy => hz y hy))
      ((hnear x hx).mono (fun y hy => hs y hy)) (hb x hx)
  apply zero_of_homogeneous hr u hu hi
  intro n hjet j
  cases j with
  | none =>
    have hD (a b : ι) := (hjet (some b)).spatial Metric.isOpen_ball (hu _) a
    have hda (a b : ι) : AnalyticOnNhd ℝ (D (some a) (u (some b))) O :=
      fun x hx => partial_analytic (hu _ x hx) _
    let q (a b : ι) (y : Space ι) := ∑ k, (-c a b k y) * u (some k) y
    have hqa (a b : ι) : AnalyticOnNhd ℝ (q a b) O := fun x hx =>
      analytic_sum Finset.univ fun k => ((hc a b k x hx).neg).mul (hu _ x hx)
    have hq (a b : ι) : SliceZero O n (q a b) := jet_sum Finset.univ
      (fun k x hx => ((hc a b k x hx).neg).mul (hu _ x hx))
      (fun k => (hjet (some k)).mul (fun x hx => (hc a b k x hx).neg) (hu _))
    let d (a b : ι) (y : Space ι) := v a b y * (D (some a) (u (some b)) y + q a b y)
    have hda' (a b : ι) : AnalyticOnNhd ℝ (d a b) O := fun x hx =>
      (hv a b x hx).mul ((hda a b x hx).add (hqa a b x hx))
    have hd (a b : ι) : SliceZero O n (d a b) :=
      ((hD a b).add (hda a b) (hqa a b) (hq a b)).mul (hv a b) (fun x hx =>
        (hda a b x hx).add (hqa a b x hx))
    have hdiv := jet_sum Finset.univ
      (fun a x hx => analytic_sum Finset.univ (fun b => hda' a b x hx))
      (fun a => jet_sum Finset.univ (hda' a) (hd a))
    have hdiva : AnalyticOnNhd ℝ (fun y => ∑ a, ∑ b, d a b y) O := fun x hx =>
      analytic_sum Finset.univ (fun a => analytic_sum Finset.univ (fun b => hda' a b x hx))
    have hmul := (hjet none).mul hm (hu none)
    have hmula : AnalyticOnNhd ℝ (fun y => m y * u none y) O := fun x hx =>
      (hm x hx).mul (hu none x hx)
    exact ((hmul.add hmula hdiva hdiv).mul (hC (-2)) (fun x hx =>
      (hmula x hx).add (hdiva x hx))).congr Metric.isOpen_ball (by
        intro x hx
        simpa [q, d, v, c, m, u, sub_eq_add_neg, ← Finset.sum_neg_distrib] using (hcompat x hx).1.symm)
  | some i =>
    have hD := (hjet none).spatial Metric.isOpen_ball (hu none) i
    have hda : AnalyticOnNhd ℝ (D (some i) (u none)) O :=
      fun x hx => partial_analytic (hu none x hx) _
    have hl := hD.mul (hC (1 / 2)) hda
    have hra : AnalyticOnNhd ℝ (fun y => -m y) O := fun x hx => (hm x hx).neg
    have hh := (hjet (some i)).mul hra (hu _)
    exact (hl.add (fun x hx => (hC (1 / 2) x hx).mul (hda x hx))
      (fun x hx => (hra x hx).mul (hu _ x hx)) hh).congr Metric.isOpen_ball (by
        intro x hx
        simpa [sub_eq_add_neg, m, u] using (hcompat x hx).2 i |>.symm)


/-- A Gaussian solution
of the tangential Einstein equations with vanishing Hamiltonian and
momentum data is Einstein throughout the analytic ball. -/
theorem propagate_initial_constraints {h : SpatialMetric ι} {r lam : ℝ}
    (hr : 0 < r) (hp : ∀ x ∈ Metric.ball 0 r, (h x).PosDef)
    (ha : ∀ i j, AnalyticOnNhd ℝ (fun y => h y i j) (Metric.ball 0 r))
    (ht : ∀ x ∈ Metric.ball 0 r, ∀ i j, defect h x lam (some i) (some j) = 0)
    (hH : ∀ x ∈ Metric.ball 0 r, x none = 0 →
      spatialScalar h x + squareNorm h x - mean h x ^ 2 -
        ((Fintype.card ι : ℝ) - 1) * lam = 0)
    (hM : ∀ x ∈ Metric.ball 0 r, x none = 0 → ∀ i, momentum h x i = 0) :
    ∀ x ∈ Metric.ball 0 r, defect h x lam = 0 := by
  let B : Set (Space ι) := Metric.ball 0 r
  let E (y : Space ι) := defect h y lam
  have hnear (x : Space ι) (hx : x ∈ B) : ∀ᶠ y in 𝓝 x, y ∈ B :=
    Metric.isOpen_ball.mem_nhds hx
  have hp' (x : Space ι) (hx : x ∈ B) : ∀ᶠ y in 𝓝 x, (h y).PosDef :=
    (hnear x hx).mono fun y hy => hp y hy
  have hsm (x : Space ι) (hx : x ∈ B) (i j : ι) :
      ContDiffAt ℝ 2 (fun y => h y i j) x := (ha i j x hx).contDiffAt
  have haE (i j : Option ι) : AnalyticOnNhd ℝ (fun y => E y i j) B := fun x hx =>
    analytic_defect (hp' x hx) (fun a b => (hnear x hx).mono fun y hy => ha a b y hy) lam i j
  have hsym (x : Space ι) (hx : x ∈ B) (i : ι) : E x none (some i) = E x (some i) none := by
    unfold E defect
    rw [EinsteinGaussianEvolution.ricci_symm (g := gaussian h)
      ((hp' x hx).mono fun y hy => block_posDef _ hy) (gaussian_smooth (hsm x hx)) none (some i)]
    rfl
  have hi (i : Option ι) (x : Space ι) (hx : x ∈ B) (hx0 : x none = 0) : E x i none = 0 := by
    cases i with
    | none =>
      have hh := hamiltonian_eq_defect (hp' x hx) (hsm x hx) lam
      have htr := trace_eq_normal (E := E) (hp x hx) (ht x hx)
      change metricTrace (gaussian h x) (defect h x lam) = _ at htr
      rw [hH x hx hx0, htr] at hh
      change defect h x lam none none - 2 * defect h x lam none none = 0 at hh
      change defect h x lam none none = 0
      linarith only [hh]
    | some i => exact (momentum_eq_defect (hp' x hx) (hsm x hx) lam i).symm.trans (hM x hx hx0 i)
  have hb (x : Space ι) (hx : x ∈ B) :=
    gaussian_contracted_bianchi (hp' x hx) ((hnear x hx).mono fun y hy i j => ha i j y hy) lam
  have hdone := homogeneous_defects hr hp ha haE ht hsym hb hi
  intro x hx
  ext i j
  cases i with
  | none =>
    cases j with
    | none => exact hdone none x hx
    | some j => exact (hsym x hx j).trans (hdone (some j) x hx)
  | some i =>
    cases j with
    | none => exact hdone (some i) x hx
    | some j => exact ht x hx i j

open EinsteinGaussianEvolution in
/-- Constraint propagation on the common spatial and parameter ball
of `solve_evolution`. Initial constraints are evaluated in each physical
slice with its parameter fixed. -/
theorem propagate_evolution {p : ℕ} {lam r : ℝ} (hr : 0 < r) (h : Joint p → Mat Spatial)
    (hp : ∀ y ∈ Metric.ball 0 r, (h y).PosDef)
    (ha : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (ht : ∀ (θ : Coords (Fin p)) (x : Space Spatial), atParameter θ x ∈ Metric.ball 0 r →
      ∀ i j, ricci (gaussian (h ∘ atParameter θ)) x (axis (some i)) (axis (some j)) =
        lam * h (atParameter θ x) i j)
    (hH : ∀ (θ : Coords (Fin p)) (x : Space Spatial), atParameter θ x ∈ Metric.ball 0 r →
      x none = 0 → spatialScalar (h ∘ atParameter θ) x + squareNorm (h ∘ atParameter θ) x -
        mean (h ∘ atParameter θ) x ^ 2 - 2 * lam = 0)
    (hM : ∀ (θ : Coords (Fin p)) (x : Space Spatial), atParameter θ x ∈ Metric.ball 0 r →
      x none = 0 → ∀ i, momentum (h ∘ atParameter θ) x i = 0) :
    ∀ (θ : Coords (Fin p)) (x : Space Spatial), atParameter θ x ∈ Metric.ball 0 r →
      defect (h ∘ atParameter θ) x lam = 0 := by
  intro θ x hx
  obtain ⟨hxb, hθ⟩ := (atParameter_mem_ball hr).mp hx
  have hmem (y : Space Spatial) (hy : y ∈ Metric.ball 0 r) :=
    (atParameter_mem_ball hr).mpr ⟨hy, hθ⟩
  refine propagate_initial_constraints hr (fun y hy => hp _ (hmem y hy))
    (fun i j y hy => (ha _ (hmem y hy) i j).comp (atParameter_analytic θ y))
    (fun y hy i j => sub_eq_zero.mpr (ht θ y (hmem y hy) i j)) ?_
    (fun y hy => hM θ y (hmem y hy)) x hxb
  intro y hy ht₀
  norm_num [Spatial] at *
  exact hH θ y (hmem y hy) ht₀

end KKM.EinsteinConstraintPropagation

#print axioms KKM.EinsteinConstraintPropagation.gaussian_contracted_bianchi
#print axioms KKM.EinsteinConstraintPropagation.gaussian_reduction
#print axioms KKM.EinsteinConstraintPropagation.propagate_initial_constraints

#print axioms KKM.EinsteinConstraintPropagation.propagate_evolution
