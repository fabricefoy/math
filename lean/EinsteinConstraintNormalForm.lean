import EinsteinConstraintSymbol
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The off-base principal matrix of the Gaussian constraint system and its
analytic inverse near the identity spatial metric. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinConstraintNormalForm

open CoordinateMetricJet EinsteinConstraintSymbol

abbrev Coefficients := Matrix I I ℝ
abbrev Unknown := Fin 4 → ℝ

/-- Contract the principal curvature term using two copies of the inverse metric. -/
noncomputable def scalarPrincipal (G : Coefficients) (H : MetricHessian) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * curvatureFromSecond H a b c d

/-- Derivative terms in the momentum equation, with (G=h^{-1}). -/
noncomputable def momentumPrincipal (G : Coefficients) (L : TensorFirst) (i : I) : ℝ :=
  ∑ a, ∑ b, G a b * (L a b i - L i a b)

private theorem scalarPrincipal_one (H : MetricHessian) :
    scalarPrincipal 1 H = scalarPart H := by
  unfold scalarPrincipal scalarPart
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [Fin.sum_univ_three, Matrix.one_apply, curvatureFromSecond]

private theorem momentumPrincipal_one (L : TensorFirst)
    (hs : ∀ a b i, L a b i = L a i b) (i : I) :
    momentumPrincipal 1 L i = momentumPart L i := by
  unfold momentumPrincipal momentumPart
  apply Finset.sum_congr rfl
  intro a _
  fin_cases a <;> simp (disch := decide) [Fin.sum_univ_three, Matrix.one_apply, hs _ _ i]

private theorem momentumNormal_symm (q : I → ℝ) (a b i : I) :
    momentumNormal q a b i = momentumNormal q a i b := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> rfl

/-- The four varied derivatives are (u_{ss},(q_1)_s,(q_2)_s,(q_3)_s). -/
noncomputable def normalPrincipal (G : Coefficients) : Unknown →ₗ[ℝ] Unknown where
  toFun z := Fin.cons (scalarPrincipal G (scalarNormal (z 0)))
    (momentumPrincipal G (momentumNormal (fun i => z i.succ)))
  map_add' z w := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero, Pi.add_apply, scalarPrincipal, curvatureFromSecond,
        scalarNormal, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    · simp only [Fin.cons_succ, Pi.add_apply, momentumPrincipal, momentumNormal]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      fin_cases a <;> fin_cases b <;> fin_cases k <;> simp <;> ring
  map_smul' t z := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        scalarPrincipal, curvatureFromSecond, scalarNormal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        momentumPrincipal, momentumNormal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      fin_cases a <;> fin_cases b <;> fin_cases k <;> simp <;> ring

noncomputable def normalMatrix (G : Coefficients) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => normalPrincipal G (axis j) i

theorem normalMatrix_mulVec (G : Coefficients) (z : Unknown) :
    normalMatrix G *ᵥ z = normalPrincipal G z := by
  have h : (∑ j, z j • (axis j : Unknown)) = z := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  funext i
  conv_rhs => rw [← h]
  simp only [map_sum, map_smul, normalMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem normalMatrix_one :
    normalMatrix 1 = Matrix.diagonal ![(-1 : ℝ),-1,1,1] := by
  ext i j
  have hs (z : Unknown) : normalPrincipal 1 z =
      Fin.cons (-(z 0)) ![-(z 1), z 2, z 3] := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change scalarPrincipal 1 (scalarNormal (z 0)) = -(z 0)
      rw [scalarPrincipal_one, scalar_normal_coefficient]
    · change momentumPrincipal 1 (momentumNormal (fun i => z i.succ)) k =
          (![-z 1,z 2,z 3] : I → ℝ) k
      rw [momentumPrincipal_one _ (momentumNormal_symm _)]
      rw [momentum_normal_coefficients]
      rfl
  rw [normalMatrix, hs]
  fin_cases i <;> fin_cases j <;> simp (disch := decide) [axis, Matrix.diagonal_apply, Pi.single_apply,
    Fin.cons] <;> rfl

theorem normalMatrix_det_one : (normalMatrix 1).det = 1 := by
  rw [normalMatrix_one, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

theorem analytic_normalMatrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coefficients} {x : E} (hG : ∀ a b, AnalyticAt ℝ (fun y => G y a b) x)
    (i j : Fin 4) : AnalyticAt ℝ (fun y => normalMatrix (G y) i j) x := by
  refine Fin.cases ?_ (fun k => ?_) i
  · change AnalyticAt ℝ (fun y => scalarPrincipal (G y) (scalarNormal (axis j 0))) x
    exact Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      Finset.analyticAt_sum Finset.univ fun c _ => Finset.analyticAt_sum Finset.univ fun d _ =>
        ((hG a c).mul (hG b d)).mul analyticAt_const
  · change AnalyticAt ℝ (fun y => momentumPrincipal (G y)
        (momentumNormal (fun i => axis j i.succ)) k) x
    exact Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      (hG a b).mul analyticAt_const

private theorem analytic_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Type*} [Fintype J] [DecidableEq J] {A : E → Matrix J J ℝ} {x : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) :
    AnalyticAt ℝ (fun y => (A y).det) x := by
  classical
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_sum Finset.univ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_prod Finset.univ fun i _ => hA (σ i) i)

theorem analytic_inverse_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Type*} [Fintype J] [DecidableEq J] {A : E → Matrix J J ℝ} {x : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) (hdet : (A x).det ≠ 0)
    (i j : J) : AnalyticAt ℝ (fun y => (A y)⁻¹ i j) x := by
  have ha : AnalyticAt ℝ (fun y => (A y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply analytic_det
    intro k l
    simp only [Matrix.updateRow_apply]
    split
    · exact analyticAt_const
    · exact hA k l
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((analytic_det hA).inv hdet).mul ha

/-- Solve the affine constraint equation for the four chosen normal derivatives. -/
noncomputable def solveNormal (G : Coefficients) (b : Unknown) : Unknown :=
  (normalMatrix G)⁻¹ *ᵥ (-b)

theorem normal_eq_iff {G : Coefficients} (hdet : (normalMatrix G).det ≠ 0)
    (b z : Unknown) : b + normalPrincipal G z = 0 ↔ z = solveNormal G b := by
  have hu := isUnit_iff_ne_zero.mpr hdet
  unfold solveNormal
  rw [← normalMatrix_mulVec]
  constructor
  · intro hz
    have h := congrArg (fun v => (normalMatrix G)⁻¹ *ᵥ v) (eq_neg_of_add_eq_zero_right hz)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using h
  · intro hz
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, add_neg_cancel]

theorem normal_det_nonzero_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coefficients} {x : E} (hG : ∀ a b, AnalyticAt ℝ (fun y => G y a b) x)
    (hI : G x = 1) : ∀ᶠ y in 𝓝 x, (normalMatrix (G y)).det ≠ 0 := by
  have ha := analytic_det (analytic_normalMatrix_entry hG)
  exact ha.continuousAt.eventually_ne (by simp [hI, normalMatrix_det_one])

theorem analytic_solveNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coefficients} {b : E → Unknown} {x : E}
    (hG : ∀ a c, AnalyticAt ℝ (fun y => G y a c) x)
    (hb : AnalyticAt ℝ b x) (hdet : (normalMatrix (G x)).det ≠ 0) :
    AnalyticAt ℝ (fun y => solveNormal (G y) (b y)) x := by
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ (fun y => ∑ j, (normalMatrix (G y))⁻¹ i j * -(b y j)) x
  exact Finset.analyticAt_sum Finset.univ fun j _ =>
    (analytic_inverse_entry (analytic_normalMatrix_entry hG) hdet i j).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).analyticAt _).comp hb).neg


open CoordinateRicci ShortGeodesicChart

noncomputable def loweredConnection (P : TensorFirst) (k i j : I) : ℝ :=
  (P i j k + P j i k - P k i j) / 2

noncomputable def jetConnection (G : Coefficients) (P : TensorFirst) (k i j : I) : ℝ :=
  ∑ l, G k l * loweredConnection P l i j

noncomputable def curvatureLower (G : Coefficients) (P : TensorFirst) (a b c d : I) : ℝ :=
  (∑ k, (loweredConnection P c a k - P a c k) * jetConnection G P k b d) -
    ∑ k, (loweredConnection P c b k - P b c k) * jetConnection G P k a d

noncomputable def scalarLower (G : Coefficients) (P : TensorFirst) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * curvatureLower G P a b c d

/-- The connection terms in (
abla_a K_{bi}-
abla_i K_{ab}). -/
noncomputable def covariantLower (G : Coefficients) (P : TensorFirst)
    (K : Coefficients) (a b i : I) : ℝ :=
  -(∑ k, (jetConnection G P k a b * K k i + jetConnection G P k a i * K b k)) +
     ∑ k, (jetConnection G P k i a * K k b + jetConnection G P k i b * K a k)

noncomputable def momentumLower (G : Coefficients) (P : TensorFirst)
    (K : Coefficients) (i : I) : ℝ :=
  ∑ a, ∑ b, G a b * covariantLower G P K a b i

noncomputable def algebraicScalar (G K : Coefficients) (lam : ℝ) : ℝ :=
  Matrix.trace ((G * K) * (G * K)) - Matrix.trace (G * K) ^ 2 - 2 * lam

/-- Intrinsic constraints on the initial slice, with the actual spatial
Ricci tensor and covariant derivative of the given second form. -/
noncomputable def spatialConstraints (h K : SpatialMetric) (x : Spatial) (lam : ℝ) : Unknown :=
  let G := (h x)⁻¹
  let nabla := fun a b i =>
    D a (fun y => K y b i) x -
      ∑ k, (christoffelEntry h k a b x * K x k i + christoffelEntry h k a i x * K x b k)
  Fin.cons
    ((∑ b, ∑ d, G b d * ricci h x (axis b) (axis d)) + algebraicScalar G (K x) lam)
    (fun i => ∑ a, ∑ b, G a b * (nabla a b i - nabla i a b))

private theorem jetConnection_eq (h : SpatialMetric) (x : Spatial) (k i j : I) :
    jetConnection (h x)⁻¹ (fun r a b => D r (fun y => h y a b) x) k i j =
      christoffelEntry h k i j x := by
  simp only [jetConnection, loweredConnection, christoffelEntry, ← Finset.sum_div, ← mul_div_assoc]
  rfl

private theorem ricci_contraction {h : SpatialMetric} {x : Spatial} (hp : (h x).PosDef)
    (b d : I) :
    ricci h x (axis b) (axis d) =
      ∑ a, ∑ c, (h x)⁻¹ a c * component h a b c d x := by
  unfold ricci
  apply Finset.sum_congr rfl
  intro a _
  let v := CoordinateCurvature.riemann (metricChristoffel h) x (axis a) (axis b) (axis d)
  have hc (c : I) : component h a b c d x = ((h x) *ᵥ v) c := by
    rw [component, metricPairing_eq_dotProduct, axis, single_dotProduct, one_mul]
  simp only [hc]
  change v a = ((h x)⁻¹ *ᵥ ((h x) *ᵥ v)) a
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (ne_of_gt hp.det_pos)), Matrix.one_mulVec]

private theorem scalar_reorder (G : Coefficients) (R : I → I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * R a b c d) =
      ∑ b, ∑ d, G b d * ∑ a, ∑ c, G a c * R a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hc (a : I) :
      (∑ c, ∑ d, G a c * G b d * R a b c d) =
        ∑ d, ∑ c, G a c * G b d * R a b c d := Finset.sum_comm
  simp only [hc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The affine residual left after splitting off the four selected derivatives. -/
noncomputable def residual (G K : Coefficients) (P L : TensorFirst)
    (H : MetricHessian) (lam : ℝ) : Unknown :=
  Fin.cons (scalarPrincipal G H + scalarLower G P + algebraicScalar G K lam)
    (fun i => momentumPrincipal G L i + momentumLower G P K i)

theorem spatialConstraints_eq_residual {h K : SpatialMetric} {x : Spatial}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) :
    spatialConstraints h K x lam = residual (h x)⁻¹ (K x)
      (fun r i j => D r (fun y => h y i j) x) (fun r i j => D r (fun y => K y i j) x)
      (metricSecondPart h x) lam := by
  let P : TensorFirst := fun r i j => D r (fun y => h y i j) x
  have hcurv (a b c d : I) :
      component h a b c d x = curvatureFromSecond (metricSecondPart h x) a b c d +
        curvatureLower (h x)⁻¹ P a b c d := by
    simpa only [curvatureLower, jetConnection_eq, loweredConnection, P] using
      component_eq_secondPart_add_firstOrder hp hs a b c d
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [spatialConstraints, residual, Fin.cons_zero]
    rw [show (∑ b, ∑ d, (h x)⁻¹ b d * ricci h x (axis b) (axis d)) =
        ∑ a, ∑ b, ∑ c, ∑ d, (h x)⁻¹ a c * (h x)⁻¹ b d * component h a b c d x by
      simp only [ricci_contraction hp.self_of_nhds]
      exact (scalar_reorder _ _).symm]
    simp only [hcurv, mul_add, Finset.sum_add_distrib, scalarPrincipal, scalarLower, P]
  · simp only [spatialConstraints, residual, Fin.cons_succ, momentumPrincipal, momentumLower]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [covariantLower, jetConnection_eq]
    ring

private theorem scalarPrincipal_add (G : Coefficients) (H J : MetricHessian) :
    scalarPrincipal G (H + J) = scalarPrincipal G H + scalarPrincipal G J := by
  simp only [scalarPrincipal, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp only [curvatureFromSecond, Pi.add_apply]
  ring

private theorem momentumPrincipal_add (G : Coefficients) (L M : TensorFirst) (i : I) :
    momentumPrincipal G (L + M) i = momentumPrincipal G L i + momentumPrincipal G M i := by
  simp only [momentumPrincipal, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.add_apply]
  ring

theorem residual_shift (G K : Coefficients) (P L : TensorFirst) (H : MetricHessian)
    (lam : ℝ) (z : Unknown) :
    residual G K P (L + momentumNormal (fun i => z i.succ)) (H + scalarNormal (z 0)) lam =
      residual G K P L H lam + normalPrincipal G z := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [residual, Fin.cons_zero, Pi.add_apply, scalarPrincipal_add]
    change _ = _ + scalarPrincipal G (scalarNormal (z 0))
    ring
  · simp only [residual, Fin.cons_succ, Pi.add_apply, momentumPrincipal_add]
    change _ = _ + momentumPrincipal G (momentumNormal (fun i => z i.succ)) i
    ring

/-- Once the unsolved jets are written as lower jets plus the chosen
normal slots, vanishing of the actual constraint residual is equivalent
to the explicit normal equation. -/
theorem spatialConstraints_normal_iff {h K : SpatialMetric} {x : Spatial}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ)
    {z : Unknown} {L : TensorFirst} {H : MetricHessian}
    (hL : (fun r i j => D r (fun y => K y i j) x) = L + momentumNormal (fun i => z i.succ))
    (hH : metricSecondPart h x = H + scalarNormal (z 0))
    (hinv : (normalMatrix (h x)⁻¹).det ≠ 0) :
    spatialConstraints h K x lam = 0 ↔
      z = solveNormal (h x)⁻¹
        (residual (h x)⁻¹ (K x) (fun r i j => D r (fun y => h y i j) x) L H lam) := by
  rw [spatialConstraints_eq_residual hp hs, hL, hH, residual_shift]
  exact normal_eq_iff hinv _ _


/-- The actual identities are rational in the metric entries and
polynomial in the remaining jets once the inverse metric is supplied. -/
theorem analytic_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G K : E → Coefficients} {P L : E → TensorFirst}
    {H : E → MetricHessian} {x : E}
    (hG : ∀ a b, AnalyticAt ℝ (fun y => G y a b) x)
    (hK : ∀ a b, AnalyticAt ℝ (fun y => K y a b) x)
    (hP : ∀ a b c, AnalyticAt ℝ (fun y => P y a b c) x)
    (hL : ∀ a b c, AnalyticAt ℝ (fun y => L y a b c) x)
    (hH : ∀ a b c d, AnalyticAt ℝ (fun y => H y a b c d) x) (lam : ℝ) :
    AnalyticAt ℝ (fun y => residual (G y) (K y) (P y) (L y) (H y) lam) x := by
  have hC (k i j : I) : AnalyticAt ℝ (fun y => loweredConnection (P y) k i j) x := by
    simpa only [loweredConnection, div_eq_mul_inv] using
      (((hP i j k).add (hP j i k)).sub (hP k i j)).mul
        (analyticAt_const (v := (2 : ℝ)⁻¹))
  have hΓ (k i j : I) : AnalyticAt ℝ (fun y => jetConnection (G y) (P y) k i j) x :=
    Finset.analyticAt_sum Finset.univ fun l _ => (hG k l).mul (hC l i j)
  have hR (a b c d : I) : AnalyticAt ℝ (fun y => curvatureLower (G y) (P y) a b c d) x :=
    (Finset.analyticAt_sum Finset.univ fun k _ =>
      ((hC c a k).sub (hP a c k)).mul (hΓ k b d)).sub
      (Finset.analyticAt_sum Finset.univ fun k _ =>
        ((hC c b k).sub (hP b c k)).mul (hΓ k a d))
  have hA (i j : I) : AnalyticAt ℝ (fun y => (G y * K y) i j) x :=
    Finset.analyticAt_sum Finset.univ fun k _ => (hG i k).mul (hK k j)
  have halg : AnalyticAt ℝ (fun y => algebraicScalar (G y) (K y) lam) x := by
    unfold algebraicScalar
    exact ((Finset.analyticAt_sum Finset.univ fun a _ =>
      Finset.analyticAt_sum Finset.univ fun b _ => (hA a b).mul (hA b a)).sub
      ((Finset.analyticAt_sum Finset.univ fun a _ => hA a a).pow 2)).sub analyticAt_const
  apply AnalyticAt.pi
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · change AnalyticAt ℝ (fun y => scalarPrincipal (G y) (H y) + scalarLower (G y) (P y) +
        algebraicScalar (G y) (K y) lam) x
    have hR₂ (a b c d : I) : AnalyticAt ℝ (fun y => curvatureFromSecond (H y) a b c d) x := by
      simpa only [curvatureFromSecond, div_eq_mul_inv] using
        ((((hH a d b c).sub (hH b d a c)).sub (hH a c b d)).add (hH b c a d)).mul
          (analyticAt_const (v := (2 : ℝ)⁻¹))
    exact ((Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      Finset.analyticAt_sum Finset.univ fun c _ => Finset.analyticAt_sum Finset.univ fun d _ =>
        ((hG a c).mul (hG b d)).mul (hR₂ a b c d)).add
      (Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
        Finset.analyticAt_sum Finset.univ fun c _ => Finset.analyticAt_sum Finset.univ fun d _ =>
          ((hG a c).mul (hG b d)).mul (hR a b c d))).add halg
  · change AnalyticAt ℝ (fun y => momentumPrincipal (G y) (L y) i +
        momentumLower (G y) (P y) (K y) i) x
    have hm (a b : I) : AnalyticAt ℝ (fun y => covariantLower (G y) (P y) (K y) a b i) x :=
      (Finset.analyticAt_sum Finset.univ fun k _ =>
        ((hΓ k a b).mul (hK k i)).add ((hΓ k a i).mul (hK b k))).neg.add
        (Finset.analyticAt_sum Finset.univ fun k _ =>
          ((hΓ k i a).mul (hK k b)).add ((hΓ k i b).mul (hK a k)))
    exact (Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      (hG a b).mul ((hL a b i).sub (hL i a b))).add
      (Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
        (hG a b).mul (hm a b))

end KKM.EinsteinConstraintNormalForm
