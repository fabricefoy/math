import EinsteinConstraintNormalForm
import EinsteinGaussianEquations

/-! Intrinsic Gaussian constraints and their solved normal symbol,
with two distinguished spatial directions and any finite set of others. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinHigherConstraintNormal

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart

/-- The solve direction is `none`. The other distinguished spatial
direction, for the metric unknown, is `some none`. -/
abbrev Spatial (κ : Type*) := Option (Option κ)
abbrev Coeff (κ : Type*) := Mat (Spatial κ)
abbrev First (κ : Type*) := Spatial κ → Spatial κ → Spatial κ → ℝ
abbrev Second (κ : Type*) := MetricSecondPart (Spatial κ)
abbrev Unknown (κ : Type*) := Option (Spatial κ) → ℝ

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Solved entries of the second form: the selected diagonal and
the symmetric row through the solve direction. -/
def momentumSlot : Spatial κ → Spatial κ → Option (Spatial κ)
  | none, some j => some (some j)
  | some i, none => some (some i)
  | some none, some none => some none
  | _, _ => none

omit [Fintype κ] [DecidableEq κ] in
theorem momentumSlot_comm (i j : Spatial κ) : momentumSlot i j = momentumSlot j i := by
  rcases i with _ | (_ | a) <;> rcases j with _ | (_ | b) <;> rfl

noncomputable def scalarNormal (u : ℝ) : Second κ := fun r s i j =>
  if r = none ∧ s = none ∧ i = some none ∧ j = some none then u else 0

def momentumNormal (q : Spatial κ → ℝ) : First κ := fun r i j =>
  r.elim ((momentumSlot i j).elim 0 q) (fun _ => 0)

noncomputable def scalarPrincipal (G : Coeff κ) (H : Second κ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * curvatureFromSecond H a b c d

noncomputable def momentumPrincipal (G : Coeff κ) (L : First κ) (i : Spatial κ) : ℝ :=
  ∑ a, ∑ b, G a b * (L a b i - L i a b)

private theorem scalarPrincipal_one (H : Second κ) :
    scalarPrincipal 1 H = ∑ a, ∑ b, curvatureFromSecond H a b a b := by
  unfold scalarPrincipal
  simp [Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

private theorem scalar_normal_coefficient (u : ℝ) :
    scalarPrincipal 1 (scalarNormal (κ := κ) u) = -u := by
  rw [scalarPrincipal_one]
  simp only [Fintype.sum_option]
  simp [curvatureFromSecond, scalarNormal, Fintype.sum_option]

private theorem momentumPrincipal_one (L : First κ) (i : Spatial κ) :
    momentumPrincipal 1 L i = ∑ a, (L a a i - L i a a) := by
  simp [momentumPrincipal, Matrix.one_apply, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]

private theorem momentum_normal_coefficients (q : Spatial κ → ℝ) (i : Spatial κ) :
    momentumPrincipal 1 (momentumNormal q) i = i.elim (-q none) (fun j => q (some j)) := by
  rw [momentumPrincipal_one]
  cases i <;> simp [momentumNormal, momentumSlot, Fintype.sum_option]

omit [Fintype κ] [DecidableEq κ] in
private theorem momentumNormal_add (q v : Spatial κ → ℝ) (r i j : Spatial κ) :
    momentumNormal (q + v) r i j = momentumNormal q r i j + momentumNormal v r i j := by
  cases r <;> cases h : momentumSlot i j <;> simp [momentumNormal, h]

omit [Fintype κ] [DecidableEq κ] in
private theorem momentumNormal_scale (t : ℝ) (q : Spatial κ → ℝ) (r i j : Spatial κ) :
    momentumNormal (t • q) r i j = t * momentumNormal q r i j := by
  cases r <;> cases h : momentumSlot i j <;> simp [momentumNormal, h]

/-- The principal operator on (u_{ss}) and the normal derivative
of each selected entry of the second form. -/
noncomputable def normalPrincipal (G : Coeff κ) : Unknown κ →ₗ[ℝ] Unknown κ where
  toFun z i := i.elim (scalarPrincipal G (scalarNormal (z none)))
    (momentumPrincipal G (momentumNormal (fun i => z (some i))))
  map_add' z w := by
    funext i
    cases i with
    | none =>
      simp only [Option.elim, Pi.add_apply, scalarPrincipal, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      simp only [curvatureFromSecond, scalarNormal]
      split_ifs <;> ring
    | some i =>
      simp only [Option.elim, Pi.add_apply, momentumPrincipal, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [show (fun j => z (some j) + w (some j)) = (fun j => z (some j)) + (fun j => w (some j)) from rfl]
      simp only [momentumNormal_add]
      ring
  map_smul' t z := by
    funext i
    cases i with
    | none =>
      simp only [Option.elim, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        scalarPrincipal, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      simp only [curvatureFromSecond, scalarNormal]
      split_ifs <;> ring
    | some i =>
      simp only [Option.elim, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        momentumPrincipal, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [show (fun j => t * z (some j)) = t • (fun j => z (some j)) from rfl]
      simp only [momentumNormal_scale]
      ring

noncomputable def normalMatrix (G : Coeff κ) : Matrix (Option (Spatial κ)) (Option (Spatial κ)) ℝ :=
  fun i j => normalPrincipal G (axis j) i

theorem normalMatrix_mulVec (G : Coeff κ) (z : Unknown κ) :
    normalMatrix G *ᵥ z = normalPrincipal G z := by
  have hz : (∑ j, z j • (axis j : Unknown κ)) = z := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  funext i
  conv_rhs => rw [← hz]
  simp only [map_sum, map_smul, normalMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The scalar and normal-momentum rows have sign (-1).
Every other momentum row has sign (+1). -/
noncomputable def normalSign : Option (Spatial κ) → ℝ
  | none | some none => -1
  | some (some _) => 1

theorem normalMatrix_one :
    normalMatrix (1 : Coeff κ) = Matrix.diagonal (normalSign : Option (Spatial κ) → ℝ) := by
  ext i j
  change (i.elim (scalarPrincipal 1 (scalarNormal (axis j none)))
    (momentumPrincipal 1 (momentumNormal (fun k => axis j (some k))))) =
      (Matrix.diagonal normalSign) i j
  rcases i with _ | (_ | i)
  · by_cases h : j = none <;> simp [scalar_normal_coefficient, normalSign, axis, Pi.single_apply,
      Matrix.diagonal_apply, eq_comm, h]
  · rw [Option.elim_some, momentum_normal_coefficients]
    by_cases h : j = some none <;> simp [normalSign, axis, Pi.single_apply, Matrix.diagonal_apply, eq_comm, h]
  · rw [Option.elim_some, momentum_normal_coefficients]
    simp [normalSign, axis, Pi.single_apply, Matrix.diagonal_apply, eq_comm]

theorem normalMatrix_det_one :
    (normalMatrix (1 : Coeff κ)).det = 1 := by
  rw [normalMatrix_one, Matrix.det_diagonal]
  simp [normalSign, Fintype.prod_option]

theorem analytic_normalMatrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coeff κ} {x : E} (hG : ∀ a b, AnalyticAt ℝ (fun y => G y a b) x)
    (i j : Option (Spatial κ)) : AnalyticAt ℝ (fun y => normalMatrix (G y) i j) x := by
  cases i with
  | none =>
    exact Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      Finset.analyticAt_sum Finset.univ fun c _ => Finset.analyticAt_sum Finset.univ fun d _ =>
        ((hG a c).mul (hG b d)).mul analyticAt_const
  | some i =>
    exact Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      (hG a b).mul analyticAt_const

noncomputable def solveNormal (G : Coeff κ) (b : Unknown κ) : Unknown κ :=
  (normalMatrix G)⁻¹ *ᵥ (-b)

theorem solveNormal_spec {G : Coeff κ} (hdet : (normalMatrix G).det ≠ 0) (b : Unknown κ) :
    b + normalPrincipal G (solveNormal G b) = 0 := by
  rw [← normalMatrix_mulVec, solveNormal, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec, add_neg_cancel]

theorem normal_det_nonzero_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coeff κ} {x : E} (hG : ∀ a b, AnalyticAt ℝ (fun y => G y a b) x)
    (hI : G x = 1) : ∀ᶠ y in 𝓝 x, (normalMatrix (G y)).det ≠ 0 := by
  have ha : AnalyticAt ℝ (fun y => (normalMatrix (G y)).det) x := by
    simp only [Matrix.det_apply']
    exact Finset.analyticAt_sum Finset.univ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_prod Finset.univ fun i _ => analytic_normalMatrix_entry hG (σ i) i)
  exact ha.continuousAt.eventually_ne (by simp [hI, normalMatrix_det_one])

theorem analytic_solveNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Coeff κ} {b : E → Unknown κ} {x : E}
    (hG : ∀ a c, AnalyticAt ℝ (fun y => G y a c) x)
    (hb : AnalyticAt ℝ b x) (hdet : (normalMatrix (G x)).det ≠ 0) :
    AnalyticAt ℝ (fun y => solveNormal (G y) (b y)) x := by
  refine AnalyticAt.pi fun i => ?_
  change AnalyticAt ℝ (fun y => ∑ j, (normalMatrix (G y))⁻¹ i j * -(b y j)) x
  exact Finset.analyticAt_sum Finset.univ fun j _ =>
    (EinsteinConstraintNormalForm.analytic_inverse_entry (analytic_normalMatrix_entry hG) hdet i j).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Spatial κ) => ℝ) j).analyticAt _).comp hb).neg

private def fiveRows : Fin 5 ≃ Option (Spatial (Fin 2)) :=
  (finSuccEquiv 4).trans (Equiv.optionCongr
    ((finSuccEquiv 3).trans (Equiv.optionCongr (finSuccEquiv 2))))

/-- The dimension-five normal symbol in the scalar, normal-momentum,
then tangential-momentum row order. -/
theorem normalMatrix_five :
    (normalMatrix (1 : Coeff (Fin 2))).submatrix fiveRows fiveRows =
      Matrix.diagonal ![(-1 : ℝ), -1, 1, 1, 1] := by
  rw [normalMatrix_one]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  split
  · next hij =>
    subst j
    fin_cases i <;> rfl
  · rfl

/-- In ambient dimension five the scalar target is (3lambda), as
obtained from the trace of the actual Gaussian Einstein defect. -/
theorem hamiltonian_five {h : EinsteinGaussianEquations.SpatialMetric (Spatial (Fin 2))}
    {x : EinsteinGaussianEquations.Space (Spatial (Fin 2))}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) :
    EinsteinGaussianEquations.metricTrace (EinsteinGaussianEquations.gaussian h x)
      (EinsteinGaussianEquations.defect h x lam) -
      2 * EinsteinGaussianEquations.defect h x lam none none =
      EinsteinGaussianEquations.spatialScalar h x + EinsteinGaussianEquations.squareNorm h x -
      EinsteinGaussianEquations.mean h x ^ 2 - 3 * lam := by
  simpa [Fintype.card_option, show (4 : ℝ) - 1 = 3 by norm_num] using
    EinsteinGaussianEquations.hamiltonian_eq_defect hp hs lam

noncomputable def loweredConnection (P : First κ) (k i j : Spatial κ) : ℝ :=
  (P i j k + P j i k - P k i j) / 2

noncomputable def jetConnection (G : Coeff κ) (P : First κ) (k i j : Spatial κ) : ℝ :=
  ∑ l, G k l * loweredConnection P l i j

noncomputable def curvatureLower (G : Coeff κ) (P : First κ) (a b c d : Spatial κ) : ℝ :=
  (∑ k, (loweredConnection P c a k - P a c k) * jetConnection G P k b d) -
    ∑ k, (loweredConnection P c b k - P b c k) * jetConnection G P k a d

noncomputable def scalarLower (G : Coeff κ) (P : First κ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * curvatureLower G P a b c d

/-- The connection terms in the covariant momentum contraction. -/
noncomputable def covariantLower (G : Coeff κ) (P : First κ)
    (K : Coeff κ) (a b i : Spatial κ) : ℝ :=
  -(∑ k, (jetConnection G P k a b * K k i + jetConnection G P k a i * K b k)) +
     ∑ k, (jetConnection G P k i a * K k b + jetConnection G P k i b * K a k)

noncomputable def momentumLower (G : Coeff κ) (P : First κ)
    (K : Coeff κ) (i : Spatial κ) : ℝ :=
  ∑ a, ∑ b, G a b * covariantLower G P K a b i

/-- The scalar right hand side in the Riemannian Gaussian convention. -/
noncomputable def scalarTarget (κ : Type*) [Fintype κ] (lam : ℝ) : ℝ :=
  ((Fintype.card (Spatial κ) : ℝ) - 1) * lam

omit [DecidableEq κ] in
theorem scalarTarget_ambient (lam : ℝ) :
    scalarTarget κ lam = ((Fintype.card (Option (Spatial κ)) : ℝ) - 2) * lam := by
  simp only [scalarTarget, Fintype.card_option, Nat.cast_succ]
  ring

theorem scalarTarget_five (lam : ℝ) : scalarTarget (Fin 2) lam = 3 * lam := by
  norm_num [scalarTarget, Fintype.card_option]

noncomputable def algebraicScalar (G K : Coeff κ) (lam : ℝ) : ℝ :=
  Matrix.trace ((G * K) * (G * K)) - Matrix.trace (G * K) ^ 2 - scalarTarget κ lam

/-- Intrinsic constraints on the initial slice, with the actual spatial
Ricci tensor and covariant derivative of the given second form. -/
noncomputable def spatialConstraints (h K : Coords (Spatial κ) → Coeff κ) (x : Coords (Spatial κ)) (lam : ℝ) : Unknown κ :=
  let G := (h x)⁻¹
  let nabla := fun a b i =>
    D a (fun y => K y b i) x -
      ∑ k, (christoffelEntry h k a b x * K x k i + christoffelEntry h k a i x * K x b k)
  fun row => row.elim
    ((∑ b, ∑ d, G b d * ricci h x (axis b) (axis d)) + algebraicScalar G (K x) lam)
    (fun i => ∑ a, ∑ b, G a b * (nabla a b i - nabla i a b))

set_option maxHeartbeats 900000 in
/-- The scalar residual used by the solver equals the Hamiltonian
contraction of the actual Einstein defect on a Gaussian slice. -/
theorem scalar_constraint_eq_gaussian
    {h : EinsteinGaussianEquations.SpatialMetric (Spatial κ)} {t : ℝ} {z : Coords (Spatial κ)}
    (hp : ∀ᶠ y in 𝓝 (EinsteinGaussianEquations.atTime t z), (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) (EinsteinGaussianEquations.atTime t z))
    (lam : ℝ) :
    let x := EinsteinGaussianEquations.atTime t z
    spatialConstraints (EinsteinGaussianEquations.slice h t)
        (EinsteinGaussianEquations.secondForm h ∘ EinsteinGaussianEquations.atTime t) z lam none =
      EinsteinGaussianEquations.metricTrace (EinsteinGaussianEquations.gaussian h x)
        (EinsteinGaussianEquations.defect h x lam) -
        2 * EinsteinGaussianEquations.defect h x lam none none := by
  dsimp only
  rw [EinsteinGaussianEquations.hamiltonian_eq_defect hp hs lam]
  let x := EinsteinGaussianEquations.atTime t z
  have hx₁ : x none = t := by
    simp [x, EinsteinGaussianEquations.atTime, EinsteinGaussianEquations.spatialLift, axis]
  have hx₂ : (fun i => x (some i)) = z := by
    funext i
    simp [x, EinsteinGaussianEquations.atTime, EinsteinGaussianEquations.spatialLift, axis, Pi.single_apply]
  have hR (i j : Spatial κ) : EinsteinGaussianEquations.spatialRicci h x i j =
      ricci (EinsteinGaussianEquations.slice h t) z (axis i) (axis j) := by
    have hh := EinsteinGaussianEquations.spatialRicci_eq_slice (x := x) hp hs i j
    rw [hx₁,hx₂] at hh
    exact hh
  have hSym : (h x)ᵀ = h x := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hp.self_of_nhds.1 i) j
  have hG : ((h x)⁻¹)ᵀ = (h x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSym]
  have hScalar :
      (∑ b, ∑ d, (h x)⁻¹ b d * ricci (EinsteinGaussianEquations.slice h t) z (axis b) (axis d)) =
        EinsteinGaussianEquations.spatialScalar h x := by
    simp only [EinsteinGaussianEquations.spatialScalar, EinsteinGaussianEquations.metricTrace,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hR]
    have hh := congrFun (congrFun hG i) j
    exact congrArg (fun a : ℝ => a * ricci (EinsteinGaussianEquations.slice h t) z (axis j) (axis i)) hh
  change (∑ b, ∑ d, (h x)⁻¹ b d * ricci (EinsteinGaussianEquations.slice h t) z (axis b) (axis d)) +
    algebraicScalar (h x)⁻¹ (EinsteinGaussianEquations.secondForm h x) lam = _
  rw [hScalar]
  simp only [algebraicScalar, scalarTarget, EinsteinGaussianEquations.squareNorm,
    EinsteinGaussianEquations.mean, EinsteinGaussianEquations.shape,
    Matrix.trace, Matrix.diag, Matrix.mul_apply]
  ring

private theorem jetConnection_eq (h : (Coords (Spatial κ) → Coeff κ)) (x : Coords (Spatial κ)) (k i j : Spatial κ) :
    jetConnection (h x)⁻¹ (fun r a b => D r (fun y => h y a b) x) k i j =
      christoffelEntry h k i j x := by
  simp only [jetConnection, loweredConnection, christoffelEntry, ← Finset.sum_div, ← mul_div_assoc]
  rfl

private theorem ricci_contraction {h : Coords (Spatial κ) → Coeff κ} {x : Coords (Spatial κ)} (hp : (h x).PosDef)
    (b d : Spatial κ) :
    ricci h x (axis b) (axis d) =
      ∑ a, ∑ c, (h x)⁻¹ a c * component h a b c d x := by
  unfold ricci
  apply Finset.sum_congr rfl
  intro a _
  let v := CoordinateCurvature.riemann (metricChristoffel h) x (axis a) (axis b) (axis d)
  have hc (c : Spatial κ) : component h a b c d x = ((h x) *ᵥ v) c := by
    rw [component, metricPairing_eq_dotProduct, axis, single_dotProduct, one_mul]
  simp only [hc]
  change v a = ((h x)⁻¹ *ᵥ ((h x) *ᵥ v)) a
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (ne_of_gt hp.det_pos)), Matrix.one_mulVec]

omit [DecidableEq κ] in
private theorem scalar_reorder (G : Coeff κ) (R : Spatial κ → (Spatial κ) → (Spatial κ) → (Spatial κ) → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * R a b c d) =
      ∑ b, ∑ d, G b d * ∑ a, ∑ c, G a c * R a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hc (a : Spatial κ) :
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

/-- The residual formed from the spatial metric and second-form jets. -/
noncomputable def residual (G K : Coeff κ) (P L : First κ)
    (H : Second κ) (lam : ℝ) : Unknown κ :=
  fun row => row.elim (scalarPrincipal G H + scalarLower G P + algebraicScalar G K lam)
    (fun i => momentumPrincipal G L i + momentumLower G P K i)

theorem spatialConstraints_eq_residual {h K : Coords (Spatial κ) → Coeff κ} {x : Coords (Spatial κ)}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) :
    spatialConstraints h K x lam = residual (h x)⁻¹ (K x)
      (fun r i j => D r (fun y => h y i j) x) (fun r i j => D r (fun y => K y i j) x)
      (metricSecondPart h x) lam := by
  let P : First κ := fun r i j => D r (fun y => h y i j) x
  have hcurv (a b c d : Spatial κ) :
      component h a b c d x = curvatureFromSecond (metricSecondPart h x) a b c d +
        curvatureLower (h x)⁻¹ P a b c d := by
    simpa only [curvatureLower, jetConnection_eq, loweredConnection, P] using
      component_eq_secondPart_add_firstOrder hp hs a b c d
  funext i
  refine Option.casesOn i ?_ (fun i => ?_)
  · simp only [spatialConstraints, residual, Option.elim_none]
    rw [show (∑ b, ∑ d, (h x)⁻¹ b d * ricci h x (axis b) (axis d)) =
        ∑ a, ∑ b, ∑ c, ∑ d, (h x)⁻¹ a c * (h x)⁻¹ b d * component h a b c d x by
      simp only [ricci_contraction hp.self_of_nhds]
      exact (scalar_reorder _ _).symm]
    simp only [hcurv, mul_add, Finset.sum_add_distrib, scalarPrincipal, scalarLower, P]
  · simp only [spatialConstraints, residual, Option.elim_some, momentumPrincipal, momentumLower]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [covariantLower, jetConnection_eq]
    ring

omit [DecidableEq κ] in
private theorem scalarPrincipal_add (G : Coeff κ) (H J : Second κ) :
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

omit [DecidableEq κ] in
private theorem momentumPrincipal_add (G : Coeff κ) (L M : First κ) (i : Spatial κ) :
    momentumPrincipal G (L + M) i = momentumPrincipal G L i + momentumPrincipal G M i := by
  simp only [momentumPrincipal, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.add_apply]
  ring

theorem residual_shift (G K : Coeff κ) (P L : First κ) (H : Second κ)
    (lam : ℝ) (z : Unknown κ) :
    residual G K P (L + momentumNormal (fun i => z (some i))) (H + scalarNormal (z none)) lam =
      residual G K P L H lam + normalPrincipal G z := by
  funext i
  refine Option.casesOn i ?_ (fun i => ?_)
  · simp only [residual, Option.elim_none, Pi.add_apply, scalarPrincipal_add]
    change _ = _ + scalarPrincipal G (scalarNormal (z none))
    ring
  · simp only [residual, Option.elim_some, Pi.add_apply, momentumPrincipal_add]
    change _ = _ + momentumPrincipal G (momentumNormal (fun i => z (some i))) i
    ring

omit [DecidableEq κ] in
/-- The actual identities are rational in the metric entries and
polynomial in the remaining jets once the inverse metric is supplied. -/
theorem analytic_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G K : E → (Coeff κ)} {P L : E → (First κ)}
    {H : E → (Second κ)} {x : E}
    (hG : ∀ a b, AnalyticAt ℝ (fun y => G y a b) x)
    (hK : ∀ a b, AnalyticAt ℝ (fun y => K y a b) x)
    (hP : ∀ a b c, AnalyticAt ℝ (fun y => P y a b c) x)
    (hL : ∀ a b c, AnalyticAt ℝ (fun y => L y a b c) x)
    (hH : ∀ a b c d, AnalyticAt ℝ (fun y => H y a b c d) x) (lam : ℝ) :
    AnalyticAt ℝ (fun y => residual (G y) (K y) (P y) (L y) (H y) lam) x := by
  have hC (k i j : Spatial κ) : AnalyticAt ℝ (fun y => loweredConnection (P y) k i j) x := by
    simpa only [loweredConnection, div_eq_mul_inv] using
      (((hP i j k).add (hP j i k)).sub (hP k i j)).mul
        (analyticAt_const (v := (2 : ℝ)⁻¹))
  have hΓ (k i j : Spatial κ) : AnalyticAt ℝ (fun y => jetConnection (G y) (P y) k i j) x :=
    Finset.analyticAt_sum Finset.univ fun l _ => (hG k l).mul (hC l i j)
  have hR (a b c d : Spatial κ) : AnalyticAt ℝ (fun y => curvatureLower (G y) (P y) a b c d) x :=
    (Finset.analyticAt_sum Finset.univ fun k _ =>
      ((hC c a k).sub (hP a c k)).mul (hΓ k b d)).sub
      (Finset.analyticAt_sum Finset.univ fun k _ =>
        ((hC c b k).sub (hP b c k)).mul (hΓ k a d))
  have hA (i j : Spatial κ) : AnalyticAt ℝ (fun y => (G y * K y) i j) x :=
    Finset.analyticAt_sum Finset.univ fun k _ => (hG i k).mul (hK k j)
  have halg : AnalyticAt ℝ (fun y => algebraicScalar (G y) (K y) lam) x := by
    unfold algebraicScalar
    exact ((Finset.analyticAt_sum Finset.univ fun a _ =>
      Finset.analyticAt_sum Finset.univ fun b _ => (hA a b).mul (hA b a)).sub
      ((Finset.analyticAt_sum Finset.univ fun a _ => hA a a).pow 2)).sub analyticAt_const
  apply AnalyticAt.pi
  intro i
  refine Option.casesOn i ?_ (fun i => ?_)
  · change AnalyticAt ℝ (fun y => scalarPrincipal (G y) (H y) + scalarLower (G y) (P y) +
        algebraicScalar (G y) (K y) lam) x
    have hR₂ (a b c d : Spatial κ) : AnalyticAt ℝ (fun y => curvatureFromSecond (H y) a b c d) x := by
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
    have hm (a b : Spatial κ) : AnalyticAt ℝ (fun y => covariantLower (G y) (P y) (K y) a b i) x :=
      (Finset.analyticAt_sum Finset.univ fun k _ =>
        ((hΓ k a b).mul (hK k i)).add ((hΓ k a i).mul (hK b k))).neg.add
        (Finset.analyticAt_sum Finset.univ fun k _ =>
          ((hΓ k i a).mul (hK k b)).add ((hΓ k i b).mul (hK a k)))
    exact (Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
      (hG a b).mul ((hL a b i).sub (hL i a b))).add
      (Finset.analyticAt_sum Finset.univ fun a _ => Finset.analyticAt_sum Finset.univ fun b _ =>
        (hG a b).mul (hm a b))


end KKM.EinsteinHigherConstraintNormal

#print axioms KKM.EinsteinHigherConstraintNormal.normalMatrix_five
#print axioms KKM.EinsteinHigherConstraintNormal.scalarTarget_five
#print axioms KKM.EinsteinHigherConstraintNormal.hamiltonian_five

#print axioms KKM.EinsteinHigherConstraintNormal.scalar_constraint_eq_gaussian
