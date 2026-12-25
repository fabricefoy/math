import GibbonsHawkingFamily
import MetricGeodesicChart
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Naturality of the actual polynomial monopole and metric under spatial rotations. -/

open scoped BigOperators Matrix
open Matrix

namespace KKM.GibbonsHawkingFamily

open GibbonsHawkingCubic CoordinateMetricJet ShortGeodesicChart

abbrev SpatialMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- A spatial orthogonal matrix with the chosen orientation. -/
structure SpatialRotation where
  matrix : SpatialMatrix
  left : matrixᵀ * matrix = 1
  right : matrix * matrixᵀ = 1
  det : matrix.det = 1

theorem quadratic_isHermitian (H : QuadraticPart) : H.coeff.IsHermitian := by
  ext i j
  simpa using H.symmetric j i

/-- Changing the common sign of the columns corrects the orientation in dimension three. -/
theorem exists_oriented_eigenbasis (H : QuadraticPart) :
    ∃ O : SpatialRotation,
      O.matrixᵀ * H.coeff * O.matrix = diagonal (quadratic_isHermitian H).eigenvalues := by
  let h := quadratic_isHermitian H
  let P : SpatialMatrix := h.eigenvectorUnitary
  have hL : Pᵀ * P = 1 := by
    simpa only [P, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self h.eigenvectorUnitary
  have hR : P * Pᵀ = 1 := by
    simpa only [P, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_mul_star_self h.eigenvectorUnitary
  have hD : Pᵀ * H.coeff * P = diagonal h.eigenvalues := by
    simpa [P, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      h.star_mul_self_mul_eq_diagonal
  have hP : P.det * P.det = 1 := by simpa [det_mul, det_transpose] using congrArg Matrix.det hL
  let Q : SpatialMatrix := P.det • P
  have hQ : Q.det = 1 := by
    rw [show Q = P.det • P from rfl, det_smul]
    norm_num [Fintype.card_fin]
    calc
      P.det ^ 3 * P.det = (P.det * P.det) * (P.det * P.det) := by ring
      _ = 1 := by rw [hP, mul_one]
  refine ⟨⟨Q, ?_, ?_, hQ⟩, ?_⟩
  · simp [Q, transpose_smul, smul_mul, Matrix.mul_smul, smul_smul, hL, hP]
  · simp [Q, transpose_smul, smul_mul, Matrix.mul_smul, smul_smul, hR, hP]
  · simp [Q, transpose_smul, smul_mul, Matrix.mul_smul, smul_smul, hD, hP]

/-- The conjugated Hessian retains symmetry and zero trace. -/
noncomputable def rotateQuadratic (O : SpatialRotation) (H : QuadraticPart) : QuadraticPart where
  coeff := O.matrixᵀ * H.coeff * O.matrix
  symmetric i j := by
    have ht : H.coeffᵀ = H.coeff := by ext a b; exact H.symmetric b a
    have h : (O.matrixᵀ * H.coeff * O.matrix)ᵀ = O.matrixᵀ * H.coeff * O.matrix := by
      simp [transpose_mul, ht, mul_assoc]
    exact (congrArg (fun M : SpatialMatrix => M i j) h).symm
  trace_zero := by
    change Matrix.trace (O.matrixᵀ * H.coeff * O.matrix) = 0
    rw [trace_mul_comm, ← mul_assoc, O.right, one_mul]
    exact H.trace_zero

private noncomputable def combine {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (f : Fin 3 → Y) : Spatial →ₗ[ℝ] Y :=
  ∑ i, (LinearMap.proj i).smulRight (f i)

private theorem combine_apply {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (f : Fin 3 → Y) (v : Spatial) :
    combine f v = ∑ i, v i • f i := by
  simp only [combine, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private noncomputable def tensorForm (S : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Spatial →ₗ[ℝ] Spatial →ₗ[ℝ] Spatial →ₗ[ℝ] ℝ :=
  combine fun i => combine fun j => combine (S i j)

private theorem tensorForm_apply (S : Fin 3 → Fin 3 → Fin 3 → ℝ) (u v w : Spatial) :
    tensorForm S u v w = ∑ i, u i * ∑ j, v j * ∑ k, w k * S i j k := by
  simp only [tensorForm, combine_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem mulVec_cols (P : SpatialMatrix) (u : Spatial) : P *ᵥ u = ∑ i, u i • P.col i := by
  funext j
  simp [mulVec, dotProduct, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem pull_pair (P A : SpatialMatrix) (v w : Spatial) :
    v ⬝ᵥ (Pᵀ * A * P) *ᵥ w = (P *ᵥ v) ⬝ᵥ A *ᵥ (P *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose]

private theorem rotate_dot (O : SpatialRotation) (v w : Spatial) :
    (O.matrix *ᵥ v) ⬝ᵥ (O.matrix *ᵥ w) = v ⬝ᵥ w := by
  have h := pull_pair O.matrix (1 : SpatialMatrix) v w
  simpa [O.left] using h.symm

private theorem col_pair (P A : SpatialMatrix) (j k : Fin 3) :
    (P.col j) ⬝ᵥ A *ᵥ (P.col k) = (Pᵀ * A * P) j k := by
  have h := pull_pair P A (Pi.single j 1) (Pi.single k 1)
  simpa only [mulVec_single_one, single_dotProduct, one_mul, col_apply] using h.symm

noncomputable def rotateTensor (O : SpatialRotation) (T : CubicJet) := fun i j k =>
  tensorForm (spatialThird T) (O.matrix.col i) (O.matrix.col j) (O.matrix.col k)

private theorem rotateTensor_swap (O : SpatialRotation) (T : CubicJet) (i j k : Fin 3) :
    rotateTensor O T i j k = rotateTensor O T j i k ∧
      rotateTensor O T i j k = rotateTensor O T i k j := by
  simp only [rotateTensor, tensorForm_apply, Finset.mul_sum]
  constructor
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [(spatialThird_swap T b a c).1]
    ring
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [(spatialThird_swap T a c b).2]
    ring

private theorem rotateTensor_trace (O : SpatialRotation) (T : CubicJet) (i : Fin 3) :
    ∑ j, rotateTensor O T i j j = 0 := by
  have he (u v w : Spatial) :
      tensorForm (spatialThird T) u v w =
        ∑ a, u a * (v ⬝ᵥ (Matrix.of (spatialThird T a)) *ᵥ w) := by
    simp only [tensorForm_apply, dotProduct, mulVec]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    exact mul_comm _ _
  simp only [rotateTensor, he, col_pair]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have ht (a : Fin 3) :
      (∑ j, (O.matrixᵀ * (Matrix.of (spatialThird T a)) * O.matrix) j j) = 0 := by
    change Matrix.trace (_ * _ * _) = 0
    rw [trace_mul_comm, ← mul_assoc, O.right, one_mul]
    exact spatialThird_trace T a
  simp [ht]

/-- Rotation of the cubic tensor preserves the symmetry and harmonic trace conditions. -/
theorem exists_rotatedCubic (O : SpatialRotation) (T : CubicJet) :
    ∃ T' : CubicJet, spatialThird T' = rotateTensor O T :=
  spatialThird_surjective _ (fun i j k => (rotateTensor_swap O T i j k).1)
    (fun i j k => (rotateTensor_swap O T i j k).2) (rotateTensor_trace O T)

private theorem pull_tensor (O : SpatialRotation) (T T' : CubicJet)
    (hT : spatialThird T' = rotateTensor O T) (u v w : Spatial) :
    tensorForm (spatialThird T') u v w =
      tensorForm (spatialThird T) (O.matrix *ᵥ u) (O.matrix *ᵥ v) (O.matrix *ᵥ w) := by
  rw [hT, tensorForm_apply]
  simp only [mulVec_cols O.matrix u, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [mulVec_cols O.matrix v, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [mulVec_cols O.matrix w, map_sum, map_smul, smul_eq_mul, rotateTensor]

/-- Spatial rotation acting on the actual time-first coordinate chart. -/
noncomputable def spatialChange (O : SpatialRotation) : X ≃L[ℝ] X :=
  let F : X ≃ₗ[ℝ] X :=
    { toFun := fun x => Fin.cases (x 0) (O.matrix *ᵥ fun i => x i.succ)
      invFun := fun x => Fin.cases (x 0) (O.matrixᵀ *ᵥ fun i => x i.succ)
      map_add' := by intro a b; funext i; refine Fin.cases rfl (fun j => ?_) i
                     exact congrFun (O.matrix.mulVecLin.map_add (fun k => a k.succ) (fun k => b k.succ)) j
      map_smul' := by intro t a; funext i; refine Fin.cases rfl (fun j => ?_) i
                      exact congrFun (O.matrix.mulVecLin.map_smul t (fun k => a k.succ)) j
      left_inv := by
        intro x; funext i; refine Fin.cases rfl (fun j => ?_) i
        change (O.matrixᵀ *ᵥ (O.matrix *ᵥ fun k => x k.succ)) j = x j.succ
        rw [mulVec_mulVec, O.left, one_mulVec]
      right_inv := by
        intro x; funext i; refine Fin.cases rfl (fun j => ?_) i
        change (O.matrix *ᵥ (O.matrixᵀ *ᵥ fun k => x k.succ)) j = x j.succ
        rw [mulVec_mulVec, O.right, one_mulVec] }
  F.toContinuousLinearEquiv

private theorem spatialChange_time (O : SpatialRotation) (x : X) :
    spatialChange O x 0 = x 0 := rfl

private theorem spatialChange_space (O : SpatialRotation) (x : X) :
    (fun i : Fin 3 => spatialChange O x i.succ) = O.matrix *ᵥ (fun i => x i.succ) := rfl

private theorem quad_sum (A : SpatialMatrix) (u v : Spatial) :
    u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * u i * v j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  congr 1
  ext i
  congr 1
  ext j
  ring

private theorem cubic_sum (T : CubicJet) (u : Spatial) :
    tensorForm (spatialThird T) u u u =
      ∑ i, ∑ j, ∑ k, spatialThird T i j k * u i * u j * u k := by
  simp only [tensorForm_apply, Finset.mul_sum]
  congr 1
  ext i
  congr 1
  ext j
  congr 1
  ext k
  ring

/-- Exact equality of potentials in the rotated coordinates. -/
theorem rotate_potential (O : SpatialRotation) (H : QuadraticPart) (T T' : CubicJet)
    (hT : spatialThird T' = rotateTensor O T) (x : X) :
    potential (rotateQuadratic O H) T' x = potential H T (spatialChange O x) := by
  rw [potential_spatial_sum, potential_spatial_sum, ← quad_sum, ← quad_sum,
    ← cubic_sum, ← cubic_sum, spatialChange_space, pull_tensor O T T' hT]
  rw [show (rotateQuadratic O H).coeff = O.matrixᵀ * H.coeff * O.matrix from rfl, pull_pair]

private theorem mulVec_cross (O : SpatialRotation) (v w : Spatial) :
    (O.matrix *ᵥ v) ×₃ (O.matrix *ᵥ w) = O.matrix *ᵥ (v ×₃ w) := by
  have h (u : Spatial) : (O.matrix *ᵥ u) ⬝ᵥ ((O.matrix *ᵥ v) ×₃ (O.matrix *ᵥ w)) =
      u ⬝ᵥ (v ×₃ w) := by
    rw [triple_product_eq_det, triple_product_eq_det]
    let P : SpatialMatrix := ![u, v, w]
    let M : SpatialMatrix := ![O.matrix *ᵥ u, O.matrix *ᵥ v, O.matrix *ᵥ w]
    have he : M = P * O.matrixᵀ := by
      ext i j
      fin_cases i <;> simp [M, P, mul_apply, mulVec, dotProduct, mul_comm, Matrix.cons_val_two]
    change M.det = P.det
    rw [he, det_mul, det_transpose, O.det, mul_one]
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro u
  have hu : O.matrix *ᵥ (O.matrixᵀ *ᵥ u) = u := by
    rw [mulVec_mulVec, O.right, one_mulVec]
  have hp := h (O.matrixᵀ *ᵥ u)
  have hq := rotate_dot O (O.matrixᵀ *ᵥ u) (v ×₃ w)
  rw [hu] at hp hq
  rw [sub_dotProduct, dotProduct_comm _ u, dotProduct_comm (O.matrix *ᵥ (v ×₃ w)) u,
    hp, hq, sub_self]

private abbrev space (x : X) : Spatial := fun i => x i.succ

private theorem rotated_space (O : SpatialRotation) (x : X) :
    space (spatialChange O x) = O.matrix *ᵥ space x := rfl

private theorem succ₀ : (0 : Fin 3).succ = (1 : Fin 4) := rfl
private theorem succ₁ : (1 : Fin 3).succ = (2 : Fin 4) := rfl
private theorem succ₂ : (2 : Fin 3).succ = (3 : Fin 4) := rfl

private noncomputable def gaugePair (H : QuadraticPart) (T : CubicJet) (x v : X) : ℝ :=
  ∑ i : Fin 3, gauge H T i.succ x * v i.succ

private theorem gaugePair_cross (H : QuadraticPart) (T : CubicJet) (x v : X) :
    gaugePair H T x v =
      (space x ×₃ space v) ⬝ᵥ (H.coeff *ᵥ space x) / 3 +
        tensorForm (spatialThird T) (space x ×₃ space v) (space x) (space x) / 8 := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h10 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 2 = 1 := rfl
  simp [gaugePair, gauge_spatial_sum, tensorForm_apply, cross_apply, dotProduct, mulVec,
    Fin.sum_univ_three, h01, h12, h20, h02, h10, h21, Matrix.cons_val_two,
    space, succ₀, succ₁, succ₂]
  ring

private theorem rotate_gaugePair (O : SpatialRotation) (H : QuadraticPart) (T T' : CubicJet)
    (hT : spatialThird T' = rotateTensor O T) (x v : X) :
    gaugePair (rotateQuadratic O H) T' x v =
      gaugePair H T (spatialChange O x) (spatialChange O v) := by
  rw [gaugePair_cross, gaugePair_cross, rotated_space, rotated_space,
    mulVec_cross, pull_tensor O T T' hT]
  rw [show (rotateQuadratic O H).coeff = O.matrixᵀ * H.coeff * O.matrix from rfl, pull_pair]

private theorem metricFrom_pair (V : X → ℝ) (A : Fin 4 → X → ℝ) (x u v : X) :
    metricPairing (GibbonsHawkingMetric.metricFrom V A) x u v =
      (V x)⁻¹ * (u 0 + ∑ i : Fin 3, A i.succ x * u i.succ) *
        (v 0 + ∑ i : Fin 3, A i.succ x * v i.succ) +
      V x * (space u ⬝ᵥ space v) := by
  rw [metricPairing_eq_dotProduct]
  simp (disch := decide) [GibbonsHawkingMetric.metricFrom, dotProduct, mulVec,
    Fin.sum_univ_four, Fin.sum_univ_three, space, succ₀, succ₁, succ₂]
  ring

/-- The time-first spatial change pulls back the actual Gibbons–Hawking metric. -/
theorem rotate_metric (O : SpatialRotation) (H : QuadraticPart) (T T' : CubicJet)
    (hT : spatialThird T' = rotateTensor O T) (x u v : X) :
    metricPairing (metric (rotateQuadratic O H) T') x u v =
      metricPairing (metric H T) (spatialChange O x) (spatialChange O u) (spatialChange O v) := by
  change metricPairing (GibbonsHawkingMetric.metricFrom (potential (rotateQuadratic O H) T')
    (gauge (rotateQuadratic O H) T')) x u v = _
  change _ = metricPairing (GibbonsHawkingMetric.metricFrom (potential H T) (gauge H T))
    (spatialChange O x) (spatialChange O u) (spatialChange O v)
  rw [metricFrom_pair, metricFrom_pair]
  change (potential (rotateQuadratic O H) T' x)⁻¹ *
      (u 0 + gaugePair (rotateQuadratic O H) T' x u) *
      (v 0 + gaugePair (rotateQuadratic O H) T' x v) +
      potential (rotateQuadratic O H) T' x * (space u ⬝ᵥ space v) = _
  change _ = (potential H T (spatialChange O x))⁻¹ *
      (spatialChange O u 0 + gaugePair H T (spatialChange O x) (spatialChange O u)) *
      (spatialChange O v 0 + gaugePair H T (spatialChange O x) (spatialChange O v)) +
      potential H T (spatialChange O x) * (space (spatialChange O u) ⬝ᵥ space (spatialChange O v))
  rw [rotate_potential O H T T' hT, rotate_gaugePair O H T T' hT,
    rotate_gaugePair O H T T' hT, spatialChange_time, spatialChange_time,
    rotated_space, rotated_space, rotate_dot]

/-- At the origin the coordinate Euclidean pairing is also preserved. -/
theorem spatialChange_dot (O : SpatialRotation) (u v : X) :
    dotProduct (spatialChange O u) (spatialChange O v) = dotProduct u v := by
  simp only [dotProduct, Fin.sum_univ_succ, spatialChange_time]
  change u 0 * v 0 + dotProduct (space (spatialChange O u)) (space (spatialChange O v)) =
    u 0 * v 0 + dotProduct (space u) (space v)
  rw [rotated_space, rotated_space, rotate_dot]

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.exists_oriented_eigenbasis
#print axioms KKM.GibbonsHawkingFamily.rotate_metric
