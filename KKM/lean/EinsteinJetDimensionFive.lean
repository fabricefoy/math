import EinsteinJetGeneralDimension

/-! The six transverse first-jet tests in dimension five and an explicit
Ricci-free cyclic Jacobi block. All contractions use the slot order of
`EinsteinJetSurjectivity`. -/

open scoped BigOperators Matrix

namespace KKM.EinsteinJetDimensionFive

open EinsteinJetSurjectivity (CurvatureOn FirstJetOn CurvatureConstraints)
open EinsteinJetGeneralDimension (liftCurvature projectSlots)

abbrev I := Fin 5
abbrev Curvature (K : Type*) := CurvatureOn I K
abbrev FirstJet (K : Type*) := FirstJetOn I K

/-- Algebraic first-jet variations in the marked orthonormal five-frame. -/
abbrev variations := EinsteinJetGeneralDimension.variations I

private def liftJet (p : I ≃ Option (Fin 4))
    (J : EinsteinJetSurjectivity.variations) : variations := by
  let e : Fin 4 ↪ I :=
    ⟨fun i => p.symm (some i), fun _ _ h => Option.some.inj (p.symm.injective h)⟩
  apply EinsteinJetGeneralDimension.liftJet p e _ _ J
  · intro a
    exact p.apply_symm_apply _
  · intro a ha
    cases hp : p a with
    | none => rfl
    | some b =>
      exact (ha ⟨b, p.injective ((p.apply_symm_apply _).trans hp.symm)⟩).elim

private noncomputable def plane23 : I ≃ Option (Fin 4) :=
  Equiv.ofBijective ![some 0, some 1, some 2, some 3, none] (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

private noncomputable def plane34 : I ≃ Option (Fin 4) :=
  Equiv.ofBijective ![some 0, some 1, none, some 2, some 3] (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

private noncomputable def plane42 : I ≃ Option (Fin 4) :=
  Equiv.ofBijective ![some 0, some 1, some 3, none, some 2] (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

private noncomputable def source (a b : ℝ) : EinsteinJetSurjectivity.variations :=
  Classical.choose (EinsteinJetSurjectivity.four_component_surjective ((a, 0), (b, 0)))

private theorem source_eval (a b : ℝ) :
    EinsteinJetSurjectivity.evaluate (source a b).val = ((a, 0), (b, 0)) :=
  Classical.choose_spec (EinsteinJetSurjectivity.four_component_surjective ((a, 0), (b, 0)))

@[simp] private theorem source_curvature_target (a b : ℝ) :
    (source a b).val.1 2 1 0 1 = a :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1) (source_eval a b)

@[simp] private theorem source_curvature_helper (a b : ℝ) :
    (source a b).val.1 3 1 0 1 = 0 :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.2) (source_eval a b)

@[simp] private theorem source_derivative_target (a b : ℝ) :
    (source a b).val.2 1 2 1 0 1 = b :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1) (source_eval a b)

@[simp] private theorem source_derivative_helper (a b : ℝ) :
    (source a b).val.2 1 3 1 0 1 = 0 :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.2) (source_eval a b)

/-- Signed unit directions in the residual, ordered by curvature first and
then by covariant derivative, each along `e₂,e₃,e₄`. -/
noncomputable def seed : Fin 6 → variations :=
  ![liftJet plane23 (source 1 0), liftJet plane34 (source 1 0), liftJet plane42 (source 1 0),
    liftJet plane23 (source 0 1), liftJet plane34 (source 0 1), liftJet plane42 (source 0 1)]

/-- Residuals for `ν=e₀` and `U=e₁`. -/
def residual : variations →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun J := ![J.val.1 2 1 0 1, J.val.1 3 1 0 1, J.val.1 4 1 0 1,
    J.val.2 1 2 1 0 1, J.val.2 1 3 1 0 1, J.val.2 1 4 1 0 1]
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

noncomputable def residualMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun row col => residual (seed col) row

theorem residualMatrix_eq_one : residualMatrix = 1 := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [residualMatrix, seed, residual, liftJet, EinsteinJetGeneralDimension.liftJet,
      liftCurvature, projectSlots,
      plane23, plane34, plane42, Matrix.one_apply]

theorem seed_ricci_zero (i : Fin 6) :
    (∀ b d, ∑ a, (seed i).val.1 a b a d = 0) ∧
    (∀ m b d, ∑ a, (seed i).val.2 m a b a d = 0) :=
  ⟨(seed i).property.1.2.2.2, fun m => ((seed i).property.2.1 m).2.2.2⟩

theorem six_component_surjective : Function.Surjective residual := by
  intro x
  refine ⟨∑ i, x i • seed i, ?_⟩
  funext row
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, x i * residualMatrix row i) = x row
  simp [residualMatrix_eq_one, Matrix.one_apply, mul_ite]

-- For the cyclicity test, the Jacobi eigenvalues on the complement of e₀
-- are -3, -1, 1, 3. The other sectional entries are -(sᵢ+sⱼ)/2.
private def sectional : Matrix I I ℤ :=
  !![0,-3,-1,1,3; -3,0,2,1,0; -1,2,0,0,-1; 1,1,0,0,-2; 3,0,-1,-2,0]

private def diagonalTensor : Curvature ℤ :=
  fun a b c d => (if a = c ∧ b = d then sectional a b else 0) -
    (if a = d ∧ b = c then sectional a b else 0)

private local instance (R : Curvature ℤ) : Decidable (CurvatureConstraints R) := by
  unfold CurvatureConstraints
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem diagonal_constraints : CurvatureConstraints diagonalTensor := by
  decide

/-- Diagonal Ricci-free curvature tensor used to test cyclicity. -/
def cyclicCurvature : Curvature ℝ := fun a b c d => diagonalTensor a b c d

theorem cyclicCurvature_constraints : CurvatureConstraints cyclicCurvature := by
  rcases diagonal_constraints with ⟨hAnti, hPair, hBianchi, hRicci⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    unfold cyclicCurvature
    exact_mod_cast hAnti a b c d
  · intro a b c d
    unfold cyclicCurvature
    exact_mod_cast hPair a b c d
  · intro a b c d
    unfold cyclicCurvature
    exact_mod_cast hBianchi a b c d
  · intro b d
    unfold cyclicCurvature
    exact_mod_cast hRicci b d

def eigenvalues : Fin 4 → ℝ := ![-3, -1, 1, 3]

/-- Jacobi block of `cyclicCurvature` on the orthogonal complement of `e₀`. -/
def cyclicJacobi : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => cyclicCurvature i.succ 0 j.succ 0

theorem cyclicJacobi_eq_diagonal : cyclicJacobi = Matrix.diagonal eigenvalues := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cyclicJacobi, cyclicCurvature, diagonalTensor, sectional, eigenvalues,
      Matrix.diagonal_apply, Fin.succ, Fin.mk.injEq]

noncomputable def cyclicVector : Fin 4 → ℝ := ![1/2, 1/2, 1/2, 1/2]

noncomputable def cyclicMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ((cyclicJacobi ^ j.val).mulVec cyclicVector) i

theorem cyclicMatrix_entry (i j : Fin 4) :
    cyclicMatrix i j = eigenvalues i ^ j.val * (1/2 : ℝ) := by
  unfold cyclicMatrix
  rw [cyclicJacobi_eq_diagonal, Matrix.diagonal_pow, Matrix.mulVec_diagonal]
  fin_cases i <;> rfl

theorem cyclic_det_eq_48 : cyclicMatrix.det = 48 := by
  have hMatrix : cyclicMatrix = (1/2 : ℝ) • Matrix.vandermonde eigenvalues := by
    ext i j
    rw [cyclicMatrix_entry]
    change eigenvalues i ^ j.val * (1/2 : ℝ) = (1/2 : ℝ) * eigenvalues i ^ j.val
    exact mul_comm _ _
  rw [hMatrix, Matrix.det_smul, Matrix.det_vandermonde]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have h12 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h23 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  rw [Fin.prod_univ_four, h0, h1, h2, h3]
  simp only [Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_singleton,
    Finset.prod_empty, Fintype.card_fin]
  norm_num [show eigenvalues 0 = -3 by rfl, show eigenvalues 1 = -1 by rfl,
    show eigenvalues 2 = 1 by rfl, show eigenvalues 3 = 3 by rfl]

private def helper : Fin 3 → Fin 3 := ![1, 2, 0]

private theorem helper_ne (i : Fin 3) : i ≠ helper i := by
  fin_cases i <;> decide

/-- The general result with the same target-helper cycle recovers the checked
six-by-six matrix in curvature-then-derivative order. -/
theorem general_residualMatrix_eq :
    (fun i j : Fin 6 => EinsteinJetGeneralDimension.residualMatrix helper helper_ne
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) : Matrix (Fin 6) (Fin 6) ℝ) =
    residualMatrix := by
  rw [EinsteinJetGeneralDimension.residualMatrix_eq_one, residualMatrix_eq_one]
  ext i j
  simp [Matrix.one_apply]

theorem general_cyclic_det_eq_48 :
    (EinsteinJetGeneralDimension.cyclicMatrix
      (EinsteinJetGeneralDimension.spectrum 4) cyclicVector).det = 48 := by
  have h : EinsteinJetGeneralDimension.spectrum 4 = eigenvalues := by
    funext i
    fin_cases i <;> norm_num [EinsteinJetGeneralDimension.spectrum, eigenvalues]
  have hJ : EinsteinJetGeneralDimension.cyclicJacobi
      (EinsteinJetGeneralDimension.spectrum 4) = cyclicJacobi := by
    rw [EinsteinJetGeneralDimension.cyclicJacobi_eq_diagonal, cyclicJacobi_eq_diagonal, h]
  have hM : EinsteinJetGeneralDimension.cyclicMatrix
      (EinsteinJetGeneralDimension.spectrum 4) cyclicVector = cyclicMatrix := by
    unfold EinsteinJetGeneralDimension.cyclicMatrix cyclicMatrix
    rw [hJ]
  rw [hM]
  exact cyclic_det_eq_48

end KKM.EinsteinJetDimensionFive
