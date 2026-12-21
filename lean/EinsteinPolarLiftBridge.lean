import EinsteinPolarAxes
import EinsteinHodgeFrameTransport

/-! Transport of the adapted Hodge forms to the selected-normal test. -/
open scoped Matrix BigOperators
noncomputable section
namespace KKM.EinsteinPolarLiftBridge
open EinsteinRepeatedJacobi EinsteinPolarObstruction EinsteinPolarMixed
  EinsteinPolarCyclic EinsteinPolarFrameChange EinsteinPolarAxes
  EinsteinHodgeFrameTransport
open GibbonsHawkingFamily (tensorFromSelfDual)
abbrev V := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

/-- A fixed reflection of the ambient four-frame. -/
def D : Mat := Matrix.diagonal sign

private theorem D_transpose : Dᵀ = D := by simp [D]
private theorem D_sq : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, sign, Matrix.mul_apply,
    Matrix.diagonal_apply, Fin.sum_univ_four, Matrix.one_apply] <;> simp +decide

private theorem D_det : D.det = -1 := by
  norm_num [D, sign, Matrix.det_diagonal, Fin.prod_univ_four] <;> simp +decide

/-- Pullbacks compose in reverse order. -/
theorem pull_mul (P Q : Mat) (R : Tensor) :
    pull Q (pull P R) = pull (P * Q) R := by
  funext a b c d
  change contract (Q *ᵥ Pi.single a 1) (Q *ᵥ Pi.single b 1)
    (Q *ᵥ Pi.single c 1) (Q *ᵥ Pi.single d 1) (pull P R) = _
  rw [contract_pull, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

theorem pull_D (R : Tensor) : pull D R = flipTensor R := by
  funext a b c d
  simp only [pull, Matrix.mulVec_single_one, D, Matrix.transpose_apply,
    Matrix.diagonal_apply, contract_apply, flipTensor]
  simp [Pi.single_apply, ite_mul, mul_ite]

private theorem pull_add (Q : Mat) (R S : Tensor) :
    pull Q (R + S) = pull Q R + pull Q S := by
  funext a b c d
  exact map_add _ _ _

private theorem pull_smul (Q : Mat) (k : ℝ) (R : Tensor) :
    pull Q (k • R) = k • pull Q R := by
  funext a b c d
  exact map_smul _ _ _

theorem pull_spaceForm (Q : Mat) (hQ : Qᵀ * Q = 1) :
    pull Q spaceForm = spaceForm := by
  funext a b c d
  change contract (Q *ᵥ Pi.single a 1) (Q *ᵥ Pi.single b 1)
    (Q *ᵥ Pi.single c 1) (Q *ᵥ Pi.single d 1) spaceForm = _
  have h := contract_spaceForm (Q *ᵥ Pi.single a 1) (Q *ᵥ Pi.single b 1)
    (Q *ᵥ Pi.single c 1) (Q *ᵥ Pi.single d 1)
  simp only [dot_push Q hQ] at h
  have h' := contract_spaceForm (Pi.single a 1) (Pi.single b 1)
    (Pi.single c 1) (Pi.single d 1)
  rw [h, ← h']
  simp [contract_apply, Pi.single_apply, ite_mul, mul_ite]

/-- The positive block transforms by the induced Hodge rotation. -/
theorem pull_selfDual (Q : Mat) (hQ : Qᵀ * Q = 1) (hd : Q.det = 1)
    (A : Block) : pull Q (tensorFromSelfDual A) =
      tensorFromSelfDual
        (hodgeChange 1 Q * A * (hodgeChange 1 Q)ᵀ) := by
  funext a b c d
  simpa only [pull, Matrix.mulVec_single_one, Matrix.transpose_apply] using
    pullback_selfDual Q hQ hd A a b c d

private theorem DQD_orth (Q : Mat) (hQ : Qᵀ * Q = 1) :
    (D * Q * D)ᵀ * (D * Q * D) = 1 := by
  simp only [Matrix.transpose_mul, D_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D D, D_sq, one_mul,
    ← Matrix.mul_assoc Qᵀ Q, hQ, one_mul, D_sq]

private theorem DQD_det (Q : Mat) (hd : Q.det = 1) :
    (D * Q * D).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, D_det, hd]
  norm_num

/-- Reflection conjugates the negative Hodge rotation to a positive one. -/
theorem pull_flip (Q : Mat) (R : Tensor) :
    pull Q (flipTensor R) = flipTensor (pull (D * Q * D) R) := by
  rw [← pull_D R, pull_mul, ← pull_D (pull (D * Q * D) R), pull_mul]
  have he : (D * Q * D) * D = D * Q := by rw [Matrix.mul_assoc, D_sq, mul_one]
  rw [he]

/-- Formula for the two blocks in a common oriented four-frame. -/
theorem pull_mixed (Q : Mat) (hQ : Qᵀ * Q = 1) (hd : Q.det = 1)
    (k : ℝ) (A B : Block) :
    pull Q (mixedTensor k A B) =
      mixedTensor k (hodgeChange 1 Q * A * (hodgeChange 1 Q)ᵀ)
        (hodgeChange 1 (D * Q * D) * B * (hodgeChange 1 (D * Q * D))ᵀ) := by
  simp only [mixedTensor, pull_add, pull_smul, pull_spaceForm Q hQ,
    pull_selfDual Q hQ hd, pull_flip, pull_selfDual (D * Q * D) (DQD_orth Q hQ) (DQD_det Q hd)]

/-- A common oriented four-frame realizing the two adapted rotations
is sufficient for the mixed branch. The existence of that lift is explicit. -/
theorem selected_of_frame_lift (R : Tensor) (k : ℝ) (A B S T : Block)
    (hR : R = mixedTensor k A B)
    (hl : ∃ Q : Mat, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ hodgeChange 1 Q = Sᵀ ∧
      hodgeChange 1 (D * Q * D) = Tᵀ)
    (a b c ρ d β₀ β₁ β₂ : ℝ)
    (hA : Sᵀ * A * S = plus a b c ρ d)
    (hB : Tᵀ * B * T = minus β₀ β₁ β₂)
    (hρ : ρ ≠ 0) (hβ : β₁ ≠ β₂) : HasSelected R := by
  obtain ⟨Q,hQ,hd,hs,ht⟩ := hl
  apply (hasSelected_pull_iff Q hQ R).mp
  rw [hR, pull_mixed Q hQ hd, hs, ht, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hA, hB]
  exact selected_mixed_normal_form _ _ _ _ _ _ _ _ _ hρ hβ

end KKM.EinsteinPolarLiftBridge
#print axioms KKM.EinsteinPolarLiftBridge.pull_mul
#print axioms KKM.EinsteinPolarLiftBridge.pull_D
#print axioms KKM.EinsteinPolarLiftBridge.pull_spaceForm
#print axioms KKM.EinsteinPolarLiftBridge.pull_selfDual
#print axioms KKM.EinsteinPolarLiftBridge.pull_flip
#print axioms KKM.EinsteinPolarLiftBridge.pull_mixed
#print axioms KKM.EinsteinPolarLiftBridge.selected_of_frame_lift
