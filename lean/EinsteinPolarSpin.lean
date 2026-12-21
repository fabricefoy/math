import EinsteinPolarLiftBridge

/-! Lifts of half turns in the Hodge spaces. -/
open scoped Matrix BigOperators
noncomputable section
namespace KKM.EinsteinPolarSpin
open EinsteinRepeatedJacobi EinsteinPolarObstruction EinsteinPolarLiftBridge
  EinsteinHodgeFrameTransport
open GibbonsHawkingFamily (selfDualCoeff)
abbrev V3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- A half turn about the unit axis n. -/
def halfTurn (n : V3) : Mat3 := fun i j => 2 * n i * n j - if i = j then 1 else 0

/-- Left multiplication by the imaginary unit n, in the chosen four-frame. -/
def spin (n : V3) : Mat4 :=
  !![0, -n 0, -n 1, -n 2;
     n 0, 0, -n 2, n 1;
     n 1, n 2, 0, -n 0;
     n 2, -n 1, n 0, 0]

set_option maxHeartbeats 3000000 in
theorem spin_orth (n : V3) (hn : n ⬝ᵥ n = 1) : (spin n)ᵀ * spin n = 1 := by
  have hh : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spin, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> (try simp +decide) <;> nlinarith only [hh]

set_option maxHeartbeats 3000000 in
theorem spin_det (n : V3) (hn : n ⬝ᵥ n = 1) : (spin n).det = 1 := by
  have hh : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hn
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [spin, Fin.succAbove, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
  simp +decide
  linear_combination (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + 1) * hh

set_option maxHeartbeats 5000000 in
theorem spin_positive (n : V3) (hn : n ⬝ᵥ n = 1) :
    hodgeChange 1 (spin n) = halfTurn n := by
  have hh : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hodgeChange, spin, halfTurn, basisForm, GibbonsHawkingAnsatz.cyclicLeft,
      GibbonsHawkingAnsatz.cyclicRight, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> (try simp +decide) <;>
    nlinarith only [hh]

set_option maxHeartbeats 5000000 in
theorem spin_other (n : V3) (hn : n ⬝ᵥ n = 1) :
    hodgeChange 1 (D * spin n * D) = 1 := by
  have hh : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hodgeChange, spin, D, sign, basisForm, GibbonsHawkingAnsatz.cyclicLeft,
      GibbonsHawkingAnsatz.cyclicRight, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    (try simp +decide) <;> nlinarith only [hh]

private theorem basis_change_matrix (P : Mat4) (hP : Pᵀ * P = 1) (hd : P.det = 1)
    (i : Fin 3) :
    Pᵀ * basisForm 1 i * P = ∑ j, (hodgeChange 1 P j i) • basisForm 1 j := by
  ext a b
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    hodgeChange_pullback 1 (Or.inl rfl) P hP hd i a b

/-- The induced Hodge action reverses multiplication order. -/
theorem hodgeChange_mul (P Q : Mat4) (hP : Pᵀ * P = 1) (dP : P.det = 1)
    (hQ : Qᵀ * Q = 1) (dQ : Q.det = 1) :
    hodgeChange 1 (P * Q) = hodgeChange 1 Q * hodgeChange 1 P := by
  ext j i
  change (((P*Q)ᵀ * basisForm 1 i * (P*Q)) 0 j.succ) = _
  have hh : (P*Q)ᵀ * basisForm 1 i * (P*Q) =
      Qᵀ * (Pᵀ * basisForm 1 i * P) * Q := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hh, basis_change_matrix P hP dP]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ k, hodgeChange 1 P k i * hodgeChange 1 Q j k) =
    (hodgeChange 1 Q * hodgeChange 1 P) j i
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

end KKM.EinsteinPolarSpin
#print axioms KKM.EinsteinPolarSpin.spin_orth
#print axioms KKM.EinsteinPolarSpin.spin_det

#print axioms KKM.EinsteinPolarSpin.spin_positive
#print axioms KKM.EinsteinPolarSpin.spin_other

#print axioms KKM.EinsteinPolarSpin.hodgeChange_mul
