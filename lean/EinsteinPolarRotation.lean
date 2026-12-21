import EinsteinPolarSpin

open scoped Matrix BigOperators
noncomputable section
namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin EinsteinPolarLiftBridge EinsteinHodgeFrameTransport
abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem unit_coords {n : V} (hn : n ⬝ᵥ n = 1) :
    n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  simpa [dotProduct, Fin.sum_univ_three, pow_two] using hn

set_option maxHeartbeats 3000000 in
theorem halfTurn_orth (n : V) (hn : n ⬝ᵥ n = 1) :
    (halfTurn n)ᵀ * halfTurn n = 1 := by
  have hh := unit_coords hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [halfTurn, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_three] <;>
    (try simp +decide) <;>
    first
    | linear_combination (4 * n 0 * n 0) * hh
    | linear_combination (4 * n 0 * n 1) * hh
    | linear_combination (4 * n 0 * n 2) * hh
    | linear_combination (4 * n 1 * n 0) * hh
    | linear_combination (4 * n 1 * n 1) * hh
    | linear_combination (4 * n 1 * n 2) * hh
    | linear_combination (4 * n 2 * n 0) * hh
    | linear_combination (4 * n 2 * n 1) * hh
    | linear_combination (4 * n 2 * n 2) * hh

set_option maxHeartbeats 3000000 in
theorem halfTurn_det (n : V) (hn : n ⬝ᵥ n = 1) :
    (halfTurn n).det = 1 := by
  have hh := unit_coords hn
  simp [halfTurn, Matrix.det_fin_three]
  linear_combination 2 * hh

#print axioms halfTurn_orth
#print axioms halfTurn_det
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin EinsteinPolarLiftBridge EinsteinHodgeFrameTransport

theorem halfTurn_apply (n x : V) :
    halfTurn n *ᵥ x = (2 * (n ⬝ᵥ x)) • n - x := by
  ext i
  fin_cases i <;>
    simp [halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem adj_trans (P : M) (hP : Pᵀ * P = 1) (hd : P.det = 1) :
    Pᵀ = P.adjugate := by
  calc
    Pᵀ = Pᵀ * 1 := by rw [mul_one]
    _ = Pᵀ * (P * P.adjugate) := by rw [Matrix.mul_adjugate, hd, one_smul]
    _ = P.adjugate := by rw [← Matrix.mul_assoc, hP, one_mul]

/-- An oriented orthogonal matrix is determined by its first two columns. -/
theorem eq_of_two_columns (P Q : M) (hP : Pᵀ * P = 1) (dP : P.det = 1)
    (hQ : Qᵀ * Q = 1) (dQ : Q.det = 1)
    (h0 : ∀ i, P i 0 = Q i 0) (h1 : ∀ i, P i 1 = Q i 1) : P = Q := by
  have hp := adj_trans P hP dP
  have hq := adj_trans Q hQ dQ
  have h2 (i : Fin 3) : P i 2 = Q i 2 := by
    calc
      P i 2 = P.adjugate 2 i := congrArg (fun X : M => X 2 i) hp
      _ = Q.adjugate 2 i := by
        rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
        fin_cases i <;> simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, h0, h1]
      _ = Q i 2 := (congrArg (fun X : M => X 2 i) hq).symm
  ext i j
  fin_cases j
  · exact h0 i
  · exact h1 i
  · exact h2 i

#print axioms halfTurn_apply
#print axioms eq_of_two_columns
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin

/-- The bisector axis of two non-antipodal unit vectors. -/
def bisector (x y : V) : V := (Real.sqrt (2 * (1 + x ⬝ᵥ y)))⁻¹ • (x + y)

theorem bisector_unit {x y : V} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : 0 < 1 + x ⬝ᵥ y) : bisector x y ⬝ᵥ bisector x y = 1 := by
  have h : 0 < 2 * (1 + x ⬝ᵥ y) := by linarith
  have h0 : Real.sqrt (2 * (1 + x ⬝ᵥ y)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hs := Real.sq_sqrt h.le
  simp only [bisector, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
    hx, hy, dotProduct_comm y x, smul_eq_mul]
  generalize hr : Real.sqrt (2 * (1 + x ⬝ᵥ y)) = r at *
  field_simp
  nlinarith only [hs]

theorem bisector_maps {x y : V} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : 0 < 1 + x ⬝ᵥ y) : halfTurn (bisector x y) *ᵥ x = y := by
  have h : 0 < 2 * (1 + x ⬝ᵥ y) := by linarith
  have h0 : Real.sqrt (2 * (1 + x ⬝ᵥ y)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hs := Real.sq_sqrt h.le
  rw [halfTurn_apply]
  have hh : 2 * (bisector x y ⬝ᵥ x) *
      (Real.sqrt (2 * (1 + x ⬝ᵥ y)))⁻¹ = 1 := by
    simp only [bisector, smul_dotProduct, add_dotProduct, hx, dotProduct_comm y x,
      smul_eq_mul]
    generalize hr : Real.sqrt (2 * (1 + x ⬝ᵥ y)) = r at *
    field_simp
    nlinarith only [hs]
  calc
    (2 * (bisector x y ⬝ᵥ x)) • bisector x y - x =
        (2 * (bisector x y ⬝ᵥ x) * (Real.sqrt (2 * (1 + x ⬝ᵥ y)))⁻¹) • (x+y) - x := by
          rw [bisector, smul_smul]
    _ = y := by rw [hh, one_smul]; abel

#print axioms bisector_unit
#print axioms bisector_maps
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin

def basis (i : Fin 3) : V := Pi.single i 1

@[simp] theorem basis_dot (i : Fin 3) (x : V) : basis i ⬝ᵥ x = x i := by
  simp [basis, single_dotProduct]

@[simp] theorem dot_basis (x : V) (i : Fin 3) : x ⬝ᵥ basis i = x i := by
  rw [dotProduct_comm, basis_dot]

@[simp] theorem basis_unit (i : Fin 3) : basis i ⬝ᵥ basis i = 1 := by
  simp [basis]

private theorem unit_coord_ge {y : V} (hy : y ⬝ᵥ y = 1) (i : Fin 3) :
    -1 ≤ y i := by
  have hh := unit_coords hy
  fin_cases i <;> dsimp <;>
    nlinarith only [hh, sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
      sq_nonneg (y 0 + 1), sq_nonneg (y 1 + 1), sq_nonneg (y 2 + 1)]

private theorem unit_neg_basis {y : V} (hy : y ⬝ᵥ y = 1) (i : Fin 3)
    (hi : y i = -1) : y = - basis i := by
  have hh := unit_coords hy
  fin_cases i <;> dsimp at hi <;> ext j <;> fin_cases j <;>
    simp [basis, Pi.single_apply] <;>
    nlinarith only [hh, hi, sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

/-- A unit axis taking a coordinate vector to a unit vector. Zero
coordinates outside the two specified axes are preserved. -/
theorem exists_halfTurn_to_basis (i j : Fin 3) (hij : i ≠ j)
    {y : V} (hy : y ⬝ᵥ y = 1) :
    ∃ n : V, n ⬝ᵥ n = 1 ∧ halfTurn n *ᵥ basis i = y ∧
      (∀ k, k ≠ i → k ≠ j → y k = 0 → n k = 0) := by
  by_cases h : y i = -1
  · refine ⟨basis j, basis_unit j, ?_, ?_⟩
    · rw [halfTurn_apply, dot_basis]
      have hji : basis j i = 0 := by simp [basis, hij]
      rw [hji, mul_zero, zero_smul, zero_sub, unit_neg_basis hy i h]
    · intro k _ hkj _
      simp [basis, hkj]
  · have hp : 0 < 1 + basis i ⬝ᵥ y := by
      rw [basis_dot]
      have := unit_coord_ge hy i
      rcases lt_or_eq_of_le this with hh|hh
      · linarith
      · exact False.elim (h hh.symm)
    refine ⟨bisector (basis i) y, bisector_unit (basis_unit i) hy hp,
      bisector_maps (basis_unit i) hy hp, ?_⟩
    intro k hki _ hk
    simp [bisector, basis, Pi.single_apply, hki, hk]

#print axioms exists_halfTurn_to_basis
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin EinsteinPolarFrameChange

theorem halfTurn_transpose (n : V) : (halfTurn n)ᵀ = halfTurn n := by
  ext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [halfTurn, Matrix.transpose_apply, h, Ne.symm h]; ring

theorem halfTurn_sq (n : V) (hn : n ⬝ᵥ n = 1) :
    halfTurn n * halfTurn n = 1 := by
  simpa only [halfTurn_transpose] using halfTurn_orth n hn

theorem mulVec_basis (P : M) (i j : Fin 3) :
    (P *ᵥ basis i) j = P j i := by
  simp [basis, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

theorem basis_mulVec_ext {P Q : M} {i : Fin 3}
    (h : P *ᵥ basis i = Q *ᵥ basis i) : ∀ j, P j i = Q j i := by
  intro j
  simpa only [mulVec_basis] using congrFun h j

theorem halfTurn_basis_zero (n : V) (i : Fin 3) (hi : n i = 0) :
    halfTurn n *ᵥ basis i = -basis i := by
  rw [halfTurn_apply, dot_basis, hi, mul_zero, zero_smul, zero_sub]

theorem halfTurn_basis_self (i : Fin 3) :
    halfTurn (basis i) *ᵥ basis i = basis i := by
  rw [halfTurn_apply, basis_unit, mul_one]
  module

theorem orth_mul {P Q : M} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (P * Q)ᵀ * (P * Q) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Pᵀ P Q, hP,
    one_mul, hQ]

theorem det_mul_one {P Q : M} (hP : P.det = 1) (hQ : Q.det = 1) :
    (P * Q).det = 1 := by rw [Matrix.det_mul, hP, hQ, one_mul]

theorem dot_push3 (Q : M) (hQ : Qᵀ * Q = 1) (x y : V) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Every oriented isometry fixing the first coordinate is a product of two
half turns about axes perpendicular to it. -/
theorem fixing_first_factor (W : M) (hW : Wᵀ * W = 1) (dW : W.det = 1)
    (h0 : W *ᵥ basis 0 = basis 0) :
    ∃ m : V, m ⬝ᵥ m = 1 ∧ m 0 = 0 ∧ W = halfTurn m * halfTurn (basis 1) := by
  let y := W *ᵥ basis 1
  have hy : y ⬝ᵥ y = 1 := by
    simpa only [y, basis_unit] using dot_push3 W hW (basis 1) (basis 1)
  have hy0 : y 0 = 0 := by
    have h := dot_push3 W hW (basis 0) (basis 1)
    rw [h0, basis_dot] at h
    simpa [y, basis, Pi.single_apply] using h
  obtain ⟨m,hm,hm1,hm0⟩ := exists_halfTurn_to_basis 1 2 (by decide) hy
  have hm0' : m 0 = 0 := hm0 0 (by decide) (by decide) hy0
  refine ⟨m,hm,hm0',?_⟩
  apply eq_of_two_columns W (halfTurn m * halfTurn (basis 1)) hW dW
    (orth_mul (halfTurn_orth m hm) (halfTurn_orth _ (basis_unit 1)))
    (det_mul_one (halfTurn_det m hm) (halfTurn_det _ (basis_unit 1)))
  · apply basis_mulVec_ext
    rw [h0, ← Matrix.mulVec_mulVec, halfTurn_basis_zero (basis 1) 0
      (by simp [basis]), Matrix.mulVec_neg, halfTurn_basis_zero m 0 hm0']
    simp
  · apply basis_mulVec_ext
    rw [← Matrix.mulVec_mulVec, halfTurn_basis_self, hm1]

#print axioms halfTurn_transpose
#print axioms halfTurn_sq
#print axioms fixing_first_factor
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin

/-- Three half turns generate an arbitrary oriented orthogonal
three-frame change. -/
theorem exists_halfTurn_factor (S : M) (hS : Sᵀ * S = 1) (dS : S.det = 1) :
    ∃ n m : V, n ⬝ᵥ n = 1 ∧ m ⬝ᵥ m = 1 ∧
      S = halfTurn n * (halfTurn m * halfTurn (basis 1)) := by
  have hy : (S *ᵥ basis 0) ⬝ᵥ (S *ᵥ basis 0) = 1 := by
    rw [dot_push3 S hS, basis_unit]
  obtain ⟨n,hn,hn0,_⟩ := exists_halfTurn_to_basis 0 1 (by decide) hy
  have h0 : (halfTurn n * S) *ᵥ basis 0 = basis 0 := by
    rw [← Matrix.mulVec_mulVec, ← hn0, Matrix.mulVec_mulVec,
      halfTurn_sq n hn, Matrix.one_mulVec]
  obtain ⟨m,hm,_,hmS⟩ := fixing_first_factor (halfTurn n * S)
    (orth_mul (halfTurn_orth n hn) hS) (det_mul_one (halfTurn_det n hn) dS) h0
  refine ⟨n,m,hn,hm,?_⟩
  calc
    S = 1 * S := by rw [one_mul]
    _ = (halfTurn n * halfTurn n) * S := by rw [halfTurn_sq n hn]
    _ = halfTurn n * (halfTurn m * halfTurn (basis 1)) := by
      rw [Matrix.mul_assoc, hmS]

#print axioms exists_halfTurn_factor
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin EinsteinPolarLiftBridge EinsteinHodgeFrameTransport EinsteinPolarObstruction

private theorem d_trans : Dᵀ = D := by simp [D]
private theorem d_sq : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, sign, Matrix.mul_apply,
    Matrix.diagonal_apply, Fin.sum_univ_four, Matrix.one_apply] <;> simp +decide

private theorem d_det : D.det = -1 := by
  norm_num [D, sign, Matrix.det_diagonal, Fin.prod_univ_four] <;> simp +decide

private theorem conj_mul (P Q : M4) :
    D * (P * Q) * D = (D * P * D) * (D * Q * D) := by
  calc
    D * (P * Q) * D = (D * P) * (Q * D) := by simp only [Matrix.mul_assoc]
    _ = (D * P * D) * (D * Q * D) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D D, d_sq, one_mul]

private theorem conj_conj (P : M4) : D * (D * P * D) * D = P := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D D, d_sq, one_mul, mul_one]

private theorem conj_orth (P : M4) (hP : Pᵀ * P = 1) :
    (D * P * D)ᵀ * (D * P * D) = 1 := by
  simp only [Matrix.transpose_mul, d_trans, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D D, d_sq, one_mul,
    ← Matrix.mul_assoc Pᵀ P, hP, one_mul, d_sq]

private theorem conj_det (P : M4) (hP : P.det = 1) :
    (D * P * D).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, d_det, hP]
  norm_num

private theorem orth4_mul {P Q : M4} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (P * Q)ᵀ * (P * Q) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Pᵀ P Q, hP,
    one_mul, hQ]

private theorem det4_mul {P Q : M4} (hP : P.det = 1) (hQ : Q.det = 1) :
    (P * Q).det = 1 := by rw [Matrix.det_mul, hP, hQ, one_mul]

/-- A lift of the positive Hodge action acting trivially on the negative
space. -/
def PositiveLift (S : M) : Prop :=
  ∃ Q : M4, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ hodgeChange 1 Q = S ∧
    hodgeChange 1 (D * Q * D) = 1

theorem positiveLift_halfTurn (n : V) (hn : n ⬝ᵥ n = 1) :
    PositiveLift (halfTurn n) :=
  ⟨spin n, spin_orth n hn, spin_det n hn, spin_positive n hn, spin_other n hn⟩

theorem positiveLift_mul {S T : M} (hS : PositiveLift S) (hT : PositiveLift T) :
    PositiveLift (S * T) := by
  obtain ⟨P,hP,dP,pP,qP⟩ := hS
  obtain ⟨Q,hQ,dQ,pQ,qQ⟩ := hT
  refine ⟨Q * P, orth4_mul hQ hP, det4_mul dQ dP, ?_, ?_⟩
  · rw [hodgeChange_mul Q P hQ dQ hP dP, pP, pQ]
  · rw [conj_mul, hodgeChange_mul (D * Q * D) (D * P * D)
      (conj_orth Q hQ) (conj_det Q dQ) (conj_orth P hP) (conj_det P dP),
      qP, qQ, one_mul]

/-- Every oriented orthogonal three-frame change lifts with trivial action
on the other Hodge space. -/
theorem positiveLift_exists (S : M) (hS : Sᵀ * S = 1) (dS : S.det = 1) :
    PositiveLift S := by
  obtain ⟨n,m,hn,hm,h⟩ := exists_halfTurn_factor S hS dS
  rw [h]
  exact positiveLift_mul (positiveLift_halfTurn n hn)
    (positiveLift_mul (positiveLift_halfTurn m hm) (positiveLift_halfTurn _ (basis_unit 1)))

#print axioms positiveLift_halfTurn
#print axioms positiveLift_mul
#print axioms positiveLift_exists
end KKM.EinsteinPolarRotation

namespace KKM.EinsteinPolarRotation
open EinsteinPolarSpin EinsteinPolarLiftBridge EinsteinHodgeFrameTransport

/-- The two oriented Hodge actions can be prescribed independently. -/
theorem simultaneous_hodge_lift (S T : M)
    (hS : Sᵀ * S = 1) (dS : S.det = 1)
    (hT : Tᵀ * T = 1) (dT : T.det = 1) :
    ∃ Q : M4, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ hodgeChange 1 Q = S ∧
      hodgeChange 1 (D * Q * D) = T := by
  obtain ⟨P,hP,dP,pP,qP⟩ := positiveLift_exists S hS dS
  obtain ⟨R,hR,dR,pR,qR⟩ := positiveLift_exists T hT dT
  refine ⟨P * (D * R * D), orth4_mul hP (conj_orth R hR),
    det4_mul dP (conj_det R dR), ?_, ?_⟩
  · rw [hodgeChange_mul P (D * R * D) hP dP (conj_orth R hR) (conj_det R dR),
      qR, pP, one_mul]
  · rw [conj_mul, conj_conj, hodgeChange_mul (D * P * D) R
      (conj_orth P hP) (conj_det P dP) hR dR, pR, qP, mul_one]

/-- The transpose convention used by the adapted-frame test. -/
theorem simultaneous_frame_lift (S T : M)
    (hS : Sᵀ * S = 1) (dS : S.det = 1)
    (hT : Tᵀ * T = 1) (dT : T.det = 1) :
    ∃ Q : M4, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ hodgeChange 1 Q = Sᵀ ∧
      hodgeChange 1 (D * Q * D) = Tᵀ := by
  apply simultaneous_hodge_lift Sᵀ Tᵀ
  · simpa only [Matrix.transpose_transpose] using (Matrix.mul_eq_one_comm.mp hS)
  · simpa only [Matrix.det_transpose] using dS
  · simpa only [Matrix.transpose_transpose] using (Matrix.mul_eq_one_comm.mp hT)
  · simpa only [Matrix.det_transpose] using dT

#print axioms simultaneous_hodge_lift
#print axioms simultaneous_frame_lift
end KKM.EinsteinPolarRotation
