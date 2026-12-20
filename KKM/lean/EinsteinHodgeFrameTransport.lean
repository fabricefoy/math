import EinsteinRepeatedJacobi
import EinsteinWeylEigenline

/-! Orientation-preserving orthogonal changes of the two Hodge bases. -/

open scoped Matrix BigOperators

namespace KKM.EinsteinHodgeFrameTransport

open EinsteinRepeatedJacobi GibbonsHawkingFamily
open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)

abbrev Mat4 := Matrix I4 I4 ℝ

/-- The unnormalized signed Hodge basis. The electric entries have the
same sign in both bases. -/
noncomputable def basisForm (s : ℝ) (i : I3) : Mat4 := fun a b =>
  (if a = 0 ∧ b = i.succ then 1 else if b = 0 ∧ a = i.succ then -1 else 0) +
    s * (if a = cyclicLeft i ∧ b = cyclicRight i then 1
      else if b = cyclicLeft i ∧ a = cyclicRight i then -1 else 0)

private theorem s0 : (0 : I3).succ = (1 : I4) := rfl
private theorem s1 : (1 : I3).succ = (2 : I4) := rfl
private theorem s2 : (2 : I3).succ = (3 : I4) := rfl
private theorem l0 : cyclicLeft 0 = 2 := rfl
private theorem l1 : cyclicLeft 1 = 3 := rfl
private theorem l2 : cyclicLeft 2 = 1 := rfl
private theorem r0 : cyclicRight 0 = 3 := rfl
private theorem r1 : cyclicRight 1 = 1 := rfl
private theorem r2 : cyclicRight 2 = 2 := rfl

private theorem three (i : I3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem four (i : I4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

macro "signed_hodge_entries" : tactic =>
  `(tactic| simp (disch := decide) only [basisForm,selfDualCoeff,s0,s1,s2,l0,l1,l2,r0,r1,r2,
    Matrix.one_apply,Matrix.zero_apply, ↓if_pos, ↓if_neg, ↓reduceIte, mul_zero, mul_one, mul_neg,
    add_zero, zero_add, neg_add_cancel, one_mul])

theorem basisForm_positive (i : I3) (a b : I4) :
    basisForm 1 i a b = selfDualCoeff i a b := by
  rcases three i with rfl | rfl | rfl <;>
    rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;> signed_hodge_entries

private theorem basisForm_skew (s : ℝ) (i : I3) :
    (basisForm s i)ᵀ = -basisForm s i := by
  ext a b
  simp only [Matrix.transpose_apply,Matrix.neg_apply]
  rcases three i with rfl | rfl | rfl <;>
    rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;> signed_hodge_entries <;> ring

set_option maxHeartbeats 1500000 in
private theorem basisForm_orthogonal (s : ℝ) (hs : s = 1 ∨ s = -1) (i : I3) :
    basisForm s i * (basisForm s i)ᵀ = 1 := by
  rcases hs with rfl | rfl <;>
    ext a b <;> simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    rcases three i with rfl | rfl | rfl <;>
    rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;> signed_hodge_entries <;> norm_num

noncomputable def pfaff (M : Mat4) : ℝ :=
  M 0 1 * M 2 3 + M 0 2 * M 3 1 + M 0 3 * M 1 2

set_option maxHeartbeats 1800000 in
private theorem pfaff_pull_basis (s : ℝ) (i : I3) (Q : Mat4) :
    pfaff (Qᵀ * basisForm s i * Q) = s * Q.det := by
  have hdet := Matrix.det_succ_row_zero Q
  simp only [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply] at hdet
  change Q.det =
    (-1 : ℝ)^0 * Q 0 0 * ( Q 1 1*Q 2 2*Q 3 3 - Q 1 1*Q 2 3*Q 3 2 - Q 1 2*Q 2 1*Q 3 3 + Q 1 2*Q 2 3*Q 3 1 + Q 1 3*Q 2 1*Q 3 2 - Q 1 3*Q 2 2*Q 3 1) +
    (-1 : ℝ)^1 * Q 0 1 * ( Q 1 0*Q 2 2*Q 3 3 - Q 1 0*Q 2 3*Q 3 2 - Q 1 2*Q 2 0*Q 3 3 + Q 1 2*Q 2 3*Q 3 0 + Q 1 3*Q 2 0*Q 3 2 - Q 1 3*Q 2 2*Q 3 0) +
    (-1 : ℝ)^2 * Q 0 2 * ( Q 1 0*Q 2 1*Q 3 3 - Q 1 0*Q 2 3*Q 3 1 - Q 1 1*Q 2 0*Q 3 3 + Q 1 1*Q 2 3*Q 3 0 + Q 1 3*Q 2 0*Q 3 1 - Q 1 3*Q 2 1*Q 3 0) +
    (-1 : ℝ)^3 * Q 0 3 * ( Q 1 0*Q 2 1*Q 3 2 - Q 1 0*Q 2 2*Q 3 1 - Q 1 1*Q 2 0*Q 3 2 + Q 1 1*Q 2 2*Q 3 0 + Q 1 2*Q 2 0*Q 3 1 - Q 1 2*Q 2 1*Q 3 0) at hdet
  rw [hdet]
  norm_num
  rcases three i with rfl | rfl | rfl <;> simp only [pfaff,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    signed_hodge_entries <;> ring

/-- An orthogonal skew matrix with oriented Pfaffian ±1 is in the
corresponding Hodge subspace. The coefficients use its electric entries. -/
private theorem skew_chirality (M : Mat4) (hm : Mᵀ = -M) (ho : M * Mᵀ = 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hp : pfaff M = s) :
    ∀ j : I3, M (cyclicLeft j) (cyclicRight j) = s * M 0 j.succ := by
  have hsk (a b : I4) : M a b = -M b a := congrFun (congrFun hm b) a
  have hdiag (a : I4) : M a a = 0 := by linarith only [hsk a a]
  have hnorm (a : I4) : ∑ b, M a b * M a b = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using
      congrFun (congrFun ho a) a
  have h0 := hnorm 0
  have h1 := hnorm 1
  have h2 := hnorm 2
  have h3 := hnorm 3
  simp only [Fin.sum_univ_four,hdiag,zero_mul,mul_zero,zero_add,add_zero,
    hsk 1 0,hsk 2 0,hsk 3 0,hsk 1 3,hsk 2 1,hsk 3 2,neg_mul_neg] at h0 h1 h2 h3
  change M 0 1 * M 2 3 + M 0 2 * M 3 1 + M 0 3 * M 1 2 = s at hp
  intro j
  rcases hs with rfl | rfl
  · have hz : (M 2 3 - M 0 1)^2 + (M 3 1 - M 0 2)^2 +
        (M 1 2 - M 0 3)^2 = 0 := by
      linear_combination (h0 + h1 + h2 + h3) / 2 - 2 * hp
    have h01 : M 2 3 = M 0 1 := by nlinarith only [hz,sq_nonneg (M 3 1 - M 0 2),sq_nonneg (M 1 2 - M 0 3)]
    have h02 : M 3 1 = M 0 2 := by nlinarith only [hz,sq_nonneg (M 2 3 - M 0 1),sq_nonneg (M 1 2 - M 0 3)]
    have h03 : M 1 2 = M 0 3 := by nlinarith only [hz,sq_nonneg (M 2 3 - M 0 1),sq_nonneg (M 3 1 - M 0 2)]
    rcases three j with rfl | rfl | rfl
    · simpa only [s0,l0,r0,one_mul] using h01
    · simpa only [s1,l1,r1,one_mul] using h02
    · simpa only [s2,l2,r2,one_mul] using h03
  · have hz : (M 2 3 + M 0 1)^2 + (M 3 1 + M 0 2)^2 +
        (M 1 2 + M 0 3)^2 = 0 := by
      linear_combination (h0 + h1 + h2 + h3) / 2 + 2 * hp
    have h01 : M 2 3 = -M 0 1 := by nlinarith only [hz,sq_nonneg (M 3 1 + M 0 2),sq_nonneg (M 1 2 + M 0 3)]
    have h02 : M 3 1 = -M 0 2 := by nlinarith only [hz,sq_nonneg (M 2 3 + M 0 1),sq_nonneg (M 1 2 + M 0 3)]
    have h03 : M 1 2 = -M 0 3 := by nlinarith only [hz,sq_nonneg (M 2 3 + M 0 1),sq_nonneg (M 3 1 + M 0 2)]
    rcases three j with rfl | rfl | rfl
    · simpa only [s0,l0,r0,neg_one_mul] using h01
    · simpa only [s1,l1,r1,neg_one_mul] using h02
    · simpa only [s2,l2,r2,neg_one_mul] using h03

noncomputable def hodgeChange (s : ℝ) (Q : Mat4) : Block :=
  fun j i => (Qᵀ * basisForm s i * Q) 0 j.succ

theorem hodgeChange_pullback (s : ℝ) (hs : s = 1 ∨ s = -1) (Q : Mat4)
    (hQ : Qᵀ * Q = 1) (hd : Q.det = 1) (i : I3) (a b : I4) :
    (Qᵀ * basisForm s i * Q) a b = ∑ j, hodgeChange s Q j i * basisForm s j a b := by
  let M := Qᵀ * basisForm s i * Q
  have hQ' : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQ
  have hm : Mᵀ = -M := by
    simp only [M,Matrix.transpose_mul,Matrix.transpose_transpose,basisForm_skew,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have ho : M * Mᵀ = 1 := by
    simp only [M,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ',one_mul, ← Matrix.mul_assoc (basisForm s i),
      basisForm_orthogonal s hs i,one_mul,hQ]
  have hp : pfaff M = s := by
    change pfaff (Qᵀ * basisForm s i * Q) = s
    rw [pfaff_pull_basis,hd,mul_one]
  have hc := skew_chirality M hm ho s hs hp
  have hk (a b : I4) : M a b = -M b a := congrFun (congrFun hm b) a
  have hh (a : I4) : M a a = 0 := by linarith only [hk a a]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  change M a b = ∑ j, M 0 j.succ * basisForm s j a b
  rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three,s0,s1,s2,l0,l1,l2,r0,r1,r2] at h0 h1 h2 ⊢ <;>
    signed_hodge_entries <;>
    simp only [hh,hk 1 0,hk 2 0,hk 3 0,hk 3 2,hk 1 3,hk 2 1,h0,h1,h2] <;> ring

private theorem basisForm_gram (s : ℝ) (hs : s = 1 ∨ s = -1) (i j : I3) :
    Matrix.trace ((basisForm s i)ᵀ * basisForm s j) = 4 * (1 : Block) i j := by
  rcases hs with rfl | rfl <;>
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
    signed_hodge_entries <;> norm_num

theorem hodgeChange_orthogonal (s : ℝ) (hs : s = 1 ∨ s = -1) (Q : Mat4)
    (hQ : Qᵀ * Q = 1) (hd : Q.det = 1) :
    (hodgeChange s Q)ᵀ * hodgeChange s Q = 1 := by
  let U := hodgeChange s Q
  have hQ' : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQ
  have hpull (i : I3) : Qᵀ * basisForm s i * Q = ∑ j, U j i • basisForm s j := by
    ext a b
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hodgeChange_pullback s hs Q hQ hd i a b
  ext i j
  have ht : Matrix.trace ((Qᵀ * basisForm s i * Q)ᵀ * (Qᵀ * basisForm s j * Q)) =
      Matrix.trace ((basisForm s i)ᵀ * basisForm s j) := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ,hQ',one_mul,Matrix.trace_mul_comm Qᵀ]
    simp only [Matrix.mul_assoc,hQ',mul_one]
  rw [hpull i,hpull j] at ht
  have htrans : (∑ k, U k i • basisForm s k)ᵀ = ∑ k, U k i • (basisForm s k)ᵀ := by
    ext a b
    simp only [Matrix.sum_apply,Matrix.transpose_apply,Matrix.smul_apply]
  rw [htrans] at ht
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_sum,
    Matrix.trace_smul,basisForm_gram s hs,smul_eq_mul,Matrix.one_apply] at ht
  change (∑ k, U k i * U k j) = (1 : Block) i j
  simp only [ite_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at ht
  have hsum : (∑ k, U k j * (U k i * 4)) = 4 * (∑ k, U k i * U k j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum] at ht
  rw [Matrix.one_apply]
  by_cases hij : i = j <;> simp only [hij,if_true,if_false] at ht ⊢ <;> linarith only [ht]


open private KKM.EinsteinRepeatedJacobi.contract_outer from EinsteinRepeatedJacobi
open private KKM.GibbonsHawkingFamily.chiralBlock_tensorFromSelfDual from GibbonsHawkingFamilyJet

private theorem contract_selfDual (A : Block) (u v w z : V) :
    contract u v w z (tensorFromSelfDual A) =
      ((fun i => omega i u v) ⬝ᵥ A *ᵥ (fun j => omega j w z)) / 2 := by
  have hT : tensorFromSelfDual A =
      (2 : ℝ)⁻¹ • ∑ i, ∑ j, A i j • (fun a b c d =>
        selfDualCoeff i a b * selfDualCoeff j c d) := by
    funext a b c d
    simp only [tensorFromSelfDual,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,div_eq_mul_inv,
      Finset.mul_sum]
    rw [mul_comm _ ((2 : ℝ)⁻¹)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ho (i j : I3) : contract u v w z (fun a b c d =>
      selfDualCoeff i a b * selfDualCoeff j c d) = omega i u v * omega j w z :=
    KKM.EinsteinRepeatedJacobi.contract_outer u v w z _ _
  rw [hT]
  simp only [map_smul,map_sum,smul_eq_mul,ho,Matrix.mulVec,dotProduct,div_eq_mul_inv]
  rw [mul_comm _ ((2 : ℝ)⁻¹)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem omega_columns (Q : Mat4) (i : I3) (a b : I4) :
    omega i (fun j => Q j a) (fun j => Q j b) = (Qᵀ * basisForm 1 i * Q) a b := by
  simp only [omega,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum,
    basisForm_positive]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem pullback_selfDual (Q : Mat4) (hQ : Qᵀ * Q = 1) (hd : Q.det = 1)
    (A : Block) (a b c d : I4) :
    contract (fun i => Q i a) (fun i => Q i b) (fun i => Q i c) (fun i => Q i d)
      (tensorFromSelfDual A) =
      tensorFromSelfDual (hodgeChange 1 Q * A * (hodgeChange 1 Q)ᵀ) a b c d := by
  rw [contract_selfDual]
  let U := hodgeChange 1 Q
  let w (a b : I4) := fun i => selfDualCoeff i a b
  have h (a b : I4) : (fun i => omega i (fun j => Q j a) (fun j => Q j b)) = w a b ᵥ* U := by
    funext i
    rw [omega_columns,hodgeChange_pullback 1 (Or.inl rfl) Q hQ hd i a b]
    simp only [Matrix.vecMul,dotProduct,U,w,basisForm_positive,mul_comm]
  rw [h a b,h c d,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
    ← Matrix.mulVec_transpose U,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,← Matrix.dotProduct_mulVec]
  simp only [tensorFromSelfDual,Matrix.mulVec,dotProduct,w,Finset.mul_sum,Matrix.mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def outer (u v : I3 → ℝ) : Block := fun i j => u i * v j

theorem conjugate_repeatedBlock (U : Block) (hU : Uᵀ * U = 1)
    (n : I3 → ℝ) (s r : ℝ) :
    U * repeatedBlock n s r * Uᵀ = repeatedBlock (U *ᵥ n) s r := by
  have h (n : I3 → ℝ) : repeatedBlock n s r = r • (1 : Block) + (s-r) • outer n n := by
    ext i j
    simp only [repeatedBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,outer,mul_ite,
      mul_zero,mul_one]
    ring
  have hleft (u v : I3 → ℝ) : U * outer u v = outer (U *ᵥ u) v := by
    ext i j
    simp only [Matrix.mul_apply,outer,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
  have hright (u v : I3 → ℝ) : outer u v * Uᵀ = outer u (U *ᵥ v) := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,outer,Matrix.mulVec,dotProduct,
      Finset.mul_sum,mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hleft,hright,
    Matrix.mul_eq_one_comm.mp hU]

theorem hodgeChange_one (s : ℝ) : hodgeChange s 1 = 1 := by
  ext i j
  simp only [hodgeChange,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> signed_hodge_entries

private theorem dot_transport (U : Block) (hU : Uᵀ * U = 1) (n : I3 → ℝ) :
    (U *ᵥ n) ⬝ᵥ (U *ᵥ n) = n ⬝ᵥ n := by
  have h : (U *ᵥ n) ᵥ* U = n := by
    calc
      _ = n ᵥ* (Uᵀ * U) := Matrix.vecMul_mulVec U U n
      _ = n := by rw [hU,Matrix.vecMul_one]
  rw [Matrix.dotProduct_mulVec,h]

/-- The trace formula recovers the same nonzero gap after the
orthogonal conjugation of the trace-free repeated block. -/
theorem gap_conjugate_repeatedBlock (U : Block) (hU : Uᵀ * U = 1)
    (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) {d : ℝ} (hd : d ≠ 0) :
    EinsteinWeylEigenline.gap (U * repeatedBlock n (2 * d / 3) (-d / 3) * Uᵀ) = d := by
  rw [conjugate_repeatedBlock U hU]
  exact EinsteinWeylEigenline.gap_of_repeated (U *ᵥ n) ((dot_transport U hU n).trans hn) hd

section Metric

open GaussLemma WeylJacobiCompression CoordinateCurvature CovariantJacobi ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def frameMatrix (B : Pairing E) (e f : I4 → E) : Mat4 :=
  fun i j => B (e i) (f j)

theorem frameMatrix_orthogonal (B : Pairing E) (e f : I4 → E)
    (he : MetricFrame B e) (hf : ∀ i j, B (f i) (f j) = if i = j then 1 else 0) :
    (frameMatrix B e f)ᵀ * frameMatrix B e f = 1 := by
  ext i j
  have h := congrArg (fun v => B v (f j)) (he.expand (f i))
  simpa only [frameMatrix,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,
    map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hf] using h

/-- The orthonormal Ricci contraction is independent of the frame. -/
theorem ricci_change_frame (Γ : Symbols E) (x : E) (B : Pairing E) (e f : I4 → E)
    (he : MetricFrame B e) (hf : ∀ i j, B (f i) (f j) = if i = j then 1 else 0) :
    ricci Γ x f = ricci Γ x e := by
  classical
  ext v
  let Q := frameMatrix B e f
  have hQ : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp (frameMatrix_orthogonal B e f he hf)
  have hrow (j k : I4) : (∑ i, Q j i * Q k i) = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using congrFun (congrFun hQ j) k
  have hsum₁ (s : Finset I4) (u : I4 → E) (w : E) :
      riemann Γ x v (∑ i ∈ s, u i) w = ∑ i ∈ s, riemann Γ x v (u i) w := by
    induction s using Finset.induction_on with
    | empty => simp [riemann]
    | @insert a s ha ih => rw [Finset.sum_insert ha,riemann_add_middle,ih,Finset.sum_insert ha]
  have hsum₂ (s : Finset I4) (u : I4 → E) (w : E) :
      riemann Γ x v w (∑ i ∈ s, u i) = ∑ i ∈ s, riemann Γ x v w (u i) := by
    induction s using Finset.induction_on with
    | empty => simp [riemann]
    | @insert a s ha ih => rw [Finset.sum_insert ha,riemann_add_last,ih,Finset.sum_insert ha]
  have hf' (i : I4) : (∑ j, Q j i • e j) = f i := he.expand (f i)
  change (∑ i, riemann Γ x v (f i) (f i)) = ∑ i, riemann Γ x v (e i) (e i)
  have h (i : I4) : riemann Γ x v (f i) (f i) =
      ∑ j, ∑ k, (Q j i * Q k i) • riemann Γ x v (e j) (e k) := by
    rw [← hf' i,hsum₁]
    simp only [hsum₂,riemann_smul_middle,riemann_smul_last,Finset.smul_sum,smul_smul,mul_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [show (∀ j : I4, (∑ i : I4, ∑ k : I4,
    (Q j i * Q k i) • riemann Γ x v (e j) (e k)) = ∑ k : I4, ∑ i : I4,
    (Q j i * Q k i) • riemann Γ x v (e j) (e k)) from fun _ => Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hrow,ite_smul,one_smul,zero_smul]
  simp

/-- Transport the metric dual of the same signed positive Weyl form. -/
theorem signed_form_change_frame (B : Pairing E) (e f : I4 → E) (he : MetricFrame B e)
    (hd : (frameMatrix B e f).det = 1) (hf : ∀ i j, B (f i) (f j) = if i = j then 1 else 0)
    (I : E →L[ℝ] E) (n : I3 → ℝ)
    (hform : ∀ i j, B (I (e i)) (e j) = ∑ k, n k * selfDualCoeff k i j)
    (a b : I4) :
    B (I (f a)) (f b) =
      ∑ j, (hodgeChange 1 (frameMatrix B e f) *ᵥ n) j * selfDualCoeff j a b := by
  let Q := frameMatrix B e f
  let U := hodgeChange 1 Q
  have hQ := frameMatrix_orthogonal B e f he hf
  have he' (i : I4) : ∑ k, Q k i • e k = f i := he.expand (f i)
  rw [← he' a,← he' b]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,hform]
  have h₁ (i : I3) : omega i (fun j => Q j a) (fun j => Q j b) =
      ∑ j, U j i * selfDualCoeff j a b := by
    rw [omega_columns]
    simpa only [U,basisForm_positive] using hodgeChange_pullback 1 (Or.inl rfl) Q hQ hd i a b
  calc
    _ = ∑ i, n i * omega i (fun j => Q j a) (fun j => Q j b) := by
      simp only [omega,Fin.sum_univ_four,Fin.sum_univ_three]
      ring
    _ = _ := by
      simp only [h₁,Matrix.mulVec,dotProduct,Fin.sum_univ_three,U,Q]
      ring

/-- Both Hodge blocks and the signed repeated-block coefficients are
preserved by the actual oriented orthonormal change of frame. -/
theorem actual_repeated_frame_transport (m : MetricConnection E) {x : E} (κ : ℝ)
    (e f : I4 → E) (he : MetricFrame (m.g x) e) (hf : MetricFrame (m.g x) f)
    (hfo : ∀ i j, m.g x (f i) (f j) = if i = j then 1 else 0)
    (hd : (frameMatrix (m.g x) e f).det = 1)
    (hN : m.domain ∈ nhds x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x)
    (hRic : ricci m.Γ x e = κ • ContinuousLinearMap.id ℝ E)
    (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (s r : ℝ)
    (hm : ∀ i j, chiralBlock (metricWeylTensor m x e) (-1) (-1) i j = 0)
    (hp : chiralBlock (metricWeylTensor m x e) 1 1 = repeatedBlock n s r) :
    let n' := hodgeChange 1 (frameMatrix (m.g x) e f) *ᵥ n
    ricci m.Γ x f = κ • ContinuousLinearMap.id ℝ E ∧ n' ⬝ᵥ n' = 1 ∧
    (∀ σ τ i j, chiralBlock (metricWeylTensor m x f) σ τ i j =
      ((1 + σ) * (1 + τ) / 4) * repeatedBlock n' s r i j) := by
  let Q := frameMatrix (m.g x) e f
  let U := hodgeChange 1 Q
  have hQ := frameMatrix_orthogonal (m.g x) e f he hfo
  have hU := hodgeChange_orthogonal 1 (Or.inl rfl) Q hQ hd
  have hRic' := (ricci_change_frame m.Γ x (m.g x) e f he hfo).trans hRic
  have hW := reconstruct_one_sided (metricWeylTensor_symmetries m hN hg hΓ e he κ hRic) hm
  rw [hp] at hW
  have hW' : metricWeylTensor m x f = tensorFromSelfDual (repeatedBlock (U *ᵥ n) s r) := by
    funext a b c d
    rw [metricWeylTensor_change_frame m x κ e f he hf hRic hRic',hW]
    change contract (fun i => Q i a) (fun i => Q i b) (fun i => Q i c) (fun i => Q i d) _ = _
    rw [pullback_selfDual Q hQ hd,conjugate_repeatedBlock U hU]
  refine ⟨hRic',(dot_transport U hU n).trans hn,?_⟩
  intro σ τ i j
  rw [hW',KKM.GibbonsHawkingFamily.chiralBlock_tensorFromSelfDual]

end Metric

end KKM.EinsteinHodgeFrameTransport

#print axioms KKM.EinsteinHodgeFrameTransport.hodgeChange_pullback
#print axioms KKM.EinsteinHodgeFrameTransport.actual_repeated_frame_transport
#print axioms KKM.EinsteinHodgeFrameTransport.gap_conjugate_repeatedBlock
