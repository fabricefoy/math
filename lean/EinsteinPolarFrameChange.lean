import EinsteinPolarClassification

/-! Orthogonal transport for the selected-normal test. -/
open scoped Matrix BigOperators
noncomputable section
namespace KKM.EinsteinPolarFrameChange
open EinsteinRepeatedJacobi EinsteinPolarObstruction EinsteinPolarCyclic
  EinsteinPolarMixed EinsteinPolarClassification
abbrev V := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def slot₁ (U v Z : V) (R : Tensor) : V →ₗ[ℝ] ℝ where
  toFun x := contract x U v Z R
  map_add' x y := by
    simp only [contract_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [contract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    ring

private def slot₂ (x v Z : V) (R : Tensor) : V →ₗ[ℝ] ℝ where
  toFun U := contract x U v Z R
  map_add' U W := by
    simp only [contract_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c U := by
    simp only [contract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    ring

private def slot₃ (x U Z : V) (R : Tensor) : V →ₗ[ℝ] ℝ where
  toFun v := contract x U v Z R
  map_add' v w := by
    simp only [contract_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [contract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    ring

private def slot₄ (x U v : V) (R : Tensor) : V →ₗ[ℝ] ℝ where
  toFun Z := contract x U v Z R
  map_add' Z W := by
    simp only [contract_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Z := by
    simp only [contract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    ring

/-- Pull back the four slots along Q, in the standard frame. -/
def pull (Q : Mat) (R : Tensor) : Tensor :=
  fun a b c d => contract (Q *ᵥ Pi.single a 1) (Q *ᵥ Pi.single b 1)
    (Q *ᵥ Pi.single c 1) (Q *ᵥ Pi.single d 1) R

private theorem vec_expand (Q : Mat) (x : V) :
    Q *ᵥ x = ∑ i, x i • (Q *ᵥ Pi.single i 1) := by
  ext a
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem contract_basis (R : Tensor) (a b c d : Fin 4) :
    contract (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1) R =
      R a b c d := by
  simp [contract_apply, Pi.single_apply, ite_mul, mul_ite]

private theorem contract_coordinates (x U v Z : V) (R : Tensor) :
    contract x U v Z R =
      ∑ a, ∑ b, ∑ c, ∑ d, x a * U b * v c * Z d *
        contract (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1) R := by
  simp only [contract_basis]
  exact contract_apply x U v Z R

private theorem sum₁ (f : Fin 4 → V) (U v Z : V) (R : Tensor) :
    contract (∑ i, f i) U v Z R = ∑ i, contract (f i) U v Z R :=
  map_sum (slot₁ U v Z R) f Finset.univ

private theorem smul₁ (c : ℝ) (x : V) (U v Z : V) (R : Tensor) :
    contract (c • x) U v Z R = c * contract x U v Z R :=
  (slot₁ U v Z R).map_smul c x

private theorem sum₂ (f : Fin 4 → V) (x v Z : V) (R : Tensor) :
    contract x (∑ i, f i) v Z R = ∑ i, contract x (f i) v Z R :=
  map_sum (slot₂ x v Z R) f Finset.univ

private theorem smul₂ (c : ℝ) (U : V) (x v Z : V) (R : Tensor) :
    contract x (c • U) v Z R = c * contract x U v Z R :=
  (slot₂ x v Z R).map_smul c U

private theorem sum₃ (f : Fin 4 → V) (x U Z : V) (R : Tensor) :
    contract x U (∑ i, f i) Z R = ∑ i, contract x U (f i) Z R :=
  map_sum (slot₃ x U Z R) f Finset.univ

private theorem smul₃ (c : ℝ) (v : V) (x U Z : V) (R : Tensor) :
    contract x U (c • v) Z R = c * contract x U v Z R :=
  (slot₃ x U Z R).map_smul c v

private theorem sum₄ (f : Fin 4 → V) (x U v : V) (R : Tensor) :
    contract x U v (∑ i, f i) R = ∑ i, contract x U v (f i) R :=
  map_sum (slot₄ x U v R) f Finset.univ

private theorem smul₄ (c : ℝ) (Z : V) (x U v : V) (R : Tensor) :
    contract x U v (c • Z) R = c * contract x U v Z R :=
  (slot₄ x U v R).map_smul c Z

/-- Contraction after pulling back equals contraction on the transformed vectors. -/
theorem contract_pull (Q : Mat) (R : Tensor) (x U v Z : V) :
    contract x U v Z (pull Q R) =
      contract (Q *ᵥ x) (Q *ᵥ U) (Q *ᵥ v) (Q *ᵥ Z) R := by
  rw [vec_expand Q x, vec_expand Q U, vec_expand Q v, vec_expand Q Z]
  simp only [sum₁, smul₁]
  simp only [sum₂, smul₂]
  simp only [sum₃, smul₃]
  simp only [sum₄, smul₄]
  rw [contract_coordinates x U v Z (pull Q R)]
  simp only [contract_basis, pull, Finset.mul_sum, mul_assoc]


/-- Orthogonal matrices preserve the coordinate inner product. -/
theorem dot_push (Q : Mat) (hQ : Qᵀ * Q = 1) (x y : V) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

private theorem push_inverse (Q : Mat) (hQ : Qᵀ * Q = 1) (x : V) :
    Q *ᵥ (Qᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, (Matrix.mul_eq_one_comm.mp hQ), Matrix.one_mulVec]

/-- The Jacobi vector for a pulled tensor is the transpose transform of
its original Jacobi vector. -/
theorem jacobi_pull (Q : Mat) (R : Tensor) (U v : V) :
    jacobi (pull Q R) U v = Qᵀ *ᵥ jacobi R (Q *ᵥ U) (Q *ᵥ v) := by
  have hh (x : V) : x ⬝ᵥ jacobi (pull Q R) U v =
      (Q *ᵥ x) ⬝ᵥ jacobi R (Q *ᵥ U) (Q *ᵥ v) := by
    rw [← contract_jacobi_dot, contract_pull, contract_jacobi_dot]
  ext i
  have hi := hh (Pi.single i 1)
  rw [single_dotProduct, one_mul] at hi
  rw [hi]
  rw [Matrix.mulVec_transpose]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]

/-- Both powers in the selected-normal test transform by the same
orthogonal change of coordinates. -/
theorem passes_pull_iff (Q : Mat) (hQ : Qᵀ * Q = 1) (R : Tensor) (v w ν : V) :
    Passes (pull Q R) v w ν ↔ Passes R (Q *ᵥ v) (Q *ᵥ w) (Q *ᵥ ν) := by
  simp only [Passes, contract_pull, jacobi_pull, Matrix.mulVec_add,
    Matrix.mulVec_smul, push_inverse Q hQ]

private theorem frame_push (Q : Mat) (hQ : Qᵀ * Q = 1) {v w ν : V}
    (hf : PolarFrame v w ν) : PolarFrame (Q *ᵥ v) (Q *ᵥ w) (Q *ᵥ ν) := by
  simpa only [PolarFrame, dot_push Q hQ] using hf

/-- The selected-normal condition is independent of the orthonormal
frame used to encode the tensor. Reflections are allowed. -/
theorem hasSelected_pull_iff (Q : Mat) (hQ : Qᵀ * Q = 1) (R : Tensor) :
    HasSelected (pull Q R) ↔ HasSelected R := by
  constructor
  · rintro ⟨v,w,ν,hf,hp⟩
    exact ⟨Q *ᵥ v, Q *ᵥ w, Q *ᵥ ν, frame_push Q hQ hf,
      (passes_pull_iff Q hQ R v w ν).mp hp⟩
  · rintro ⟨v,w,ν,hf,hp⟩
    have hQt : Qᵀᵀ * Qᵀ = 1 := by
      simpa only [Matrix.transpose_transpose] using Matrix.mul_eq_one_comm.mp hQ
    refine ⟨Qᵀ *ᵥ v, Qᵀ *ᵥ w, Qᵀ *ᵥ ν, frame_push Qᵀ hQt hf, ?_⟩
    apply (passes_pull_iff Q hQ R _ _ _).mpr
    simpa only [push_inverse Q hQ] using hp

end KKM.EinsteinPolarFrameChange

#print axioms KKM.EinsteinPolarFrameChange.contract_pull
#print axioms KKM.EinsteinPolarFrameChange.jacobi_pull
#print axioms KKM.EinsteinPolarFrameChange.passes_pull_iff
#print axioms KKM.EinsteinPolarFrameChange.hasSelected_pull_iff
