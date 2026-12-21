import EinsteinPolarObstruction

/-! Cyclic single-block test for the algebraic polar criterion. -/
open scoped Matrix BigOperators
noncomputable section
namespace KKM.EinsteinPolarCyclic

open EinsteinRepeatedJacobi EinsteinPolarObstruction
open GibbonsHawkingFamily (selfDualCoeff tensorFromSelfDual)
abbrev V := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

private theorem contract_outer (x U y Z : V) (A B : Fin 4 → Fin 4 → ℝ) :
    contract x U y Z (fun a b c d => A a b * B c d) =
      (∑ a, ∑ b, A a b * x a * U b) * (∑ c, ∑ d, B c d * y c * Z d) := by
  calc
    contract x U y Z (fun a b c d => A a b * B c d) =
        ∑ a, ∑ b, ∑ c, ∑ d, (A a b * x a * U b) * (B c d * y c * Z d) := by
      rw [contract_apply]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]


theorem contract_selfDual (A : Matrix (Fin 3) (Fin 3) ℝ) (x U y Z : V) :
    contract x U y Z (tensorFromSelfDual A) =
      ((fun i => omega i x U) ⬝ᵥ (A *ᵥ (fun i => omega i y Z))) / 2 := by
  have hT : tensorFromSelfDual A =
      (2 : ℝ)⁻¹ • ∑ i, ∑ j, A i j • (fun a b c d =>
        selfDualCoeff i a b * selfDualCoeff j c d) := by
    funext a b c d
    simp only [tensorFromSelfDual, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      div_eq_mul_inv, Finset.mul_sum]
    rw [mul_comm _ ((2 : ℝ)⁻¹)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ho (i j : Fin 3) : contract x U y Z (fun a b c d =>
      selfDualCoeff i a b * selfDualCoeff j c d) = omega i x U * omega j y Z :=
    contract_outer x U y Z _ _
  rw [hT]
  simp only [map_smul, map_sum, smul_eq_mul, ho, Matrix.mulVec, dotProduct, div_eq_mul_inv]
  rw [mul_comm _ ((2 : ℝ)⁻¹)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem omega_swap (i : Fin 3) (x y : V) : omega i x y = -omega i y x := by
  fin_cases i <;> hodge_coords <;> ring

private theorem omega_complete (U x y : V) :
    ∑ i, omega i x U * omega i y U =
      (U ⬝ᵥ U) * (x ⬝ᵥ y) - (x ⬝ᵥ U) * (y ⬝ᵥ U) := by
  hodge_coords
  ring

/-- Coordinates of the positive Hodge frame at U. -/
def coords (U v : V) : Fin 3 → ℝ := fun i => omega i v U

/-- The inverse Hodge frame map on U perpendicular, for unit U. -/
noncomputable def liftVec (U : V) (z : Fin 3 → ℝ) : V := -axis z U

theorem lift_dot (U : V) (z : Fin 3 → ℝ) (v : V) :
    liftVec U z ⬝ᵥ v = z ⬝ᵥ coords U v := by
  rw [liftVec, neg_dotProduct, axis_pair]
  simp only [dotProduct, coords]
  simp_rw [omega_swap _ U v]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem lift_coords (U v : V) (hU : U ⬝ᵥ U = 1) (hv : v ⬝ᵥ U = 0) :
    liftVec U (coords U v) = v := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro w
  rw [sub_dotProduct, lift_dot]
  change (∑ i, omega i v U * omega i w U) - v ⬝ᵥ w = 0
  rw [omega_complete, hU, hv]
  ring

private theorem axis_add_index (n m : Fin 3 → ℝ) (U : V) :
    axis (n + m) U = axis n U + axis m U := by
  ext i
  simp only [axis, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem axis_dot (n m : Fin 3 → ℝ) (U : V) :
    axis n U ⬝ᵥ axis m U = (n ⬝ᵥ m) * (U ⬝ᵥ U) := by
  have h := axis_norm (n + m) U
  rw [axis_add_index] at h
  simp only [add_dotProduct, dotProduct_add] at h
  rw [dotProduct_comm (axis m U) (axis n U), dotProduct_comm m n] at h
  linear_combination (1/2) * h - (1/2) * (axis_norm n U) - (1/2) * (axis_norm m U)

theorem coords_lift (U : V) (z : Fin 3 → ℝ) (hU : U ⬝ᵥ U = 1) :
    coords U (liftVec U z) = z := by
  ext i
  have hh : liftVec U (Pi.single i 1) ⬝ᵥ liftVec U z = z i := by
    simp only [liftVec, neg_dotProduct, dotProduct_neg, neg_neg, axis_dot,
      hU, mul_one, single_dotProduct, one_mul]
  rw [lift_dot, single_dotProduct, one_mul] at hh
  exact hh

theorem lift_perp (U : V) (z : Fin 3 → ℝ) : liftVec U z ⬝ᵥ U = 0 := by
  simp only [liftVec, neg_dotProduct, axis_orthogonal, neg_zero]

private theorem coords_add (U v w : V) : coords U (v + w) = coords U v + coords U w := by
  ext i
  simp only [coords, omega, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem coords_smul (U : V) (c : ℝ) (v : V) : coords U (c • v) = c • coords U v := by
  ext i
  simp only [coords, omega, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem lift_smul (U : V) (c : ℝ) (z : Fin 3 → ℝ) :
    liftVec U (c • z) = c • liftVec U z := by
  have h : axis (c • z) U = c • axis z U := by
    ext i
    simp only [axis, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [liftVec, h, smul_neg]

private theorem lift_add (U : V) (z w : Fin 3 → ℝ) :
    liftVec U (z + w) = liftVec U z + liftVec U w := by
  simp only [liftVec, axis_add_index, neg_add_rev]
  abel

/-- The Jacobi vector of the Einstein scalar term plus a positive Weyl block. -/
theorem jacobi_single_block (k : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (U v : V) (hU : U ⬝ᵥ U = 1) (hv : v ⬝ᵥ U = 0) :
    jacobi (k • spaceForm + tensorFromSelfDual A) U v =
      k • v + (1/2 : ℝ) • liftVec U (A *ᵥ coords U v) := by
  ext i
  have he := lift_dot U (A *ᵥ coords U v) (Pi.single i 1 : V)
  rw [dotProduct_single, mul_one, dotProduct_comm (A *ᵥ coords U v)] at he
  change contract (Pi.single i 1) U v U (k • spaceForm + tensorFromSelfDual A) = _
  rw [map_add, map_smul, contract_spaceForm, contract_selfDual]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, single_dotProduct, one_mul,
    hU, dotProduct_comm U v, hv, mul_zero, sub_zero, mul_one]
  change k * v i + _ = k * v i + 1 / 2 * _
  change k * v i + ((coords U (Pi.single i 1) ⬝ᵥ A *ᵥ coords U v) / 2) = _
  rw [he]
  ring

private theorem axis_add_vec (a : Fin 3 → ℝ) (u v : V) :
    axis a (u + v) = axis a u + axis a v := by
  ext i
  simp only [axis, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem axis_smul_vec (a : Fin 3 → ℝ) (c : ℝ) (u : V) :
    axis a (c • u) = c • axis a u := by
  ext i
  simp only [axis, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem axis_square (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a = 1) (u : V) :
    axis a (axis a u) = -u := by
  ext i
  simp only [axis_squared, ha, neg_one_mul, Pi.neg_apply]

private theorem coords_neg (U v : V) : coords U (-v) = -coords U v := by
  simpa only [neg_one_smul ℝ] using coords_smul U (-1) v

private theorem lift_zero (U : V) : liftVec U 0 = 0 := by
  ext i
  simp [liftVec, axis]

theorem contract_single_block (k : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (T U v : V) :
    contract T U v U (k • spaceForm + tensorFromSelfDual A) =
      k * ((T ⬝ᵥ v) * (U ⬝ᵥ U) - (T ⬝ᵥ U) * (U ⬝ᵥ v)) +
        (coords U T ⬝ᵥ (A *ᵥ coords U v)) / 2 := by
  rw [map_add, map_smul, contract_spaceForm, contract_selfDual]
  simp only [smul_eq_mul]
  rw [dotProduct_comm U v]
  rfl

/-- An orthonormal frame for the plane and its chosen unit normal. -/
def PolarFrame (v w ν : V) : Prop :=
  v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧ ν ⬝ᵥ ν = 1 ∧
    v ⬝ᵥ w = 0 ∧ ν ⬝ᵥ v = 0 ∧ ν ⬝ᵥ w = 0

/-- The selected normal passes if the two Jacobi powers do not both
have zero component along the in-plane direction perpendicular to U. -/
def Passes (R : Tensor) (v w ν : V) : Prop :=
  ∀ x y : ℝ, x^2 + y^2 = 1 →
    let U := x • v + y • w
    let T := (-y) • v + x • w
    contract T U ν U R ≠ 0 ∨ contract T U (jacobi R U ν) U R ≠ 0

def HasSelected (R : Tensor) : Prop :=
  ∃ v w ν, PolarFrame v w ν ∧ Passes R v w ν

/-- A cyclic covector separates the first three moments. -/
def Cyclic (A : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) : Prop :=
  ∀ z : Fin 3 → ℝ, a ⬝ᵥ z = 0 → a ⬝ᵥ (A *ᵥ z) = 0 →
    a ⬝ᵥ (A *ᵥ (A *ᵥ z)) = 0 → z = 0

private theorem exists_unit_perp (a : Fin 3 → ℝ) :
    ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧ b ⬝ᵥ a = 0 := by
  obtain ⟨x,y,hxy,h⟩ := EinsteinPolarPlane.unit_direction_annihilates (a 0) (a 1)
  refine ⟨![x,y,0],?_,?_⟩
  · simpa [dotProduct, Fin.sum_univ_three, pow_two] using hxy
  · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h

set_option maxHeartbeats 2500000 in
/-- A single positive block with a cyclic covector supplies a plane and
selected normal for the actual tensor, including its scalar term. -/
theorem selected_of_cyclic (k : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a = 1) (hc : Cyclic A a) :
    HasSelected (k • spaceForm + tensorFromSelfDual A) := by
  obtain ⟨b,hb,hba⟩ := exists_unit_perp a
  let e : V := Pi.single 0 1
  let w := axis a e
  let ν := axis b e
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hw : w ⬝ᵥ w = 1 := by rw [show w = axis a e from rfl, axis_dot, ha, he, one_mul]
  have hn : ν ⬝ᵥ ν = 1 := by rw [show ν = axis b e from rfl, axis_dot, hb, he, one_mul]
  have hew : e ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans (axis_orthogonal a e)
  have hne : ν ⬝ᵥ e = 0 := axis_orthogonal b e
  have hnw : ν ⬝ᵥ w = 0 := by rw [show ν = axis b e from rfl, show w = axis a e from rfl, axis_dot, hba, zero_mul]
  refine ⟨e,w,ν,⟨he,hw,hn,hew,hne,hnw⟩,?_⟩
  intro x y hxy
  let U := x • e + y • w
  let T := (-y) • e + x • w
  change contract T U ν U _ ≠ 0 ∨ contract T U (jacobi _ U ν) U _ ≠ 0
  have hU : U ⬝ᵥ U = 1 := by
    simp only [U, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, he, hw, hew, dotProduct_comm w e]
    nlinarith only [hxy]
  have hT : T = axis a U := by
    simp only [T, U, axis_add_vec, axis_smul_vec, show w = axis a e from rfl,
      axis_square a ha]
    module
  have hνU : ν ⬝ᵥ U = 0 := by
    simp only [U, dotProduct_add, dotProduct_smul, hne, hnw, smul_eq_mul, mul_zero, add_zero]
  have hTν : T ⬝ᵥ ν = 0 := by
    simp only [T, add_dotProduct, smul_dotProduct, dotProduct_comm e ν, dotProduct_comm w ν,
      hne, hnw, smul_eq_mul, mul_zero, add_zero]
  have hTU : T ⬝ᵥ U = 0 := by rw [hT]; exact axis_orthogonal a U
  have hqT : coords U T = -a := by
    have h := coords_lift U a hU
    change coords U (-axis a U) = a at h
    rw [coords_neg, ← hT] at h
    exact neg_eq_iff_eq_neg.mp h
  let q := coords U ν
  have haq : a ⬝ᵥ q = 0 := by
    have h := lift_dot U a ν
    change (-axis a U) ⬝ᵥ ν = a ⬝ᵥ q at h
    rw [← hT, neg_dotProduct, hTν, neg_zero] at h
    exact h.symm
  have hq : q ≠ 0 := by
    intro h
    have hh := lift_coords U ν hU hνU
    change liftVec U q = ν at hh
    rw [h, lift_zero] at hh
    rw [← hh, zero_dotProduct] at hn
    norm_num at hn
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have hAq : a ⬝ᵥ (A *ᵥ q) = 0 := by
    rw [contract_single_block, hU, hTU, hTν, hqT] at h₁
    simp only [neg_dotProduct, mul_zero, zero_mul, sub_zero, zero_add] at h₁
    change -(a ⬝ᵥ (A *ᵥ q)) / 2 = 0 at h₁
    linarith only [h₁]
  let J := jacobi (k • spaceForm + tensorFromSelfDual A) U ν
  have hJ : J = k • ν + (1/2 : ℝ) • liftVec U (A *ᵥ q) :=
    jacobi_single_block k A U ν hU hνU
  have hJU : U ⬝ᵥ J = 0 := by
    rw [hJ, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_comm U ν, hνU]
    rw [dotProduct_comm U (liftVec U _), lift_perp]
    simp

  have hTJ : T ⬝ᵥ J = 0 := by
    rw [hJ, dotProduct_add, dotProduct_smul, dotProduct_smul, hTν,
      dotProduct_comm T (liftVec U _), lift_dot, hqT, dotProduct_neg,
      dotProduct_comm (A *ᵥ q) a, hAq]
    simp
  have hqJ : coords U J = k • q + (1/2 : ℝ) • (A *ᵥ q) := by
    rw [hJ, coords_add, coords_smul, coords_smul, coords_lift U _ hU]
  have hAAq : a ⬝ᵥ (A *ᵥ (A *ᵥ q)) = 0 := by
    change contract T U J U _ = 0 at h₂
    rw [contract_single_block, hU, hTU, hTJ, hqT, hqJ,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h₂
    simp only [neg_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
      zero_mul, zero_add, mul_zero, sub_zero] at h₂
    rw [hAq] at h₂
    linarith only [h₂]
  exact hq (hc q haq hAq hAAq)

/-- Distinct diagonal eigenvalues give a cyclic covector. -/
theorem cyclic_diagonal {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) :
    let a : Fin 3 → ℝ := ![1/3, 2/3, 2/3]
    a ⬝ᵥ a = 1 ∧ Cyclic (Matrix.diagonal ![α,β,γ]) a := by
  dsimp only
  constructor
  · norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro z h₀ h₁ h₂
    simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal,
      Matrix.vecHead, Matrix.vecTail, Function.comp_def] at h₀ h₁ h₂
    have h0 : z 0 + 2 * z 1 + 2 * z 2 = 0 := by linarith only [h₀]
    have h1 : α * z 0 + β * (2*z 1) + γ * (2*z 2) = 0 := by linarith only [h₁]
    have h2 : α^2 * z 0 + β^2 * (2*z 1) + γ^2 * (2*z 2) = 0 := by
      linear_combination 3 * h₂
    obtain ⟨hz0,hz1,hz2⟩ := EinsteinPolarPlane.simple_block_exclusion hαβ hαγ hβγ
      h0 h1 h2
    ext i
    fin_cases i <;> simp_all

/-- Orthogonal change of the three-dimensional Hodge basis preserves cyclicity. -/
theorem cyclic_of_orthogonal_diagonalization
    (A Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (hQ : Qᵀ * Q = 1) (hA : A * Q = Q * Matrix.diagonal d)
    {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (hc : Cyclic (Matrix.diagonal d) a) :
    (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) = 1 ∧ Cyclic A (Q *ᵥ a) := by
  have hQ' : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQ
  have hiso (u v : Fin 3 → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
    rw [← Matrix.vecMul_transpose Q u, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hrec (u : Fin 3 → ℝ) : Q *ᵥ (Qᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
  have hstep (u : Fin 3 → ℝ) :
      A *ᵥ (Q *ᵥ u) = Q *ᵥ (Matrix.diagonal d *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec]
  refine ⟨(hiso a a).trans ha, ?_⟩
  intro z hz0 hz1 hz2
  let z' := Qᵀ *ᵥ z
  have he : Q *ᵥ z' = z := hrec z
  have h0 : a ⬝ᵥ z' = 0 := by rw [← he, hiso] at hz0; exact hz0
  have h1 : a ⬝ᵥ (Matrix.diagonal d *ᵥ z') = 0 := by
    rw [← he, hstep, hiso] at hz1
    exact hz1
  have h2 : a ⬝ᵥ (Matrix.diagonal d *ᵥ (Matrix.diagonal d *ᵥ z')) = 0 := by
    rw [← he, hstep, hstep, hiso] at hz2
    exact hz2
  rw [← he, hc z' h0 h1 h2, Matrix.mulVec_zero]

/-- The real spectral theorem supplies a cyclic unit covector when the
three eigenvalues are distinct. -/
theorem exists_cyclic_of_simple_spectrum {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hd : Function.Injective hA.eigenvalues) :
    ∃ a, a ⬝ᵥ a = 1 ∧ Cyclic A a := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := ↑hA.eigenvectorUnitary
  have hQ : Qᵀ * Q = 1 := by
    apply Matrix.mul_eq_one_comm.mp
    have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
    simpa only [Q, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
    simpa only [Q, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
  have hAQ : A * Q = Q * Matrix.diagonal hA.eigenvalues := by
    calc
      A * Q = (Q * Matrix.diagonal hA.eigenvalues * Qᵀ) * Q := congrArg (· * Q) hspec
      _ = _ := by rw [Matrix.mul_assoc, hQ, mul_one]
  have he : hA.eigenvalues = ![hA.eigenvalues 0, hA.eigenvalues 1, hA.eigenvalues 2] := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨ha,hc⟩ := cyclic_diagonal (α := hA.eigenvalues 0)
    (β := hA.eigenvalues 1) (γ := hA.eigenvalues 2)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hd h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hd h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hd h))
  rw [← he] at hc
  exact ⟨_, cyclic_of_orthogonal_diagonalization A Q _ hQ hAQ ha hc⟩

/-- The simple-spectrum case for a positive Weyl block. -/
theorem selected_of_simple_spectrum (k : ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hd : Function.Injective hA.eigenvalues) :
    HasSelected (k • spaceForm + tensorFromSelfDual A) := by
  obtain ⟨a,ha,hc⟩ := exists_cyclic_of_simple_spectrum hA hd
  exact selected_of_cyclic k A a ha hc

private theorem unitary_diagonalization {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 ∧
      A * Q = Q * Matrix.diagonal hA.eigenvalues := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := ↑hA.eigenvectorUnitary
  have hQ : Qᵀ * Q = 1 := by
    apply Matrix.mul_eq_one_comm.mp
    have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
    simpa only [Q, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
    simpa only [Q, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
  refine ⟨Q,hQ,?_⟩
  calc
    A * Q = (Q * Matrix.diagonal hA.eigenvalues * Qᵀ) * Q := congrArg (· * Q) hspec
    _ = _ := by rw [Matrix.mul_assoc, hQ, mul_one]

private theorem repeated_of_diagonalization (A Q : Matrix (Fin 3) (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (hQ : Qᵀ * Q = 1) (hA : A * Q = Q * Matrix.diagonal d)
    (k : Fin 3) (r : ℝ) (hd : ∀ i, i ≠ k → d i = r) :
    ∃ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 ∧ A = repeatedBlock n (d k) r := by
  have hQ' := Matrix.mul_eq_one_comm.mp hQ
  have hiso (u v : Fin 3 → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
    rw [← Matrix.vecMul_transpose Q u, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hrec (u : Fin 3 → ℝ) : Q *ᵥ (Qᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
  have hstep (u : Fin 3 → ℝ) : A *ᵥ (Q *ᵥ u) = Q *ᵥ (Matrix.diagonal d *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec]
  let e : Fin 3 → ℝ := Pi.single k 1
  let n := Q *ᵥ e
  have hn : n ⬝ᵥ n = 1 := by
    change (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) = 1
    rw [hiso]
    simp [e]
  have he : Matrix.diagonal d *ᵥ e = d k • e := by
    ext i
    by_cases hi : i = k <;> simp [Matrix.mulVec_diagonal, e, Pi.single_apply, hi]
  have hAn : A *ᵥ n = d k • n := by
    rw [show n = Q *ᵥ e from rfl, hstep, he, Matrix.mulVec_smul]
  refine ⟨n, hn, repeatedBlock_of_eigenactions A n (d k) r hn hAn ?_⟩
  intro z hz
  let z' := Qᵀ *ᵥ z
  have hz' : z' k = 0 := by
    rw [← hrec z] at hz
    change (Q *ᵥ e) ⬝ᵥ (Q *ᵥ z') = 0 at hz
    rw [hiso] at hz
    simpa [e] using hz
  have he' : Matrix.diagonal d *ᵥ z' = r • z' := by
    ext i
    by_cases hi : i = k
    · subst i
      simp [Matrix.mulVec_diagonal, hz']
    · simp [Matrix.mulVec_diagonal, hd i hi]
  rw [← hrec z, hstep, he', Matrix.mulVec_smul]

private theorem repeated_index {d : Fin 3 → ℝ} (hd : ¬ Function.Injective d) :
    ∃ k : Fin 3, ∃ r : ℝ, ∀ i, i ≠ k → d i = r := by
  have h : d 0 = d 1 ∨ d 0 = d 2 ∨ d 1 = d 2 := by
    by_contra! hh
    apply hd
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  rcases h with h | h | h
  · exact ⟨2, d 0, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨1, d 0, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨0, d 1, fun i hi => by fin_cases i <;> simp_all⟩

/-- The complementary spectral case is exactly a scalar plus a rank-one axis. -/
theorem exists_repeated_of_not_simple {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hd : ¬ Function.Injective hA.eigenvalues) :
    ∃ n s r, n ⬝ᵥ n = 1 ∧ A = repeatedBlock n s r := by
  obtain ⟨Q,hQ,hAQ⟩ := unitary_diagonalization hA
  obtain ⟨k,r,hr⟩ := repeated_index hd
  obtain ⟨n,hn,he⟩ := repeated_of_diagonalization A Q _ hQ hAQ k r hr
  exact ⟨n,_,_,hn,he⟩

/-- Symmetry of the Weyl block in an orthonormal frame. -/
theorem chiral_positive_hermitian {F : Tensor} (h : WeylSymmetries F) :
    (show Matrix (Fin 3) (Fin 3) ℝ from GibbonsHawkingFamily.chiralBlock F 1 1).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, GibbonsHawkingFamily.chiralBlock]
  rw [h.pair 0 j.succ 0 i.succ,
    h.pair 0 j.succ (GibbonsHawkingAnsatz.cyclicLeft i) (GibbonsHawkingAnsatz.cyclicRight i),
    h.pair (GibbonsHawkingAnsatz.cyclicLeft j) (GibbonsHawkingAnsatz.cyclicRight j) 0 i.succ,
    h.pair (GibbonsHawkingAnsatz.cyclicLeft j) (GibbonsHawkingAnsatz.cyclicRight j)
      (GibbonsHawkingAnsatz.cyclicLeft i) (GibbonsHawkingAnsatz.cyclicRight i)]
  ring

/-- Exact one-sided classification in the positive orientation. -/
theorem einstein_one_sided_positive {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hm : ∀ i j, GibbonsHawkingFamily.chiralBlock (weylPart R κ) (-1) (-1) i j = 0) :
    HasSelected R ↔ Function.Injective
      (chiral_positive_hermitian (weylPart_symmetries h)).eigenvalues := by
  classical
  let A : Matrix (Fin 3) (Fin 3) ℝ := GibbonsHawkingFamily.chiralBlock (weylPart R κ) 1 1
  have hA : A.IsHermitian := chiral_positive_hermitian (weylPart_symmetries h)
  have he : R = (κ/3) • spaceForm + tensorFromSelfDual A := by
    rw [← reconstruct_one_sided (weylPart_symmetries h) hm]
    dsimp only [weylPart]
    abel
  constructor
  · intro hs
    by_contra hd
    obtain ⟨n,s,r,_,hn⟩ := exists_repeated_of_not_simple hA hd
    obtain ⟨v,w,ν,⟨_,_,_,_,hv,hw⟩,hp⟩ := hs
    obtain ⟨x,y,hxy,h₁,h₂⟩ := einstein_repeated_positive_no_selected h hm
      (show GibbonsHawkingFamily.chiralBlock (weylPart R κ) 1 1 = repeatedBlock n s r from hn)
      hv hw
    exact (hp x y hxy).elim (fun hh => hh h₁) (fun hh => hh h₂)
  · intro hd
    rw [he]
    exact selected_of_simple_spectrum _ hA hd

theorem passes_flip {R : Tensor} {v w ν : V} (h : Passes R v w ν) :
    Passes (flipTensor R) (flipVec v) (flipVec w) (flipVec ν) := by
  intro x y hxy
  have hh := h x y hxy
  simp only [← flipVec_smul, ← flipVec_add, jacobi_flip, contract_flip]
  exact hh

theorem hasSelected_flip {R : Tensor} (h : HasSelected R) :
    HasSelected (flipTensor R) := by
  obtain ⟨v,w,ν,⟨hv,hw,hn,hvw,hnv,hnw⟩,hp⟩ := h
  exact ⟨flipVec v,flipVec w,flipVec ν,
    ⟨(flipVec_dot v v).trans hv, (flipVec_dot w w).trans hw,
      (flipVec_dot ν ν).trans hn, (flipVec_dot v w).trans hvw,
      (flipVec_dot ν v).trans hnv, (flipVec_dot ν w).trans hnw⟩, passes_flip hp⟩

theorem hasSelected_flip_iff (R : Tensor) : HasSelected (flipTensor R) ↔ HasSelected R := by
  constructor
  · intro h
    have hh := hasSelected_flip h
    rwa [flipTensor_flip] at hh
  · exact hasSelected_flip

theorem chiral_negative_hermitian {F : Tensor} (h : WeylSymmetries F) :
    (show Matrix (Fin 3) (Fin 3) ℝ from GibbonsHawkingFamily.chiralBlock F (-1) (-1)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, GibbonsHawkingFamily.chiralBlock]
  rw [h.pair 0 j.succ 0 i.succ,
    h.pair 0 j.succ (GibbonsHawkingAnsatz.cyclicLeft i) (GibbonsHawkingAnsatz.cyclicRight i),
    h.pair (GibbonsHawkingAnsatz.cyclicLeft j) (GibbonsHawkingAnsatz.cyclicRight j) 0 i.succ,
    h.pair (GibbonsHawkingAnsatz.cyclicLeft j) (GibbonsHawkingAnsatz.cyclicRight j)
      (GibbonsHawkingAnsatz.cyclicLeft i) (GibbonsHawkingAnsatz.cyclicRight i)]
  ring

private theorem simple_congr {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A = B) :
    Function.Injective ha.eigenvalues ↔ Function.Injective hb.eigenvalues := by
  subst B
  rfl

/-- Exact one-sided classification in the opposite orientation. -/
theorem einstein_one_sided_negative {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hp : ∀ i j, GibbonsHawkingFamily.chiralBlock (weylPart R κ) 1 1 i j = 0) :
    HasSelected R ↔ Function.Injective
      (chiral_negative_hermitian (weylPart_symmetries h)).eigenvalues := by
  have hp' : ∀ i j, GibbonsHawkingFamily.chiralBlock (weylPart (flipTensor R) κ) (-1) (-1) i j = 0 := by
    intro i j
    rw [weylPart_flip, chiralBlock_flip]
    simpa using hp i j
  have he : (show Matrix (Fin 3) (Fin 3) ℝ from
      GibbonsHawkingFamily.chiralBlock (weylPart (flipTensor R) κ) 1 1) =
      GibbonsHawkingFamily.chiralBlock (weylPart R κ) (-1) (-1) := by
    ext i j
    change GibbonsHawkingFamily.chiralBlock (weylPart (flipTensor R) κ) 1 1 i j = _
    rw [weylPart_flip, chiralBlock_flip]
  have ht := einstein_one_sided_positive (flipTensor_einstein h) hp'
  rw [hasSelected_flip_iff] at ht
  exact ht.trans (simple_congr
    (chiral_positive_hermitian (weylPart_symmetries (flipTensor_einstein h)))
    (chiral_negative_hermitian (weylPart_symmetries h)) he)

end KKM.EinsteinPolarCyclic

#print axioms KKM.EinsteinPolarCyclic.contract_selfDual
#print axioms KKM.EinsteinPolarCyclic.lift_coords
#print axioms KKM.EinsteinPolarCyclic.coords_lift

#print axioms KKM.EinsteinPolarCyclic.jacobi_single_block

#print axioms KKM.EinsteinPolarCyclic.selected_of_cyclic

#print axioms KKM.EinsteinPolarCyclic.cyclic_diagonal
#print axioms KKM.EinsteinPolarCyclic.cyclic_of_orthogonal_diagonalization

#print axioms KKM.EinsteinPolarCyclic.exists_cyclic_of_simple_spectrum
#print axioms KKM.EinsteinPolarCyclic.selected_of_simple_spectrum

#print axioms KKM.EinsteinPolarCyclic.exists_repeated_of_not_simple
#print axioms KKM.EinsteinPolarCyclic.chiral_positive_hermitian
#print axioms KKM.EinsteinPolarCyclic.einstein_one_sided_positive

#print axioms KKM.EinsteinPolarCyclic.hasSelected_flip_iff
#print axioms KKM.EinsteinPolarCyclic.einstein_one_sided_negative
