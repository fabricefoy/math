import EinsteinPolarPlane
import EinsteinRepeatedJacobi

/-! The obstruction to the selected-normal test for a single repeated block. -/

open scoped Matrix
namespace KKM.EinsteinPolarObstruction

open EinsteinRepeatedJacobi
abbrev V := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- The Jacobi operator evaluated on a vector, in the curvature slot convention
of `contract`. -/
noncomputable def jacobi (R : Tensor) (U v : V) : V :=
  fun i => contract (Pi.single i 1) U v U R

private theorem axis_add (n : Fin 3 → ℝ) (u v : V) :
    axis n (u + v) = axis n u + axis n v := by
  ext i
  simp [axis, Fin.sum_univ_three, Fin.sum_univ_four, Pi.add_apply]
  ring

private theorem axis_smul (n : Fin 3 → ℝ) (c : ℝ) (u : V) :
    axis n (c • u) = c • axis n u := by
  ext i
  simp [axis, Fin.sum_univ_three, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  ring

/-- A curvature with scalar plus rank-one Jacobi contraction has a scalar
Jacobi eigenvector whenever the distinguished axis is orthogonal to it. -/
theorem jacobi_of_orthogonal_axis {R : Tensor} {n : Fin 3 → ℝ} {c d : ℝ}
    (hR : ∀ U x y : V, contract x U y U R =
      c * ((U ⬝ᵥ U) * (x ⬝ᵥ y) - (x ⬝ᵥ U) * (y ⬝ᵥ U)) +
      d * (axis n U ⬝ᵥ x) * (axis n U ⬝ᵥ y))
    {U v : V} (hv : v ⬝ᵥ U = 0) (hn : axis n U ⬝ᵥ v = 0) :
    jacobi R U v = (c * (U ⬝ᵥ U)) • v := by
  ext i
  change contract (Pi.single i 1) U v U R = _
  rw [hR, single_dotProduct, single_dotProduct, hv, hn]
  rw [dotProduct_single]
  simp [Pi.smul_apply, smul_eq_mul]
  ring

/-- For any plane and selected normal there is a unit direction on which both
transverse powers vanish. The frame vectors `v,w` span the plane. -/
theorem repeated_single_block_no_selected {R : Tensor} {n : Fin 3 → ℝ} {c d : ℝ}
    (hR : ∀ U x y : V, contract x U y U R =
      c * ((U ⬝ᵥ U) * (x ⬝ᵥ y) - (x ⬝ᵥ U) * (y ⬝ᵥ U)) +
      d * (axis n U ⬝ᵥ x) * (axis n U ⬝ᵥ y))
    {v w ν : V} (hv : ν ⬝ᵥ v = 0) (hw : ν ⬝ᵥ w = 0) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let U := x • v + y • w
      let T := (-y) • v + x • w
      contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0 := by
  obtain ⟨x,y,hxy,ha⟩ := EinsteinPolarPlane.unit_direction_annihilates
    (axis n v ⬝ᵥ ν) (axis n w ⬝ᵥ ν)
  refine ⟨x,y,hxy,?_⟩
  dsimp only
  let U := x • v + y • w
  let T := (-y) • v + x • w
  change contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0
  have hv' : v ⬝ᵥ ν = 0 := (dotProduct_comm _ _).trans hv
  have hw' : w ⬝ᵥ ν = 0 := (dotProduct_comm _ _).trans hw
  have hU : ν ⬝ᵥ U = 0 := by
    simp [U, dotProduct_add, dotProduct_smul, hv, hw]
  have hT : T ⬝ᵥ ν = 0 := by
    simp [T, add_dotProduct, smul_dotProduct, hv', hw']
  have hA : axis n U ⬝ᵥ ν = 0 := by
    simp only [U, axis_add, axis_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith only [ha]
  have hJ := jacobi_of_orthogonal_axis hR
    (show ν ⬝ᵥ U = 0 from hU) hA
  constructor
  · rw [hR, hT, hU, hA]
    ring
  · rw [hJ, hR]
    simp only [dotProduct_smul, smul_dotProduct, hT, hU, smul_eq_mul, hA, mul_zero, sub_zero]
    ring

/-- The actual one-sided repeated Weyl tensor satisfies the obstruction. -/
theorem repeated_weyl_no_selected (n : Fin 3 → ℝ) (simple repeated : ℝ)
    {v w ν : V} (hv : ν ⬝ᵥ v = 0) (hw : ν ⬝ᵥ w = 0) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let R := GibbonsHawkingFamily.tensorFromSelfDual (repeatedBlock n simple repeated)
      let U := x • v + y • w
      let T := (-y) • v + x • w
      contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0 := by
  apply repeated_single_block_no_selected (n := n) (c := repeated / 2)
    (d := (simple - repeated) / 2) _ hv hw
  intro U x y
  exact repeated_weyl_contraction n simple repeated U x y

/-- The unit sectional-curvature tensor in the slot convention of `contract`. -/
def spaceForm : Tensor := fun a b c d =>
  (if a = c then 1 else 0) * (if b = d then 1 else 0) -
  (if a = d then 1 else 0) * (if b = c then 1 else 0)

theorem contract_spaceForm (x U y V' : V) :
    contract x U y V' spaceForm =
      (x ⬝ᵥ y) * (U ⬝ᵥ V') - (x ⬝ᵥ V') * (U ⬝ᵥ y) := by
  simp only [contract_apply, spaceForm, mul_sub, Finset.sum_sub_distrib]
  simp [mul_ite, ite_mul]
  simp only [dotProduct, Finset.sum_mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    apply Finset.sum_congr rfl <;> intro b _ <;> ring

/-- Adding the scalar curvature part does not remove the obstruction. -/
theorem repeated_einstein_no_selected (k : ℝ) (n : Fin 3 → ℝ) (simple repeated : ℝ)
    {v w ν : V} (hv : ν ⬝ᵥ v = 0) (hw : ν ⬝ᵥ w = 0) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let R := k • spaceForm + GibbonsHawkingFamily.tensorFromSelfDual (repeatedBlock n simple repeated)
      let U := x • v + y • w
      let T := (-y) • v + x • w
      contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0 := by
  apply repeated_single_block_no_selected (n := n) (c := k + repeated / 2)
    (d := (simple - repeated) / 2) _ hv hw
  intro U x y
  rw [map_add, map_smul, contract_spaceForm, repeated_weyl_contraction]
  simp only [smul_eq_mul]
  rw [dotProduct_comm U y]
  ring

/-- Algebraic curvature in an oriented orthonormal four-frame. The Ricci
contraction uses the same slots as `CurvatureConstraints`. -/
structure AlgebraicEinstein (R : Tensor) (κ : ℝ) : Prop where
  first : ∀ a b c d, R a b c d = -R b a c d
  pair : ∀ a b c d, R a b c d = R c d a b
  bianchi : ∀ a b c d, R a b c d + R b d c a + R d a c b = 0
  ricci : ∀ b d, ∑ a, R a b a d = κ * (if b = d then 1 else 0)

private theorem last_of_first_pair {R : Tensor}
    (hf : ∀ a b c d, R a b c d = -R b a c d)
    (hp : ∀ a b c d, R a b c d = R c d a b) (a b c d : Fin 4) :
    R a b c d = -R a b d c := by
  rw [hp a b c d, hf c d a b, hp d c a b]

private theorem spaceForm_first (a b c d : Fin 4) :
    spaceForm a b c d = -spaceForm b a c d := by
  simp only [spaceForm]
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    by_cases h₃ : a = d <;> by_cases h₄ : b = c <;>
    simp_all [eq_comm]

private theorem spaceForm_pair (a b c d : Fin 4) :
    spaceForm a b c d = spaceForm c d a b := by
  simp only [spaceForm]
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    by_cases h₃ : a = d <;> by_cases h₄ : b = c <;>
    simp_all [eq_comm]

private theorem spaceForm_ricci (b d : Fin 4) :
    (∑ a, spaceForm a b a d) = 3 * (if b = d then 1 else 0) := by
  fin_cases b <;> fin_cases d <;> norm_num [spaceForm, Fin.sum_univ_four]

/-- Remove the constant-curvature summand from an Einstein tensor. -/
noncomputable def weylPart (R : Tensor) (κ : ℝ) : Tensor :=
  R - (κ/3) • spaceForm

theorem weylPart_symmetries {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    WeylSymmetries (weylPart R κ) := by
  have hl := last_of_first_pair h.first h.pair
  have hsl := last_of_first_pair spaceForm_first spaceForm_pair
  constructor
  · intro a b c d
    simp only [weylPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.first a b c d, spaceForm_first a b c d]
    ring
  · intro a b c d
    simp only [weylPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hl a b c d, hsl a b c d]
    ring
  · intro a b c d
    simp only [weylPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.pair a b c d, spaceForm_pair a b c d]
  · intro b d
    have hr (a : Fin 4) : R b a d a = R a b a d := by
      rw [h.first b a d a, hl a b d a, neg_neg]
    have hs (a : Fin 4) : spaceForm b a d a = spaceForm a b a d := by
      rw [spaceForm_first b a d a, hsl a b d a, neg_neg]
    simp only [weylPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hr, hs, h.ricci, spaceForm_ricci]
    ring

/-- The repeated positive Weyl block obstructs the actual Einstein Jacobi
test, with no restriction on the Einstein constant. -/
theorem einstein_repeated_positive_no_selected {R : Tensor} {κ : ℝ}
    (h : AlgebraicEinstein R κ) {n : Fin 3 → ℝ} {simple repeated : ℝ}
    (hm : ∀ i j, GibbonsHawkingFamily.chiralBlock (weylPart R κ) (-1) (-1) i j = 0)
    (hp : GibbonsHawkingFamily.chiralBlock (weylPart R κ) 1 1 =
      repeatedBlock n simple repeated)
    {v w ν : V} (hv : ν ⬝ᵥ v = 0) (hw : ν ⬝ᵥ w = 0) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let U := x • v + y • w
      let T := (-y) • v + x • w
      contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0 := by
  have he : R = (κ/3) • spaceForm +
      GibbonsHawkingFamily.tensorFromSelfDual (repeatedBlock n simple repeated) := by
    rw [← hp, ← reconstruct_one_sided (weylPart_symmetries h) hm]
    dsimp only [weylPart]
    abel
  rw [he]
  exact repeated_einstein_no_selected (κ/3) n simple repeated hv hw

/-- The orientation-reversing isometry negating the first frame vector. -/
def sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

private theorem sign_sq (i : Fin 4) : sign i * sign i = 1 := by
  by_cases h : i = 0 <;> simp [sign, h]

def flipVec (v : V) : V := fun i => sign i * v i

def flipTensor (R : Tensor) : Tensor := fun a b c d =>
  sign a * sign b * sign c * sign d * R a b c d

theorem flipVec_dot (v w : V) : flipVec v ⬝ᵥ flipVec w = v ⬝ᵥ w := by
  simp only [dotProduct, flipVec]
  apply Finset.sum_congr rfl
  intro i _
  calc
    sign i * v i * (sign i * w i) = (sign i * sign i) * (v i * w i) := by ring
    _ = _ := by rw [sign_sq, one_mul]

theorem flipVec_add (v w : V) : flipVec (v + w) = flipVec v + flipVec w := by
  ext i
  simp only [flipVec, Pi.add_apply]
  ring

theorem flipVec_smul (c : ℝ) (v : V) : flipVec (c • v) = c • flipVec v := by
  ext i
  simp only [flipVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem flipVec_flip (v : V) : flipVec (flipVec v) = v := by
  ext i
  simp only [flipVec, ← mul_assoc, sign_sq, one_mul]

private theorem flipVec_single (i : Fin 4) :
    flipVec (Pi.single i 1 : V) = sign i • (Pi.single i 1 : V) := by
  ext j
  by_cases h : j = i <;> simp [flipVec, Pi.single_apply, Pi.smul_apply, h]

private theorem contract_smul_first (c : ℝ) (x U y Z : V) (R : Tensor) :
    contract (c • x) U y Z R = c * contract x U y Z R := by
  simp only [contract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem contract_flip (x U y Z : V) (R : Tensor) :
    contract (flipVec x) (flipVec U) (flipVec y) (flipVec Z) (flipTensor R) =
      contract x U y Z R := by
  simp only [contract_apply, flipVec, flipTensor]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  calc
    _ = (sign a * sign a) * (sign b * sign b) * (sign c * sign c) *
        (sign d * sign d) * (x a * U b * y c * Z d * R a b c d) := by ring
    _ = _ := by rw [sign_sq, sign_sq, sign_sq, sign_sq]; ring

theorem jacobi_flip (R : Tensor) (U v : V) :
    jacobi (flipTensor R) (flipVec U) (flipVec v) = flipVec (jacobi R U v) := by
  ext i
  have h := contract_flip (flipVec (Pi.single i 1)) U v U R
  rw [flipVec_flip, flipVec_single, contract_smul_first] at h
  exact h

theorem flipTensor_spaceForm : flipTensor spaceForm = spaceForm := by
  have h (a b : Fin 4) :
      (sign a * sign b) * (if a = b then (1 : ℝ) else 0) =
        (if a = b then 1 else 0) := by
    by_cases hab : a = b
    · subst b
      simp [sign_sq]
    · simp [hab]
  funext a b c d
  dsimp only [flipTensor, spaceForm]
  calc
    _ = ((sign a * sign c) * (if a = c then 1 else 0)) *
          ((sign b * sign d) * (if b = d then 1 else 0)) -
        ((sign a * sign d) * (if a = d then 1 else 0)) *
          ((sign b * sign c) * (if b = c then 1 else 0)) := by ring
    _ = _ := by rw [h, h, h, h]

theorem flipTensor_einstein {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    AlgebraicEinstein (flipTensor R) κ := by
  constructor
  · intro a b c d
    dsimp only [flipTensor]
    rw [h.first a b c d]
    ring
  · intro a b c d
    dsimp only [flipTensor]
    rw [h.pair a b c d]
    ring
  · intro a b c d
    dsimp only [flipTensor]
    linear_combination (sign a * sign b * sign c * sign d) * h.bianchi a b c d
  · intro b d
    have he (a : Fin 4) : flipTensor R a b a d = (sign b * sign d) * R a b a d := by
      dsimp only [flipTensor]
      calc
        _ = (sign a * sign a) * (sign b * sign d) * R a b a d := by ring
        _ = _ := by rw [sign_sq, one_mul]
    simp only [he, ← Finset.mul_sum, h.ricci]
    by_cases hbd : b = d
    · subst d
      rw [sign_sq]
      ring
    · simp [hbd]

theorem weylPart_flip (R : Tensor) (κ : ℝ) :
    weylPart (flipTensor R) κ = flipTensor (weylPart R κ) := by
  funext a b c d
  have h := congrFun (congrFun (congrFun (congrFun flipTensor_spaceForm a) b) c) d
  simp only [flipTensor, weylPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (κ / 3) * h

private theorem sign_succ (i : Fin 3) : sign i.succ = 1 := by
  simp [sign]

private theorem sign_left (i : Fin 3) : sign (GibbonsHawkingAnsatz.cyclicLeft i) = 1 := by
  fin_cases i <;> norm_num [sign, GibbonsHawkingAnsatz.cyclicLeft] <;> decide

private theorem sign_right (i : Fin 3) : sign (GibbonsHawkingAnsatz.cyclicRight i) = 1 := by
  fin_cases i <;> norm_num [sign, GibbonsHawkingAnsatz.cyclicRight] <;> decide

theorem chiralBlock_flip (R : Tensor) (s t : ℝ) (i j : Fin 3) :
    GibbonsHawkingFamily.chiralBlock (flipTensor R) s t i j =
      GibbonsHawkingFamily.chiralBlock R (-s) (-t) i j := by
  simp only [GibbonsHawkingFamily.chiralBlock, flipTensor, sign_succ, sign_left, sign_right,
    show sign 0 = -1 from rfl]
  ring

private theorem no_selected_of_flip {R : Tensor} {v w ν : V}
    (h : ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let U := x • flipVec v + y • flipVec w
      let T := (-y) • flipVec v + x • flipVec w
      contract T U (flipVec ν) U (flipTensor R) = 0 ∧
        contract T U (jacobi (flipTensor R) U (flipVec ν)) U (flipTensor R) = 0) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let U := x • v + y • w
      let T := (-y) • v + x • w
      contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0 := by
  obtain ⟨x,y,hxy,h₁,h₂⟩ := h
  refine ⟨x,y,hxy,?_⟩
  simp only [← flipVec_smul, ← flipVec_add, jacobi_flip, contract_flip] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Orientation reversal covers the other one-sided repeated block. -/
theorem einstein_repeated_negative_no_selected {R : Tensor} {κ : ℝ}
    (h : AlgebraicEinstein R κ) {n : Fin 3 → ℝ} {simple repeated : ℝ}
    (hp : ∀ i j, GibbonsHawkingFamily.chiralBlock (weylPart R κ) 1 1 i j = 0)
    (hm : GibbonsHawkingFamily.chiralBlock (weylPart R κ) (-1) (-1) =
      repeatedBlock n simple repeated)
    {v w ν : V} (hv : ν ⬝ᵥ v = 0) (hw : ν ⬝ᵥ w = 0) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧
      let U := x • v + y • w
      let T := (-y) • v + x • w
      contract T U ν U R = 0 ∧ contract T U (jacobi R U ν) U R = 0 := by
  apply no_selected_of_flip
  have hp' : ∀ i j, GibbonsHawkingFamily.chiralBlock
      (weylPart (flipTensor R) κ) (-1) (-1) i j = 0 := by
    intro i j
    rw [weylPart_flip, chiralBlock_flip]
    simpa using hp i j
  have hm' : GibbonsHawkingFamily.chiralBlock
      (weylPart (flipTensor R) κ) 1 1 = repeatedBlock n simple repeated := by
    ext i j
    rw [weylPart_flip, chiralBlock_flip]
    simpa using congrFun (congrFun hm i) j
  exact einstein_repeated_positive_no_selected (flipTensor_einstein h) hp' hm'
    ((flipVec_dot ν v).trans hv) ((flipVec_dot ν w).trans hw)

theorem flipTensor_flip (R : Tensor) : flipTensor (flipTensor R) = R := by
  funext a b c d
  dsimp only [flipTensor]
  calc
    _ = (sign a * sign a) * (sign b * sign b) * (sign c * sign c) *
        (sign d * sign d) * R a b c d := by ring
    _ = _ := by rw [sign_sq, sign_sq, sign_sq, sign_sq]; ring

end KKM.EinsteinPolarObstruction

#print axioms KKM.EinsteinPolarObstruction.jacobi_of_orthogonal_axis
#print axioms KKM.EinsteinPolarObstruction.repeated_single_block_no_selected
#print axioms KKM.EinsteinPolarObstruction.repeated_weyl_no_selected

#print axioms KKM.EinsteinPolarObstruction.contract_spaceForm
#print axioms KKM.EinsteinPolarObstruction.repeated_einstein_no_selected

#print axioms KKM.EinsteinPolarObstruction.weylPart_symmetries
#print axioms KKM.EinsteinPolarObstruction.einstein_repeated_positive_no_selected

#print axioms KKM.EinsteinPolarObstruction.contract_flip
#print axioms KKM.EinsteinPolarObstruction.jacobi_flip
#print axioms KKM.EinsteinPolarObstruction.einstein_repeated_negative_no_selected
