import EinsteinJetSurjectivity

/-! Two independent Ricci-compatible quartic metric variations for
the second Jacobi residual in a chord-adapted orthonormal frame. -/

open scoped BigOperators

namespace KKM.EinsteinStationarySecondJet

abbrev I := Fin 4
abbrev FourthMetricJet (K : Type) := I → I → I → I → I → I → K

/-- The highest-order curvature Hessian terms. The first two indices
are covariant derivatives. The metric indices in B come last. -/
def curvatureHessian {K : Type} [Field K] (B : FourthMetricJet K)
    (m n a b c d : I) : K :=
  (B m n a d b c - B m n b d a c - B m n a c b d + B m n b c a d) / 2

def ricciHessian {K : Type} [Field K] (B : FourthMetricJet K) (m n b d : I) : K :=
  ∑ a, curvatureHessian B m n a b a d

/-- The two transverse tests for normal e₀ and tangent e₁. -/
def secondResidual {K : Type} [Field K] (B : FourthMetricJet K) : K × K :=
  (curvatureHessian B 1 1 2 1 0 1, curvatureHessian B 1 1 3 1 0 1)

/-- Fourth partials of (x₁⁴ - 6x₁²xₖ² + xₖ⁴)/24 for k ≠ 1. -/
private def harmonicFourth (k m n r s : I) : ℚ :=
  let indices := [m,n,r,s]
  if indices.count 1 = 4 ∨ indices.count k = 4 then 1
  else if indices.count 1 = 2 ∧ indices.count k = 2 then -1
  else 0

/-- The only nonzero metric entries are (0,i) and (i,0). -/
private def seed (i k : I) : FourthMetricJet ℚ := fun m n r s a b =>
  if (a = 0 ∧ b = i) ∨ (a = i ∧ b = 0) then harmonicFourth k m n r s else 0

private theorem ricci_seed₂ : ∀ m n b d, ricciHessian (seed 2 3) m n b d = 0 := by
  native_decide

private theorem ricci_seed₃ : ∀ m n b d, ricciHessian (seed 3 2) m n b d = 0 := by
  native_decide

private theorem residual_seed₂ : secondResidual (seed 2 3) = (-1 / 2, 0) := by
  native_decide

private theorem residual_seed₃ : secondResidual (seed 3 2) = (0, -1 / 2) := by
  native_decide

/-- Only these neighboring transpositions are needed to generate
symmetry in the four derivative slots. -/
def SymmetricFourth {K : Type} (B : FourthMetricJet K) : Prop :=
  ∀ m n r s a b,
    B m n r s a b = B n m r s a b ∧
    B m n r s a b = B m r n s a b ∧
    B m n r s a b = B m n s r a b ∧
    B m n r s a b = B m n r s b a

private local instance (B : FourthMetricJet ℚ) : Decidable (SymmetricFourth B) := by
  unfold SymmetricFourth
  infer_instance

private theorem symmetric_seed₂ : SymmetricFourth (seed 2 3) := by native_decide
private theorem symmetric_seed₃ : SymmetricFourth (seed 3 2) := by native_decide

private def realJet (B : FourthMetricJet ℚ) : FourthMetricJet ℝ := fun m n r s a b => B m n r s a b

private theorem hessian_cast (B : FourthMetricJet ℚ) (m n a b c d : I) :
    curvatureHessian (realJet B) m n a b c d =
      (↑(curvatureHessian (K := ℚ) B m n a b c d) : ℝ) := by
  simp [curvatureHessian, realJet, Rat.cast_div, Rat.cast_sub, Rat.cast_add]

private theorem trace_cast (B : FourthMetricJet ℚ) (m n b d : I) :
    ricciHessian (realJet B) m n b d = (↑(ricciHessian (K := ℚ) B m n b d) : ℝ) := by
  simp only [ricciHessian, hessian_cast, Rat.cast_sum]

private theorem hessian_add_smul (B C : FourthMetricJet ℝ) (x y : ℝ) (m n a b c d : I) :
    curvatureHessian (x • B + y • C) m n a b c d =
      x * curvatureHessian B m n a b c d + y * curvatureHessian C m n a b c d := by
  simp only [curvatureHessian, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A linear choice of the two quartic corrections. -/
def quarticLift : (ℝ × ℝ) →ₗ[ℝ] FourthMetricJet ℝ where
  toFun v := (-2*v.1) • realJet (seed 2 3) + (-2*v.2) • realJet (seed 3 2)
  map_add' x y := by
    funext m n r s a b
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    funext m n r s a b
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- The quartic correction stays in the vertical fiber and has precisely
its prescribed second Jacobi residual. -/
theorem quarticLift_spec (x y : ℝ) :
    SymmetricFourth (quarticLift (x,y)) ∧
      (∀ m n b d, ricciHessian (quarticLift (x,y)) m n b d = 0) ∧
      secondResidual (quarticLift (x,y)) = (x,y) := by
  change SymmetricFourth ((-2*x) • realJet (seed 2 3) + (-2*y) • realJet (seed 3 2)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro m n r s a b
    rcases symmetric_seed₂ m n r s a b with ⟨h₁,h₂,h₃,h₄⟩
    rcases symmetric_seed₃ m n r s a b with ⟨k₁,k₂,k₃,k₄⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realJet]
    exact ⟨by rw [h₁,k₁], by rw [h₂,k₂], by rw [h₃,k₃], by rw [h₄,k₄]⟩
  · intro m n b d
    change ricciHessian ((-2*x) • realJet (seed 2 3) + (-2*y) • realJet (seed 3 2)) m n b d = 0
    unfold ricciHessian
    simp_rw [hessian_add_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (-2*x) * ricciHessian (realJet (seed 2 3)) m n b d +
      (-2*y) * ricciHessian (realJet (seed 3 2)) m n b d = 0
    simp [trace_cast, ricci_seed₂, ricci_seed₃]
  · have h₂₁ := congrArg Prod.fst residual_seed₂
    have h₂₂ := congrArg Prod.snd residual_seed₂
    have h₃₁ := congrArg Prod.fst residual_seed₃
    have h₃₂ := congrArg Prod.snd residual_seed₃
    change secondResidual ((-2*x) • realJet (seed 2 3) + (-2*y) • realJet (seed 3 2)) = (x,y)
    simp only [secondResidual] at h₂₁ h₂₂ h₃₁ h₃₂ ⊢
    rw [hessian_add_smul, hessian_add_smul]
    simp only [hessian_cast, h₂₁, h₂₂, h₃₁, h₃₂]
    apply Prod.ext <;> norm_num <;> ring

theorem quartic_second_residual_surjective (x y : ℝ) :
    ∃ B : FourthMetricJet ℝ, SymmetricFourth B ∧
      (∀ m n b d, ricciHessian B m n b d = 0) ∧ secondResidual B = (x,y) :=
  ⟨quarticLift (x,y), quarticLift_spec x y⟩

end KKM.EinsteinStationarySecondJet
