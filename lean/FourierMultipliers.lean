import RealFourier
import PeriodicInverse

open scoped BigOperators
noncomputable section
namespace KKM.RealFourier
variable {Γ : Type*}

private theorem mem_of_summable (f : Γ → ℂ) (hf : Summable (fun n => ‖f n‖)) :
    Memℓp f 1 := by
  apply memℓp_gen
  simpa using hf

def ofSummable (f : Γ → ℂ) (hf : Summable (fun n => ‖f n‖)) : Coeff Γ :=
  ⟨f, mem_of_summable f hf⟩

@[simp] theorem ofSummable_apply (f : Γ → ℂ) (hf) (n : Γ) :
    ofSummable f hf n = f n := rfl

def diagonal (m : Γ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C) (f : Coeff Γ) : Coeff Γ :=
  ofSummable (fun n => m n * f n) (by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (f := fun n => C * ‖f n‖)
    · intro n
      simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hm n) (norm_nonneg (f n))
    · exact (summable_norm f).mul_left C)

@[simp] theorem diagonal_apply (m : Γ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C)
    (f : Coeff Γ) (n : Γ) : diagonal m C hm f n = m n * f n := rfl

theorem norm_diagonal_le (m : Γ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C)
    (f : Coeff Γ) : ‖diagonal m C hm f‖ ≤ C * ‖f‖ := by
  calc
    _ = ∑' n, ‖diagonal m C hm f n‖ := (hasSum_norm _).tsum_eq.symm
    _ ≤ ∑' n, C * ‖f n‖ := by
      apply Summable.tsum_le_tsum
      · intro n
        rw [diagonal_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)
      · exact summable_norm _
      · exact (summable_norm f).mul_left C
    _ = _ := by rw [tsum_mul_left, (hasSum_norm f).tsum_eq]

def diagonalLinear (m : Γ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C) :
    Coeff Γ →ₗ[ℂ] Coeff Γ where
  toFun := diagonal m C hm
  map_add' f g := by
    ext n
    simp only [diagonal_apply, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext n
    simp only [diagonal_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def diagonalCLM (m : Γ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C) :
    Coeff Γ →L[ℂ] Coeff Γ :=
  (diagonalLinear m C hm).mkContinuous C (norm_diagonal_le m C hC hm)

@[simp] theorem diagonalCLM_apply (m : Γ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ n, ‖m n‖ ≤ C) (f : Coeff Γ) (n : Γ) :
    diagonalCLM m C hC hm f n = m n * f n := rfl

theorem norm_diagonalCLM_le (m : Γ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C) :
    ‖diagonalCLM m C hC hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_diagonal_le m C hC hm)

end KKM.RealFourier
