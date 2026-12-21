import FourierMultipliers
import PeriodicLift

open scoped BigOperators
open KKM.PeriodicInverse KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier

variable {Γ : Type*}

def coordinate (n : Γ) : Coeff Γ →L[ℂ] ℂ :=
  ({ toFun := fun f => f n
     map_add' := by intro f g; rfl
     map_smul' := by intro c f; rfl } : Coeff Γ →ₗ[ℂ] ℂ).mkContinuous 1
       (by intro f; simpa using lp.norm_apply_le_norm (p := 1) (by norm_num) f n)

@[simp] theorem coordinate_apply (n : Γ) (f : Coeff Γ) : coordinate n f = f n := rfl

section Evaluation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def value (x : UnitAddTorus ι) (f : Coeff (ι → ℤ)) : ℂ := evaluated (fun n => f n) x

theorem value_bound (x : UnitAddTorus ι) (f : Coeff (ι → ℤ)) : ‖value x f‖ ≤ ‖f‖ := by
  unfold value evaluated
  have hs : Summable (fun n => ‖f n * UnitAddTorus.mFourier n x‖) := by
    simpa only [norm_mul, character_norm, mul_one] using summable_norm f
  calc
    _ ≤ ∑' n, ‖f n * UnitAddTorus.mFourier n x‖ := norm_tsum_le_tsum_norm hs
    _ = _ := by simp only [norm_mul, character_norm, mul_one, (hasSum_norm f).tsum_eq]

theorem value_add (x : UnitAddTorus ι) (f g : Coeff (ι → ℤ)) :
    value x (f + g) = value x f + value x g := by
  unfold value evaluated
  simp only [lp.coeFn_add, Pi.add_apply, add_mul]
  exact (eval_summable _ (summable_norm f) x).tsum_add (eval_summable _ (summable_norm g) x)

theorem value_smul (x : UnitAddTorus ι) (c : ℂ) (f : Coeff (ι → ℤ)) :
    value x (c • f) = c • value x f := by
  unfold value evaluated
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

def valueCLM (x : UnitAddTorus ι) : Coeff (ι → ℤ) →L[ℂ] ℂ :=
  ({ toFun := value x
     map_add' := value_add x
     map_smul' := value_smul x } : Coeff (ι → ℤ) →ₗ[ℂ] ℂ).mkContinuous 1
       (by intro f; simpa using value_bound x f)

@[simp] theorem valueCLM_apply (x : UnitAddTorus ι) (f : Coeff (ι → ℤ)) :
    valueCLM x f = evaluated (fun n => f n) x := rfl

def inverseSymbol (n : ι → ℤ) : ℂ := (symbol n : ℂ)⁻¹

theorem inverseSymbol_bound (n : ι → ℤ) : ‖inverseSymbol n‖ ≤ (4 * Real.pi^2)⁻¹ := by
  by_cases hn : n = 0
  · simp [inverseSymbol, hn, zero_symbol]
    positivity
  · simpa only [inverseSymbol, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv] using
      multiplier_bound hn

def inverseDiag : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  diagonalCLM inverseSymbol _ (by positivity) inverseSymbol_bound

def singleZero : ℂ →L[ℂ] Coeff (ι → ℤ) :=
  lp.singleContinuousLinearMap ℂ (fun _ : ι → ℤ => ℂ) 1 0

def flatV (β : Coeff (ι → ℤ)) : Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  inverseDiag.comp (ContinuousLinearMap.id ℂ _ - (coordinate 0).smulRight β)

@[simp] theorem flatV_apply (β f : Coeff (ι → ℤ)) (n : ι → ℤ) :
    flatV β f n = vCoeff (fun n => f n) (fun n => β n) n := by
  change inverseSymbol n * (f n - f 0 * β n) = _
  simp only [inverseSymbol, vCoeff, mul_comm (f 0)]

/-- Inverse of the Laplacian with the anchored rank-one correction. -/
def flatInverse (β : Coeff (ι → ℤ)) (a : UnitAddTorus ι) :
    Coeff (ι → ℤ) →L[ℂ] Coeff (ι → ℤ) :=
  flatV β + singleZero.comp (coordinate 0 - (valueCLM a).comp (flatV β))

theorem flatInverse_apply (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) (n : ι → ℤ) :
    flatInverse β a f n = solution (fun n => f n) (fun n => β n) a n := by
  classical
  have he : (fun n => flatV β f n) = vCoeff (fun n => f n) (fun n => β n) :=
    funext (flatV_apply β f)
  by_cases hn : n = 0
  · subst n
    simp only [flatInverse, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, coordinate_apply, valueCLM_apply, singleZero,
      lp.singleContinuousLinearMap_apply, lp.coeFn_add, Pi.add_apply, lp.single_apply,
      Pi.single_eq_same]
    rw [he, flatV_apply, vCoeff_zero, zero_add, solution_zero]
  · simp only [flatInverse, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, coordinate_apply, valueCLM_apply, singleZero,
      lp.singleContinuousLinearMap_apply, lp.coeFn_add, Pi.add_apply, lp.single_apply,
      Pi.single_eq_of_ne hn, add_zero, flatV_apply, solution_nonzero hn]

theorem flatInverse_laplacian (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι)
    (hβ : β 0 = 1) (x : ι → ℝ) :
    laplacian (fun n => flatInverse β a f n) x +
      f 0 * liftSeries (fun n => β n) x = liftSeries (fun n => f n) x := by
  have he : (fun n => flatInverse β a f n) = solution (fun n => f n) (fun n => β n) a :=
    funext (flatInverse_apply β f a)
  rw [he]
  exact solution_laplacian _ _ _ hβ (summable_norm f) (summable_norm β) x

theorem flatInverse_at_anchor (β f : Coeff (ι → ℤ)) (a : ι → ℝ) :
    liftSeries (fun n => flatInverse β (torus a) f n) a = f 0 := by
  have he : (fun n => flatInverse β (torus a) f n) =
      solution (fun n => f n) (fun n => β n) (torus a) := funext (flatInverse_apply β f _)
  rw [he]
  exact solution_at_anchor _ _ _ (summable_norm f) (summable_norm β)

theorem flatInverse_contDiff_two (β f : Coeff (ι → ℤ)) (a : UnitAddTorus ι) :
    ContDiff ℝ 2 (liftSeries (fun n => flatInverse β a f n)) := by
  have he : (fun n => flatInverse β a f n) = solution (fun n => f n) (fun n => β n) a :=
    funext (flatInverse_apply β f a)
  rw [he]
  exact solution_lift_contDiff_two _ _ _ (summable_norm f) (summable_norm β)

end Evaluation
end KKM.RealFourier
