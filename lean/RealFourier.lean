import PeriodicLift
import PeriodicWeighted
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach

open scoped BigOperators
noncomputable section
namespace KKM.RealFourier

variable {Γ : Type*}

abbrev Coeff (Γ : Type*) := lp (fun _ : Γ => ℂ) 1

theorem hasSum_norm (f : Coeff Γ) : HasSum (fun n => ‖f n‖) ‖f‖ := by
  simpa using (lp.hasSum_norm (p := 1) (by norm_num) f)

theorem summable_norm (f : Coeff Γ) : Summable (fun n => ‖f n‖) :=
  (hasSum_norm f).summable

section Convolution
variable [AddCommGroup Γ] [DecidableEq Γ]

def atom (f g : Coeff Γ) (p : Γ × Γ) : Coeff Γ :=
  lp.single 1 (p.1 + p.2) (f p.1 * g p.2)

theorem norm_atom (f g : Coeff Γ) (p : Γ × Γ) :
    ‖atom f g p‖ = ‖f p.1‖ * ‖g p.2‖ := by
  simp [atom, lp.norm_single, norm_mul]

theorem summable_products (f g : Coeff Γ) :
    Summable (fun p : Γ × Γ => ‖f p.1‖ * ‖g p.2‖) := by
  have h := summable_mul_of_summable_norm (summable_norm f).norm (summable_norm g).norm
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h

theorem summable_atom (f g : Coeff Γ) : Summable (atom f g) := by
  apply Summable.of_norm
  simpa only [norm_atom] using summable_products f g

def convolution (f g : Coeff Γ) : Coeff Γ := ∑' p, atom f g p

theorem norm_convolution_le (f g : Coeff Γ) : ‖convolution f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hs : Summable (fun p => ‖atom f g p‖) := by
    simpa only [norm_atom] using summable_products f g
  calc
    ‖convolution f g‖ ≤ ∑' p, ‖atom f g p‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' p : Γ × Γ, ‖f p.1‖ * ‖g p.2‖ := by simp only [norm_atom]
    _ = ‖f‖ * ‖g‖ := by
      rw [← (summable_norm f).tsum_mul_tsum (summable_norm g) (summable_products f g),
        (hasSum_norm f).tsum_eq, (hasSum_norm g).tsum_eq]


theorem atom_add_left (f g h : Coeff Γ) (p : Γ × Γ) :
    atom (f + g) h p = atom f h p + atom g h p := by
  simp [atom, add_mul, lp.single_add]

theorem atom_add_right (f g h : Coeff Γ) (p : Γ × Γ) :
    atom f (g + h) p = atom f g p + atom f h p := by
  simp [atom, mul_add, lp.single_add]

theorem atom_smul_left (c : ℂ) (f g : Coeff Γ) (p : Γ × Γ) :
    atom (c • f) g p = c • atom f g p := by
  simp only [atom, ← lp.single_smul, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply]
  congr 1
  ring

theorem atom_smul_right (c : ℂ) (f g : Coeff Γ) (p : Γ × Γ) :
    atom f (c • g) p = c • atom f g p := by
  simp only [atom, ← lp.single_smul, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply]
  congr 1
  ring

theorem convolution_add_left (f g h : Coeff Γ) :
    convolution (f + g) h = convolution f h + convolution g h := by
  unfold convolution
  simp_rw [atom_add_left]
  exact (summable_atom f h).tsum_add (summable_atom g h)

theorem convolution_add_right (f g h : Coeff Γ) :
    convolution f (g + h) = convolution f g + convolution f h := by
  unfold convolution
  simp_rw [atom_add_right]
  exact (summable_atom f g).tsum_add (summable_atom f h)

theorem convolution_smul_left (c : ℂ) (f g : Coeff Γ) :
    convolution (c • f) g = c • convolution f g := by
  unfold convolution
  simp_rw [atom_smul_left]
  exact (summable_atom f g).tsum_const_smul c

theorem convolution_smul_right (c : ℂ) (f g : Coeff Γ) :
    convolution f (c • g) = c • convolution f g := by
  unfold convolution
  simp_rw [atom_smul_right]
  exact (summable_atom f g).tsum_const_smul c

def convolutionLinear : Coeff Γ →ₗ[ℂ] Coeff Γ →ₗ[ℂ] Coeff Γ :=
  LinearMap.mk₂ ℂ convolution convolution_add_left convolution_smul_left
    convolution_add_right convolution_smul_right

def convolutionCLM : Coeff Γ →L[ℂ] Coeff Γ →L[ℂ] Coeff Γ :=
  convolutionLinear.mkContinuous₂ 1 (by
    intro f g
    simpa [convolutionLinear] using norm_convolution_le f g)

theorem convolutionCLM_apply (f g : Coeff Γ) : convolutionCLM f g = convolution f g := rfl

end Convolution
end KKM.RealFourier
