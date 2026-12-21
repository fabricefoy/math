import FourierWiener
import Mathlib.Analysis.Analytic.Linear

open scoped BigOperators
noncomputable section
namespace KKM.RealFourier
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

private theorem real_smul_coeff (r : ℝ) (f : Coeff Γ) :
    (r : ℂ) • f = r • f := by
  exact IsScalarTower.algebraMap_smul ℂ r f

theorem convolution_real_smul_left (r : ℝ) (f g : Coeff Γ) :
    convolution (r • f) g = r • convolution f g := by
  rw [← real_smul_coeff, convolution_smul_left, real_smul_coeff]

theorem convolution_real_smul_right (r : ℝ) (f g : Coeff Γ) :
    convolution f (r • g) = r • convolution f g := by
  rw [← real_smul_coeff, convolution_smul_right, real_smul_coeff]

def convolutionRealLinear : Coeff Γ →ₗ[ℝ] Coeff Γ →ₗ[ℝ] Coeff Γ :=
  LinearMap.mk₂ ℝ convolution convolution_add_left convolution_real_smul_left
    convolution_add_right convolution_real_smul_right

/-- Bounded real bilinear convolution. -/
def convolution_bilinear : Coeff Γ →L[ℝ] Coeff Γ →L[ℝ] Coeff Γ :=
  convolutionRealLinear.mkContinuous₂ 1 (by
    intro f g
    simpa [convolutionRealLinear] using norm_convolution_le f g)

@[simp] theorem convolution_bilinear_apply (f g : Coeff Γ) :
    convolution_bilinear f g = convolution f g := rfl

theorem analytic_convolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Coeff Γ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => convolution (f y) (g y)) x :=
  ((convolution_bilinear (Γ := Γ)).analyticAt_bilinear (f x, g x)).comp
    (f := fun y => (f y, g y)) (hf.prod hg)


section RingLaws
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem synthesis_add (f g : Coeff (ι → ℤ)) :
    synthesis (f + g) = synthesis f + synthesis g := by
  ext x
  simp only [ContinuousMap.add_apply, synthesis_apply, map_add]

theorem synthesis_zero : synthesis (0 : Coeff (ι → ℤ)) = 0 := by
  ext x
  simp only [ContinuousMap.zero_apply, synthesis_apply, map_zero]

theorem convolution_assoc (f g h : Coeff (ι → ℤ)) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  apply synthesis_injective
  simp only [synthesis_convolution, mul_assoc]

theorem convolution_comm (f g : Coeff (ι → ℤ)) : convolution f g = convolution g f := by
  apply synthesis_injective
  simp only [synthesis_convolution, mul_comm]

theorem convolution_one_left (f : Coeff (ι → ℤ)) : convolution (singleZero 1) f = f := by
  apply synthesis_injective
  rw [synthesis_convolution, synthesis_constant]
  ext x
  simp

def wienerCommRing : CommRing (Coeff (ι → ℤ)) :=
  { (inferInstance : AddCommGroup (Coeff (ι → ℤ))) with
    mul := convolution
    one := singleZero 1
    mul_assoc := convolution_assoc
    mul_comm := convolution_comm
    one_mul := convolution_one_left
    mul_one := fun f => (convolution_comm f _).trans (convolution_one_left f)
    left_distrib := convolution_add_right
    right_distrib := fun f g h => convolution_add_left f g h
    zero_mul := fun f => by
      apply synthesis_injective
      change synthesis (convolution 0 f) = synthesis 0
      simp only [synthesis_convolution, synthesis_zero, zero_mul]
    mul_zero := fun f => by
      apply synthesis_injective
      change synthesis (convolution f 0) = synthesis 0
      simp only [synthesis_convolution, synthesis_zero, mul_zero] }

end RingLaws


section NormedRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm and metric are the original ℓ¹ norm and metric. -/
def wienerNormedRing : NormedRing (Coeff (ι → ℤ)) := by
  letI : CommRing (Coeff (ι → ℤ)) := wienerCommRing
  exact { (inferInstance : MetricSpace (Coeff (ι → ℤ))) with
    dist_eq := dist_eq_norm
    norm_mul_le := norm_convolution_le }

end NormedRing


namespace Wiener
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

scoped instance : CommRing (Coeff (ι → ℤ)) := wienerCommRing
scoped instance : NormedRing (Coeff (ι → ℤ)) := wienerNormedRing

end Wiener

section InstanceChecks
open scoped Wiener
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wiener_mul_eq (f g : Coeff (ι → ℤ)) : f * g = convolution f g := rfl
theorem wiener_one_eq : (1 : Coeff (ι → ℤ)) = singleZero 1 := rfl
theorem wiener_real_smul_mul (r : ℝ) (f g : Coeff (ι → ℤ)) :
    (r • f) * g = r • (f * g) := convolution_real_smul_left r f g

end InstanceChecks


#print axioms KKM.RealFourier.wienerCommRing
#print axioms KKM.RealFourier.wienerNormedRing
#print axioms KKM.RealFourier.wiener_real_smul_mul

end KKM.RealFourier

#print axioms KKM.RealFourier.convolution_bilinear
#print axioms KKM.RealFourier.analytic_convolution
