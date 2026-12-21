import VariableFourier

open scoped BigOperators
open KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem re_fderiv (u : E → ℂ) (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (fun y => (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) := by
  exact (Complex.reCLM.hasFDerivAt.comp x
    ((hu.differentiable (by norm_num)) x).hasFDerivAt).fderiv

theorem re_hessian (u : E → ℂ) (hu : ContDiff ℝ 2 u) (x v w : E) :
    ((fderiv ℝ (fderiv ℝ (fun y => (u y).re)) x) v) w =
      (((fderiv ℝ (fderiv ℝ u) x) v) w).re := by
  have h : fderiv ℝ (fun y => (u y).re) =
      fun y => Complex.reCLM.comp (fderiv ℝ u y) := funext (re_fderiv u hu)
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [h]
  have hh := (((ContinuousLinearMap.compL ℝ E ℂ ℝ) Complex.reCLM).hasFDerivAt.comp
    x (hd x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => Complex.reCLM.comp (fderiv ℝ u y)) x = _ at hh
  rw [hh]
  rfl

def realLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single i 1)

theorem realLaplacian_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℝ) → ℂ) (hu : ContDiff ℝ 2 u) (x : ι → ℝ) :
    realLaplacian (fun y => (u y).re) x =
      (∑ i, ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single i 1)).re := by
  simp only [realLaplacian, re_hessian u hu, Complex.re_sum]

theorem laplacian_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → ℤ) → ℂ) (x : ι → ℝ) :
    laplacian w x = ∑ i, ((fderiv ℝ (fderiv ℝ (liftSeries w)) x)
      (Pi.single i 1)) (Pi.single i 1) := by
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  all_goals funext j; by_cases h : j = i <;> simp [Pi.single_apply, h]


section PDE
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def realSolution (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) : (ι → ℝ) → ℝ :=
  fun x => (variableSolution β a A b h f x).re

theorem realSolution_contDiff_two (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ)) :
    ContDiff ℝ 2 (realSolution β a A b h f) :=
  Complex.reCLM.contDiff.comp (variableSolution_contDiff_two β a A b h f)

theorem realSolution_equation (β : Coeff (ι → ℤ)) (hβ : β 0 = 1) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) (f : Coeff (ι → ℤ))
    (hβr : ∀ x, (liftSeries (fun n => β n) x).im = 0)
    (hAr : ∀ i j x, (liftSeries (fun n => A i j n) x).im = 0)
    (hbr : ∀ i x, (liftSeries (fun n => b i n) x).im = 0) (x : ι → ℝ) :
    let u := realSolution β a A b h f
    realLaplacian u x + u a * (liftSeries (fun n => β n) x).re +
      (∑ i, ∑ j, (liftSeries (fun n => A i j n) x).re *
        ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
      (∑ i, (liftSeries (fun n => b i n) x).re * (fderiv ℝ u x) (Pi.single i 1)) =
        (liftSeries (fun n => f n) x).re := by
  let u := variableSolution β a A b h f
  have hu : ContDiff ℝ 2 u := variableSolution_contDiff_two _ _ _ _ _ _
  have he := congrArg Complex.re (variableSolution_equation β hβ a A b h f x)
  change realLaplacian (fun y => (u y).re) x + (u a).re * _ + _ + _ = _
  rw [realLaplacian_re u hu]
  have hd : fderiv ℝ (fun y => (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) :=
    re_fderiv u hu x
  simp only [show realSolution β a A b h f = (fun y => (u y).re) from rfl, hd,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, re_hessian u hu]
  dsimp only at he
  rw [laplacian_eq_trace] at he
  change ((∑ i, ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single i 1)) +
      u a * liftSeries (fun n => β n) x +
      (∑ i, ∑ j, liftSeries (fun n => A i j n) x *
        ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
      (∑ i, liftSeries (fun n => b i n) x * (fderiv ℝ u x) (Pi.single i 1))).re = _ at he
  simpa only [Complex.add_re, Complex.re_sum, Complex.mul_re, hβr, hAr, hbr,
    mul_zero, zero_mul, sub_zero] using he
end PDE
end KKM.RealFourier
