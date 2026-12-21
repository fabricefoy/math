import FourierSynthesis
import FourierReconstruction

noncomputable section
open MeasureTheory
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open scoped BigOperators
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem summable_series (f : Coeff (ι → ℤ)) :
    Summable (fun n => f n • (UnitAddTorus.mFourier n : C(UnitAddTorus ι, ℂ))) := by
  apply Summable.of_norm
  simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using summable_norm f

/-- Synthesis in the uniform norm on continuous functions. -/
def synthesis (f : Coeff (ι → ℤ)) : C(UnitAddTorus ι, ℂ) :=
  ∑' n, f n • (UnitAddTorus.mFourier n : C(UnitAddTorus ι, ℂ))

theorem synthesis_apply (f : Coeff (ι → ℤ)) (x : UnitAddTorus ι) :
    synthesis f x = valueCLM x f := by
  unfold synthesis
  rw [← ContinuousMap.tsum_apply (summable_series f)]
  rfl

/-- Extract one coefficient by taking an inner product in L². -/
def analysisCLM (n : ι → ℤ) : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (UnitAddTorus.mFourierLp 2 n)).comp (ContinuousMap.toLp 2 volume ℂ)

theorem analysis_monomial (n k : ι → ℤ) :
    analysisCLM n (UnitAddTorus.mFourier k) = if n = k then 1 else 0 := by
  change inner (𝕜 := ℂ) (UnitAddTorus.mFourierLp 2 n) (UnitAddTorus.mFourierLp 2 k) = _
  exact orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier n k

theorem analysis_synthesis (f : Coeff (ι → ℤ)) (n : ι → ℤ) :
    analysisCLM n (synthesis f) = f n := by
  unfold synthesis
  rw [(analysisCLM n).map_tsum (summable_series f)]
  simp_rw [map_smul, analysis_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single n]
  · simp
  · intro k hk; simp [Ne.symm hk]

theorem synthesis_injective : Function.Injective (synthesis (ι := ι)) := by
  intro f g h
  apply lp.ext
  funext n
  simpa only [analysis_synthesis] using congrArg (analysisCLM n) h

theorem synthesis_convolution (f g : Coeff (ι → ℤ)) :
    synthesis (convolution f g) = synthesis f * synthesis g := by
  ext x
  simpa only [ContinuousMap.mul_apply, synthesis_apply] using value_convolution x f g

theorem norm_synthesis_le (f : Coeff (ι → ℤ)) : ‖synthesis f‖ ≤ ‖f‖ := by
  apply (norm_tsum_le_tsum_norm ?_).trans
  · simp only [norm_smul, UnitAddTorus.mFourier_norm, mul_one, (hasSum_norm f).tsum_eq]
    exact le_rfl
  · simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using summable_norm f

theorem synthesis_constant (c : ℂ) :
    synthesis (singleZero (ι := ι) c) = ContinuousMap.const _ c := by
  ext x
  rw [synthesis_apply]
  change valueCLM x (lp.single 1 0 c) = c
  rw [value_single]
  simp [UnitAddTorus.mFourier_zero]

end KKM.RealFourier

#print axioms KKM.RealFourier.synthesis_constant
#print axioms KKM.RealFourier.analysis_synthesis
#print axioms KKM.RealFourier.synthesis_injective
#print axioms KKM.RealFourier.synthesis_convolution
#print axioms KKM.RealFourier.norm_synthesis_le
