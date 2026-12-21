import FourierWeightedForcing
import WienerInverseThreshold

open Filter
open scoped Topology KKM.RealFourier.Wiener
open KKM.RealFourier KKM.PeriodicDecay KKM.PeriodicLift

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "X" => (ι → ℝ)
local notation "Fam" => (X → ι → ι → C(UnitAddTorus ι, ℂ))

/-- Finite differentiability of all scalar components in the displacement
and spatial variables of the periodic family. -/
def JointlyRegular (C : Fam) : Prop :=
  ∀ i j, ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (fun p : X × X => C p.1 i j (projection p.2))

omit [DecidableEq ι] in
private theorem regular_slice {C : Fam} (hC : JointlyRegular C) (t : X) (i j : ι) :
    ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (C t i j ∘ projection) :=
  (hC i j).comp (contDiff_const.prodMk contDiff_id)

def localizedForcing (a : X) (C : Fam) (hC : JointlyRegular C) (t : X) (i j : ι) : W ι :=
  anchoredTwo (torus a) (weightedCoefficients 2 (C t i j) (regular_slice hC t i j))

theorem continuous_localizedForcing (a : X) (C : Fam) (hC : JointlyRegular C) :
    Continuous (localizedForcing a C hC) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (anchoredTwo (torus a)).continuous.comp
    (continuous_weightedCoefficients 2 _ (hC i j) (fun t => C t i j)
      (fun _ _ => rfl) (fun t => regular_slice hC t i j))

theorem value_localizedForcing (a x t : X) (C : Fam) (hC : JointlyRegular C) (i j : ι) :
    valueCLM (torus x) (flatInverse (singleZero 1) (torus a) (localizedForcing a C hC t i j)) =
      C t i j (projection x) := by
  rw [localizedForcing, flatInverse_anchoredTwo, value_unweightTwo_weightedCoefficients]
  rfl

/-- Recover an analytic real metric germ by evaluating the inverse-branch
coefficient solution at the fixed center. The residual and base smallness
hypotheses are expressed for the actual periodic family, not for chosen
unknown Fourier coefficients. -/
theorem exists_analytic_recovery_threshold (a : X) (χ₁ : ι → W ι) (χ₂ : ι → ι → W ι)
    (hD : fderiv ℝ (augmentedOperator (singleZero 1) (torus a) χ₁ χ₂) 0 =
      ContinuousLinearMap.id ℝ (Parameters ι)) :
    ∃ r > 0, ∀ (μ : ℝ) (C : Fam) (hC : JointlyRegular C) (g : X → Matrix ι ι ℝ),
      ‖((0 : X), μ, localizedForcing a C hC 0)‖ < r →
      (∀ᶠ t in 𝓝 0, rawOperator (singleZero 1) (torus a) χ₁ χ₂ (t, μ, localizedForcing a C hC t) =
        rawOperator (singleZero 1) (torus a) χ₁ χ₂ (0, μ, localizedForcing a C hC 0)) →
      (∀ᶠ t in 𝓝 0, ∀ i j, (C t i j (projection 0)).re =
        g t i j - (if i = j then 1 else 0)) →
      ∀ i j, AnalyticAt ℝ (fun t => g t i j) 0 := by
  obtain ⟨r, hr, h⟩ := exists_inverse_threshold (singleZero 1) (torus a) χ₁ χ₂ hD
  refine ⟨r, hr, ?_⟩
  intro μ C hC g hsmall hres hcenter i j
  have hf := h μ (localizedForcing a C hC) hsmall (continuous_localizedForcing a C hC).continuousAt hres
  let p₁ : (ι → ι → W ι) →L[ℝ] (ι → W ι) := ContinuousLinearMap.proj i
  let p₂ : (ι → W ι) →L[ℝ] W ι := ContinuousLinearMap.proj j
  let p := p₂.comp p₁
  let evalScalar : W ι →L[ℝ] ℝ := Complex.reCLM.comp
    (((valueCLM (torus (0 : X))).comp (flatInverse (singleZero 1) (torus a))).restrictScalars ℝ)
  let eval : (ι → ι → W ι) →L[ℝ] ℝ := evalScalar.comp p
  have ha : AnalyticAt ℝ (fun t => (if i = j then 1 else 0) + eval (localizedForcing a C hC t)) 0 :=
    analyticAt_const.add ((eval.analyticAt _).comp hf)
  apply ha.congr
  filter_upwards [hcenter] with t ht
  have he := congrArg Complex.re (value_localizedForcing a 0 t C hC i j)
  change eval (localizedForcing a C hC t) = _ at he
  rw [he, ht i j]
  ring

end KKM.WienerPolynomial
