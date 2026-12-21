import WienerTranslationResidual
import PeriodicCutoffFourier
import WienerOriginDerivative

open Filter Topology
open scoped ContDiff KKM.RealFourier.Wiener
open KKM.RealFourier KKM.PeriodicDecay KKM.PeriodicLift KKM.CoordinateMetricJet
open KKM.CoordinateRicci KKM.HarmonicRicci KKM.ScalarComposition

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "X" => (ι → ℝ)
local notation "T" => UnitAddTorus ι

def periodicMetric (g : X → Matrix ι ι ℝ) (η : C(T,ℝ)) (τ : C(T,X))
    (r : ℝ) (z : T) (i j : ι) : ℝ :=
  (if i = j then 1 else 0) + η z * (g (r • τ z) i j - (if i = j then 1 else 0))

def periodicDisplaced (χ : C(T,ℝ)) (t : X) (z : T) : T :=
  z + projection (χ z • t)

@[simp] theorem periodicDisplaced_projection (χ : C(T,ℝ)) (t x : X) :
    periodicDisplaced χ t (projection x) = projection (displacement (χ ∘ projection) t x) :=
  (projection_add x _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_periodicDisplaced (χ : C(T,ℝ)) (t : X) :
    Continuous (periodicDisplaced χ t) :=
  continuous_id.add (continuous_projection.comp (χ.continuous.smul continuous_const))

def periodicFamily (g : X → Matrix ι ι ℝ) (η : C(T,ℝ)) (τ : C(T,X)) (χ : C(T,ℝ))
    (hg : ∀ i j, Continuous (fun x => g x i j))
    (r : ℝ) (t : X) (i j : ι) : C(T,ℂ) where
  toFun z := ((η (periodicDisplaced χ t z) *
    (g (r • τ (periodicDisplaced χ t z)) i j - (if i = j then 1 else 0)) : ℝ) : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp ((η.continuous.comp (continuous_periodicDisplaced χ t)).mul
      (((hg i j).comp (continuous_const.smul (τ.continuous.comp
        (continuous_periodicDisplaced χ t)))).sub continuous_const))

theorem periodicFamily_value (g : X → Matrix ι ι ℝ) (η : C(T,ℝ)) (τ : C(T,X)) (χ : C(T,ℝ))
    (hg : ∀ i j, Continuous (fun x => g x i j)) (r : ℝ) (t x : X) (i j : ι) :
    periodicFamily g η τ χ hg r t i j (projection x) =
      ((periodicMetric g η τ r (projection (displacement (χ ∘ projection) t x)) i j -
        if i = j then 1 else 0 : ℝ) : ℂ) := by
  change ((η (periodicDisplaced χ t (projection x)) *
    (g (r • τ (periodicDisplaced χ t (projection x))) i j - (if i = j then 1 else 0)) : ℝ) : ℂ) = _
  rw [periodicDisplaced_projection]
  simp only [periodicMetric, add_sub_cancel_left]

private theorem periodicFamily_joint {g : X → Matrix ι ι ℝ}
    (η : C(T,ℝ)) (τ : C(T,X)) (χ : C(T,ℝ))
    (hg : ∀ i j, ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (fun x => g x i j))
    (hη : ContDiff ℝ ∞ (η ∘ projection)) (hτ : ContDiff ℝ ∞ (τ ∘ projection))
    (hχ : ContDiff ℝ ∞ (χ ∘ projection)) (r : ℝ) :
    JointlyRegular (periodicFamily g η τ χ (fun i j => (hg i j).continuous) r) := by
  intro i j
  have ψ : ContDiff ℝ ∞ (fun p : X × X => displacement (χ ∘ projection) p.1 p.2) :=
    contDiff_snd.add ((hχ.comp contDiff_snd).smul contDiff_fst)
  have hle : (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr le_top
  have hY : ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞)
      (fun p : X × X => τ (projection (displacement (χ ∘ projection) p.1 p.2))) :=
    (hτ.comp ψ).of_le hle
  have hZ : ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞)
      (fun p : X × X => η (projection (displacement (χ ∘ projection) p.1 p.2))) :=
    (hη.comp ψ).of_le hle
  simp only [periodicFamily_value, periodicMetric, add_sub_cancel_left]
  exact Complex.ofRealCLM.contDiff.comp
    (hZ.mul (((hg i j).comp (contDiff_const.smul hY)).sub contDiff_const))

set_option maxHeartbeats 1500000 in
/-- Solve the localized periodic analytic problem if the cutoff geometry places
the entire moved support inside the harmonic Einstein patch at small scales. -/
theorem analytic_of_periodic_localization
    (g : X → Matrix ι ι ℝ) (h0 : g 0 = 1)
    (hg : ∀ i j, ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (fun x => g x i j))
    (η : C(T,ℝ)) (τ : C(T,X)) (χ : C(T,ℝ))
    (hη : ContDiff ℝ ∞ (η ∘ projection)) (hτ : ContDiff ℝ ∞ (τ ∘ projection))
    (hχ : ContDiff ℝ ∞ (χ ∘ projection))
    (hη₁ : η ∘ projection =ᶠ[𝓝 0] fun _ => 1)
    (hτ₁ : τ ∘ projection =ᶠ[𝓝 0] id)
    (hχ₁ : χ (projection (0 : X)) = 1)
    (a : X) (ha : χ (projection a) = 0) (lam : ℝ)
    (hgood : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      ∀ᶠ t : X in 𝓝 0, ∀ x ∈ tsupport (χ ∘ projection),
        let φ := displacement (χ ∘ projection) t
        let h : X → Matrix ι ι ℝ := fun y => periodicMetric g η τ r (projection y)
        (jac φ x).det ≠ 0 ∧
        (∀ᶠ y in 𝓝 (φ x), (h y).PosDef) ∧
        (∀ᶠ y in 𝓝 (φ x), ∀ b, harmonicGauge h y b = 0) ∧
        ∀ i j, ricci h (φ x) (axis i) (axis j) = (r^2 * lam) * h (φ x) i j) :
    ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0 := by
  obtain ⟨A,B,hA,hB⟩ := exists_cutoff_derivative_coefficients χ hχ
  have hD : fderiv ℝ (augmentedOperator (singleZero 1) (torus a) A B) 0 =
      ContinuousLinearMap.id ℝ (Parameters ι) :=
    (KKM.WienerDerivative.fullOperator_hasFDerivAt a A B).fderiv
  obtain ⟨δ,hδ,happly⟩ := exists_analytic_recovery_threshold a A B hD
  let C r := periodicFamily g η τ χ (fun i j => (hg i j).continuous) r
  have hC r : JointlyRegular (C r) := periodicFamily_joint η τ χ hg hη hτ hχ r
  let F (r : ℝ) := localizedForcing a (C r) (hC r) 0
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    let K (p : ℝ × X) : ℂ :=
      ((η (projection p.2) * (g (p.1 • τ (projection p.2)) i j -
        (if i = j then 1 else 0)) : ℝ) : ℂ)
    have hle : (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr le_top
    have hY : ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞)
        (fun p : ℝ × X => τ (projection p.2)) := (hτ.comp contDiff_snd).of_le hle
    have hZ : ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞)
        (fun p : ℝ × X => η (projection p.2)) := (hη.comp contDiff_snd).of_le hle
    have hK : ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) K :=
      Complex.ofRealCLM.contDiff.comp
        (hZ.mul (((hg i j).comp (contDiff_fst.smul hY)).sub contDiff_const))
    have he (r : ℝ) (x : X) : C r 0 i j (projection x) = K (r,x) := by
      have h := periodicFamily_value g η τ χ (fun i j => (hg i j).continuous) r 0 x i j
      simpa [C, K, periodicMetric, displacement] using h
    exact (anchoredTwo (torus a)).continuous.comp
      (continuous_weightedCoefficients 2 K hK (fun r => C r 0 i j) he
        (fun r => (hC r i j).comp (contDiff_const.prodMk contDiff_id)))
  have hF₀ : F 0 = 0 := by
    funext i j
    have hz : C 0 0 i j = 0 := by
      ext z
      change ((η (periodicDisplaced χ 0 z) *
        (g ((0 : ℝ) • τ (periodicDisplaced χ 0 z)) i j -
          (if i = j then 1 else 0)) : ℝ) : ℂ) = 0
      simp [h0, Matrix.one_apply]
    have hz' : weightedCoefficients 2 (C 0 0 i j)
      ((hC 0 i j).comp (contDiff_const.prodMk contDiff_id)) = 0 := by
      ext n
      rw [weightedCoefficients_apply]
      simp [hz, UnitAddTorus.mFourierCoeff]
    change anchoredTwo (torus a) (weightedCoefficients 2 (C 0 0 i j) _) = _
    rw [hz', map_zero]
    rfl
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, ‖((0 : X), r^2 * lam, F r)‖ < δ := by
    have hcont : Continuous (fun r : ℝ => ((0 : X), r^2 * lam, F r)) :=
      continuous_const.prodMk ((continuous_id.pow 2 |>.mul continuous_const).prodMk hF)
    apply hcont.norm.continuousAt.eventually_lt continuousAt_const
    simpa [hF₀] using hδ
  have hpos : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hR,hr,hreg⟩ := (hpos.and ((hsmall.filter_mono nhdsWithin_le_nhds).and hgood)).exists
  let G (x : X) : Matrix ι ι ℝ := periodicMetric g η τ r (projection x)
  have hG (i j : ι) : ContDiff ℝ 2 (fun x => G x i j) := by
    have hn : (2 : WithTop ℕ∞) ≤ ↑(2 * Fintype.card ι + 2) := by
      apply WithTop.coe_le_coe.mpr
      exact_mod_cast Nat.le_add_left 2 (2 * Fintype.card ι)
    have hη₂ : ContDiff ℝ 2 (η ∘ projection) := hη.of_le (by decide)
    have hτ₂ : ContDiff ℝ 2 (τ ∘ projection) := hτ.of_le (by decide)
    exact contDiff_const.add (hη₂.mul
      ((((hg i j).of_le hn).comp (contDiff_const.smul hτ₂)).sub contDiff_const))
  have heq := localized_residual_eventually_constant a (χ ∘ projection) (hχ.of_le (by decide)) ha
    A B hA hB G hG (C r) (hC r)
    (periodicFamily_value g η τ χ _ r) (r^2*lam) hreg
  have hcenter : ∀ᶠ t : X in 𝓝 0, ∀ i j, (C r t i j (projection 0)).re =
      g (r • t) i j - (if i = j then 1 else 0) := by
    filter_upwards [hη₁, hτ₁] with t hηt hτt
    intro i j
    have h := congrArg Complex.re (periodicFamily_value g η τ χ
      (fun i j => (hg i j).continuous) r t 0 i j)
    have hdis : displacement (χ ∘ projection) t 0 = t := by
      simp [displacement, Function.comp_apply, hχ₁]
    change η (projection t) = 1 at hηt
    change τ (projection t) = t at hτt
    simpa only [C, hdis, periodicMetric, add_sub_cancel_left, hηt, hτt,
      Complex.ofReal_re, one_mul] using h
  intro i j
  have hh := happly (r^2*lam) (C r) (hC r) (fun x => g (r • x)) hr heq hcenter i j
  have hs : AnalyticAt ℝ (fun x : X => r⁻¹ • x) 0 :=
    ((r⁻¹ • ContinuousLinearMap.id ℝ X : X →L[ℝ] X).analyticAt _)
  have hh' : AnalyticAt ℝ (fun x => g (r • (r⁻¹ • x)) i j) 0 :=
    (show AnalyticAt ℝ (fun x => g (r • x) i j) ((fun x : X => r⁻¹ • x) 0)
      from by simpa only [smul_zero] using hh).comp hs
  simpa only [smul_smul, mul_inv_cancel₀ (ne_of_gt hR), one_smul] using hh'

end KKM.WienerPolynomial
