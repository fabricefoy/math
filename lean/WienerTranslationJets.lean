import WienerMetricRecovery
import WienerResidualEvaluation
import EinsteinScalarComposition

open Filter
open scoped Topology KKM.RealFourier.Wiener
open KKM.RealFourier KKM.PeriodicDecay KKM.PeriodicLift
open KKM.CoordinateMetricJet KKM.ScalarComposition

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "X" => (ι → ℝ)

def displacement (χ : X → ℝ) (t x : X) : X := x + χ x • t

omit [DecidableEq ι] in
theorem displacement_regular {χ : X → ℝ} {n : WithTop ℕ∞}
    (hχ : ContDiff ℝ n χ) (t : X) : ContDiff ℝ n (displacement χ t) :=
  contDiff_id.add (hχ.smul contDiff_const)

theorem displacement_first {χ : X → ℝ} (hχ : ContDiff ℝ 2 χ)
    (t x : X) (s l : ι) :
    jac (displacement χ t) x s l = (if s = l then 1 else 0) + t s * D l χ x := by
  change D l (fun y => y s + χ y * t s) x = _
  rw [D_add l (by fun_prop) ((hχ.differentiable (by norm_num) x).mul_const _)]
  have hp : D l (fun y : X => y s) x = (axis l) s := by
    change fderiv ℝ (fun y : X => y s) x (axis l) = _
    rw [show (fun y : X => y s) = (ContinuousLinearMap.proj s : X →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  rw [hp, show (fun y => χ y * t s) = (fun y => t s * χ y) from funext fun y => mul_comm _ _,
    D_scale l _ (hχ.differentiable (by norm_num) x)]
  simp [axis, Pi.single_apply, eq_comm]

private theorem displacement_second {χ : X → ℝ} (hχ : ContDiff ℝ 2 χ)
    (t x : X) (s l m : ι) :
    D2 l m (fun y => displacement χ t y s) x = t s * D2 l m χ x := by
  unfold D2
  have hf : D m (fun y => displacement χ t y s) =
      fun y => (if s = m then 1 else 0) + t s * D m χ y :=
    funext fun y => displacement_first hχ t y s m
  rw [hf, D_add l (differentiableAt_const _) (by
      exact (((D_smooth m hχ.contDiffAt).differentiableAt le_rfl).const_mul _)),
    D_scale l _ ((D_smooth m hχ.contDiffAt).differentiableAt le_rfl)]
  simp [D]

private theorem D2_of_fderiv {u : X → ℝ} (hu : ContDiff ℝ 2 u) (x : X) (i j : ι) :
    D2 i j u x = ((fderiv ℝ (fderiv ℝ u) x) (axis i)) (axis j) := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (axis j)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl) x
  change fderiv ℝ (ev ∘ fderiv ℝ u) x (axis i) = _
  rw [fderiv_comp x ev.differentiableAt hD, ev.fderiv]
  rfl

private theorem first_ofReal {u : X → ℝ} (hu : ContDiff ℝ 2 u) (x : X) (i : ι) :
    fderiv ℝ (fun x => (u x : ℂ)) x (axis i) = (D i u x : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ u) x (axis i) = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hu.differentiable (by norm_num) x),
    Complex.ofRealCLM.fderiv]
  rfl

private theorem second_ofReal {u : X → ℝ} (hu : ContDiff ℝ 2 u) (x : X) (i j : ι) :
    ((fderiv ℝ (fderiv ℝ (fun x => (u x : ℂ))) x) (axis i)) (axis j) =
      (D2 i j u x : ℂ) := by
  let L := (ContinuousLinearMap.compL ℝ X ℝ ℂ) Complex.ofRealCLM
  have he : fderiv ℝ (fun x => (u x : ℂ)) = L ∘ fderiv ℝ u := by
    funext y
    change fderiv ℝ (Complex.ofRealCLM ∘ u) y = _
    rw [fderiv_comp y Complex.ofRealCLM.differentiableAt (hu.differentiable (by norm_num) y),
      Complex.ofRealCLM.fderiv]
    rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl) x
  rw [he, fderiv_comp x L.differentiableAt hd, L.fderiv, D2_of_fderiv hu]
  rfl

/-- Actual evaluation of the coefficient residual in a locally translated
metric. The cutoff derivatives and coefficient family are supplied through
their position-space identities. -/
theorem eval_translated_metric (a : X) (χ : X → ℝ) (hχ : ContDiff ℝ 2 χ)
    (χ₁ : ι → W ι) (χ₂ : ι → ι → W ι)
    (hχ₁ : ∀ x l, evalHom (torus x) (χ₁ l) = (D l χ x : ℂ))
    (hχ₂ : ∀ x l m, evalHom (torus x) (χ₂ l m) = (D2 l m χ x : ℂ))
    (g : X → Matrix ι ι ℝ) (hg : ∀ i j, ContDiff ℝ 2 (fun x => g x i j))
    (C : X → ι → ι → C(UnitAddTorus ι, ℂ)) (hC : JointlyRegular C)
    (hval : ∀ t x i j, C t i j (projection x) =
      ((g (displacement χ t x) i j - if i = j then 1 else 0 : ℝ) : ℂ))
    (t x : X) (μ : ℝ) (i j : ι) :
    let φ := displacement χ t
    let J := jac φ x
    let N := KKM.RawEinsteinJet.rawP J (fun l c d => D l (fun y => g (φ y) c d) x)
    let H := KKM.RawEinsteinJet.rawH J (fun l m c d => D2 l m (fun y => g (φ y) c d) x) N
      (fun s l m => D2 l m (fun y => φ y s) x)
    evalHom (torus x) (rawOperator (singleZero 1) (torus a) χ₁ χ₂
      (t, μ, localizedForcing a C hC t) i j) =
      ((-2 * KKM.RawEinsteinJet.cleared (g (φ x)) J N H μ i j -
        (if i = j then 2 * μ else 0) : ℝ) : ℂ) + C t i j (projection a) := by
  let φ := displacement χ t
  let U c d (y : X) := g (φ y) c d - (if c = d then 1 else 0)
  have hU (c d : ι) : ContDiff ℝ 2 (U c d) :=
    ((hg c d).comp (displacement_regular hχ t)).sub contDiff_const
  let f := localizedForcing a C hC t
  let β : W ι := singleZero 1
  have he (c d : ι) : liftSeries (fun n => flatInverse β (torus a) (f c d) n) =
      fun y => (U c d y : ℂ) := by
    funext y
    rw [liftSeries_eq_value, value_localizedForcing a y t C hC c d]
    exact hval t y c d
  have hd (l c d : ι) : D l (U c d) = D l (fun y => g (φ y) c d) := by
    funext y
    exact congrArg (fun L : X →L[ℝ] ℝ => L (axis l)) (fderiv_sub_const _)
  have hd₂ (l m c d : ι) : D2 l m (U c d) = D2 l m (fun y => g (φ y) c d) := by
    unfold D2
    rw [hd]
  have hFirst (l c d : ι) : evalHom (torus x) (dOne β l (f c d)) =
      (D l (fun y => g (φ y) c d) x : ℂ) := by
    have h := flatInverse_first β (f c d) (torus a) x l
    rw [he c d] at h
    rw [show (Pi.single l (1 : ℝ) : X) = axis l from rfl, first_ofReal (hU c d), hd] at h
    change valueCLM (torus x) ((frequencyFactor • firstInverse β l) (f c d)) = _
    rw [ContinuousLinearMap.smul_apply, map_smul]
    exact h.symm
  have hSecond (l m c d : ι) : evalHom (torus x) (dTwo β l m (f c d)) =
      (D2 l m (fun y => g (φ y) c d) x : ℂ) := by
    have h := flatInverse_second β (f c d) (torus a) x l m
    rw [he c d] at h
    rw [show (Pi.single l (1 : ℝ) : X) = axis l from rfl,
      show (Pi.single m (1 : ℝ) : X) = axis m from rfl, second_ofReal (hU c d), hd₂] at h
    change valueCLM (torus x) ((frequencyFactor^2 • secondInverse β l m) (f c d)) = _
    rw [ContinuousLinearMap.smul_apply, map_smul]
    exact h.symm
  have hJ (s l : ι) : evalHom (torus x) (t s • χ₁ l) =
      ((jac φ x s l - if s = l then 1 else 0 : ℝ) : ℂ) := by
    rw [eval_smul, hχ₁, displacement_first hχ]
    push_cast
    ring
  have hT (s l m : ι) : evalHom (torus x) (t s • χ₂ l m) =
      (D2 l m (fun y => φ y s) x : ℂ) := by
    rw [eval_smul, hχ₂, displacement_second hχ]
    push_cast
    rfl
  have hv (c d : ι) : evalHom (torus x) (flatInverse β (torus a) (f c d)) =
      ((g (φ x) c d - if c = d then 1 else 0 : ℝ) : ℂ) := by
    rw [show evalHom (torus x) (flatInverse β (torus a) (f c d)) =
      valueCLM (torus x) (flatInverse β (torus a) (f c d)) from rfl,
      value_localizedForcing a x t C hC c d]
    exact hval _ _ _ _
  have h := eval_rawOperator (torus x) (torus a) β χ₁ χ₂ (t, μ, f)
    (g (φ x)) (jac φ x) _ _ _ hv hJ hT hFirst hSecond i j
  simpa only [β, f, value_localizedForcing a a t C hC i j] using h

end KKM.WienerPolynomial
