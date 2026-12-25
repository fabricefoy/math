import EinsteinStationaryTestCharts

/-! Actual curvature residuals and their stationary jet variation in an
adapted orthonormal coordinate system. -/

open Filter
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinStationaryMetricResidual

open CoordinateMetricJet EinsteinStationarySecondJet
open EinsteinStationaryIncidence (Pair Residual)

noncomputable def zerothResidual : MetricSecondPart I →ₗ[ℝ] Pair where
  toFun A := (curvatureFromSecond A 2 1 0 1, curvatureFromSecond A 3 1 0 1)
  map_add' A B := by
    apply Prod.ext <;> simp [curvatureFromSecond, Pi.add_apply] <;> ring
  map_smul' c A := by
    apply Prod.ext <;> simp [curvatureFromSecond, Pi.smul_apply] <;> ring

/-- Residual of the actual metric, with normal and tangent in slots `0,1`. -/
noncomputable def metricResidual (g : Coords I → Matrix I I ℝ) (x : Coords I) : Residual :=
  ((component g 2 1 0 1 x, component g 3 1 0 1 x),
    (secondDerivativeComponent g 1 1 2 1 0 1 x, secondDerivativeComponent g 1 1 3 1 0 1 x))

/-- The same residual as a function of normalized metric four-jet data. -/
noncomputable def jetResidual (A : MetricSecondPart I) (B : FourthMetricJet ℝ) : Residual :=
  (zerothResidual A, secondResidual B +
    (secondCurvatureLower A 1 1 2 1 0 1, secondCurvatureLower A 1 1 3 1 0 1))

/-- The array formula agrees with the actual metric tensors in this frame. -/
theorem metricResidual_eq_jetResidual {g : Coords I → Matrix I I ℝ} {x : Coords I}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) x)
    (hI : g x = 1) (hzero : ∀ i j k, D i (fun y => g y j k) x = 0) :
    metricResidual g x = jetResidual (metricSecondPart g x) (metricFourthPart g x) := by
  have hg₃ (i j : I) : ContDiffAt ℝ 3 (fun y => g y i j) x :=
    (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  have hFirst (i : I) : component g i 1 0 1 x =
      curvatureFromSecond (metricSecondPart g x) i 1 0 1 :=
    (normal_metric_curvature_jet hpos hg₃ hI hzero i 1 0 1 1).1
  have hSecond (i : I) := normal_metric_second_curvature_jet hpos hg hI hzero 1 1 i 1 0 1
  exact Prod.ext (Prod.ext (hFirst 2) (hFirst 3)) (Prod.ext (hSecond 2) (hSecond 3))

private theorem secondResidual_add (B C : FourthMetricJet ℝ) :
    secondResidual (B + C) = secondResidual B + secondResidual C := by
  apply Prod.ext <;> simp [secondResidual, curvatureHessian, Pi.add_apply] <;> ring

/-- With the quadratic data fixed, any quartic displacement affects just
the second test, with the exact sign of `secondResidual`. -/
theorem jetResidual_add_quartic (A : MetricSecondPart I) (B C : FourthMetricJet ℝ) :
    jetResidual A (B + C) = jetResidual A B + (0, secondResidual C) := by
  unfold jetResidual
  rw [secondResidual_add]
  apply Prod.ext
  · simp
  · change secondResidual B + secondResidual C + _ = secondResidual B + _ + secondResidual C
    abel

/-- The derivative on the two checked quartic directions is the inclusion
into the second residual. Compatibility of the directions is checked by
`quarticLift_spec`. -/
theorem hasFDerivAt_quartic_lift (A : MetricSecondPart I) (B : FourthMetricJet ℝ) (v : Pair) :
    HasFDerivAt (fun w : Pair => jetResidual A (B + quarticLift w))
      (ContinuousLinearMap.inr ℝ Pair Pair) v := by
  have heq (w : Pair) : jetResidual A (B + quarticLift w) = jetResidual A B + (0,w) := by
    rw [jetResidual_add_quartic]
    obtain ⟨a,b⟩ := w
    rw [(quarticLift_spec a b).2.2]
  simp_rw [heq]
  exact (ContinuousLinearMap.inr ℝ Pair Pair).hasFDerivAt.const_add _

/-- A family of actual normalized metrics realizing this affine quartic
slice has the same derivative at the parameter in question. -/
theorem hasFDerivAt_metric_quartic_lift {g : Pair → Coords I → Matrix I I ℝ} {x : Coords I}
    (A : MetricSecondPart I) (B : FourthMetricJet ℝ) (v : Pair)
    (h : ∀ᶠ w in 𝓝 v,
      (∀ᶠ y in 𝓝 x, (g w y).PosDef) ∧
      (∀ i j, ContDiffAt ℝ 4 (fun y => g w y i j) x) ∧ (g w x = 1) ∧
      (∀ i j k, D i (fun y => g w y j k) x = 0) ∧
      metricSecondPart (g w) x = A ∧ metricFourthPart (g w) x = B + quarticLift w) :
    HasFDerivAt (fun w => metricResidual (g w) x) (ContinuousLinearMap.inr ℝ Pair Pair) v := by
  apply (hasFDerivAt_quartic_lift A B v).congr_of_eventuallyEq
  filter_upwards [h] with w hw
  rw [metricResidual_eq_jetResidual hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1,
    hw.2.2.2.2.1, hw.2.2.2.2.2]

open EinsteinJetSurjectivity (Curvature CurvatureConstraints variations chordResidual)

/-- The quadratic normal-coordinate metric part of a curvature tensor. -/
noncomputable def secondPartOfCurvature (R : Curvature ℝ) : MetricSecondPart I :=
  fun r s i j => -(R i r j s + R i s j r) / 3

/-- In the repository's curvature slot convention this quadratic right
inverse reproduces the input tensor. -/
theorem curvatureFromSecond_secondPartOfCurvature {R : Curvature ℝ}
    (hR : CurvatureConstraints R) (a b c d : I) :
    curvatureFromSecond (secondPartOfCurvature R) a b c d = R a b c d := by
  obtain ⟨hAnti,hPair,hBianchi,_⟩ := hR
  have hLast : R a b d c + R a b c d = 0 := by
    rw [hPair a b d c, hPair a b c d]
    exact hAnti d c a b
  unfold curvatureFromSecond secondPartOfCurvature
  linarith only [hLast, hAnti b a c d, hAnti b a d c, hAnti d a c b, hAnti c a d b,
    hBianchi a b c d, hBianchi a b d c]

theorem secondPartOfCurvature_symmetries {R : Curvature ℝ} (hR : CurvatureConstraints R)
    (r s i j : I) :
    secondPartOfCurvature R r s i j = secondPartOfCurvature R s r i j ∧
      secondPartOfCurvature R r s i j = secondPartOfCurvature R r s j i := by
  constructor
  · unfold secondPartOfCurvature
    ring
  · unfold secondPartOfCurvature
    rw [hR.2.1 j r i s, hR.2.1 j s i r]
    ring

theorem secondPartOfCurvature_ricci_zero {R : Curvature ℝ} (hR : CurvatureConstraints R)
    (b d : I) : ∑ a, curvatureFromSecond (secondPartOfCurvature R) a b a d = 0 := by
  simp_rw [curvatureFromSecond_secondPartOfCurvature hR]
  exact hR.2.2.2 b d

/-- The two checked horizontal directions give the exact zeroth
residual after passage to quadratic metric data. -/
theorem zerothResidual_secondPartOfVariation (J : variations) :
    zerothResidual (secondPartOfCurvature J.val.1) = (chordResidual J).1 := by
  apply Prod.ext
  · exact curvatureFromSecond_secondPartOfCurvature J.property.1 2 1 0 1
  · exact curvatureFromSecond_secondPartOfCurvature J.property.1 3 1 0 1

/-- The first block depends only on the derivative of the quadratic
metric data, so varying the section of fourth parts contributes nothing
here. -/
theorem hasDerivAt_zeroth_on_jetFamily {A : ℝ → MetricSecondPart I}
    (B : ℝ → FourthMetricJet ℝ) {t : ℝ} (J : variations)
    (hA : HasDerivAt A (secondPartOfCurvature J.val.1) t) :
    HasDerivAt (fun s => (jetResidual (A s) (B s)).1) (chordResidual J).1 t := by
  have hd := zerothResidual.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA
  change HasDerivAt (fun s => zerothResidual (A s))
    (zerothResidual (secondPartOfCurvature J.val.1)) t at hd
  rwa [zerothResidual_secondPartOfVariation] at hd

/-- The zeroth derivative identity also holds for any family of actual
normalized metrics with that derivative of the quadratic metric data. -/
theorem hasDerivAt_metric_zeroth {g : ℝ → Coords I → Matrix I I ℝ} {x : Coords I} {t : ℝ}
    (J : variations)
    (hA : HasDerivAt (fun s => metricSecondPart (g s) x) (secondPartOfCurvature J.val.1) t)
    (h : ∀ᶠ s in 𝓝 t, (∀ᶠ y in 𝓝 x, (g s y).PosDef) ∧
      (∀ i j, ContDiffAt ℝ 4 (fun y => g s y i j) x) ∧ (g s x = 1) ∧
      (∀ i j k, D i (fun y => g s y j k) x = 0)) :
    HasDerivAt (fun s => (metricResidual (g s) x).1) (chordResidual J).1 t := by
  apply (hasDerivAt_zeroth_on_jetFamily (fun s => metricFourthPart (g s) x) J hA).congr_of_eventuallyEq
  filter_upwards [h] with s hs
  rw [metricResidual_eq_jetResidual hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]

/-- The trace constraints on a stationary four-jet in normalized
coordinates, expressed through curvature and its second derivative. -/
def TraceCompatible (kappa : ℝ) (A : MetricSecondPart I) (B : FourthMetricJet ℝ) : Prop :=
  (∀ b d, ∑ a, curvatureFromSecond A a b a d = kappa * (1 : Matrix I I ℝ) b d) ∧
    ∀ m n b d, ricciHessian B m n b d + ∑ a, secondCurvatureLower A m n a b a d = 0

private theorem ricciHessian_add (B C : FourthMetricJet ℝ) (m n b d : I) :
    ricciHessian (B + C) m n b d = ricciHessian B m n b d + ricciHessian C m n b d := by
  unfold ricciHessian
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [curvatureHessian, Pi.add_apply]
  ring

/-- Every checked quartic correction stays in the stationary trace fiber,
with the quadratic data and Einstein constant fixed. -/
theorem traceCompatible_add_quarticLift {kappa : ℝ} {A : MetricSecondPart I} {B : FourthMetricJet ℝ}
    (h : TraceCompatible kappa A B) (u v : ℝ) : TraceCompatible kappa A (B + quarticLift (u,v)) := by
  refine ⟨h.1, fun m n b d => ?_⟩
  rw [ricciHessian_add, (quarticLift_spec u v).2.1 m n b d, add_zero]
  exact h.2 m n b d

open EinsteinStationaryTestCharts (frame frame_smooth frame_dot TestPairs testParam V)
open EinsteinStationaryIncidence (TestCoordinates)
open GibbonsHawkingFamily (contractChord)

/-- Scalar tests against the two transverse vectors of the angular frame. -/
noncomputable def testsInFrame (R : Curvature ℝ) (H : I → I → Curvature ℝ)
    (t : TestCoordinates) : Residual :=
  let n := frame t 0
  let u := frame t 1
  let W : Curvature ℝ := fun a b c d => ∑ i, ∑ j, u i * u j * H i j a b c d
  ((contractChord R (frame t 2) u n, contractChord R (frame t 3) u n),
    (contractChord W (frame t 2) u n, contractChord W (frame t 3) u n))

/-- The actual projected tests in a moving frame, written in the fixed
coordinate components of the metric. -/
noncomputable def metricTestsInFrame (g : Coords I → Matrix I I ℝ) (x : Coords I)
    (t : TestCoordinates) : Residual :=
  testsInFrame (fun a b c d => component g a b c d x)
    (fun m n a b c d => secondDerivativeComponent g m n a b c d x) t

noncomputable def jetTestsInFrame (A : MetricSecondPart I) (B : FourthMetricJet ℝ)
    (t : TestCoordinates) : Residual :=
  testsInFrame (curvatureFromSecond A)
    (fun m n a b c d => curvatureHessian B m n a b c d + secondCurvatureLower A m n a b c d) t

/-- The finite-jet tests agree with the actual curvature tests at every
point of the angular cover. -/
theorem metricTestsInFrame_eq_jetTestsInFrame {g : Coords I → Matrix I I ℝ} {x : Coords I}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) x)
    (hI : g x = 1) (hzero : ∀ i j k, D i (fun y => g y j k) x = 0)
    (t : TestCoordinates) :
    metricTestsInFrame g x t = jetTestsInFrame (metricSecondPart g x) (metricFourthPart g x) t := by
  have hg₃ (i j : I) : ContDiffAt ℝ 3 (fun y => g y i j) x :=
    (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  have hR : (fun a b c d => component g a b c d x) = curvatureFromSecond (metricSecondPart g x) := by
    funext a b c d
    exact (normal_metric_curvature_jet hpos hg₃ hI hzero a b c d 0).1
  have hH : (fun m n a b c d => secondDerivativeComponent g m n a b c d x) =
      (fun m n a b c d => curvatureHessian (metricFourthPart g x) m n a b c d +
        secondCurvatureLower (metricSecondPart g x) m n a b c d) := by
    funext m n a b c d
    exact normal_metric_second_curvature_jet hpos hg hI hzero m n a b c d
  rw [metricTestsInFrame, jetTestsInFrame, hR, hH]

/-- Scalarization in each angular parametrization is smooth in the
quadratic and quartic data and the test parameters. -/
theorem jetTestsInFrame_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → MetricSecondPart I) (B : E → FourthMetricJet ℝ) (t : E → TestCoordinates)
    (hA : ∀ m n a b, ContDiff ℝ ⊤ (fun x => A x m n a b))
    (hB : ∀ m n a b c d, ContDiff ℝ ⊤ (fun x => B x m n a b c d))
    (ht : ContDiff ℝ ⊤ t) : ContDiff ℝ ⊤ (fun x => jetTestsInFrame (A x) (B x) (t x)) := by
  have hf (i j : I) : ContDiff ℝ ⊤ (fun x => frame (t x) i j) := (frame_smooth i j).comp ht
  have hR (a b c d : I) : ContDiff ℝ ⊤ (fun x => curvatureFromSecond (A x) a b c d) :=
    ((((hA a d b c).sub (hA b d a c)).sub (hA a c b d)).add (hA b c a d)).div_const _
  have hH (m n a b c d : I) : ContDiff ℝ ⊤ (fun x =>
      curvatureHessian (B x) m n a b c d + secondCurvatureLower (A x) m n a b c d) :=
    (((((hB m n a d b c).sub (hB m n b d a c)).sub (hB m n a c b d)).add
      (hB m n b c a d)).div_const _).add (contDiff_secondCurvatureLower A hA m n a b c d)
  have hW (a b c d : I) : ContDiff ℝ ⊤ (fun x => ∑ m, ∑ n,
      frame (t x) 1 m * frame (t x) 1 n * (curvatureHessian (B x) m n a b c d +
        secondCurvatureLower (A x) m n a b c d)) :=
    ContDiff.sum fun m _ => ContDiff.sum fun n _ => ((hf 1 m).mul (hf 1 n)).mul (hH m n a b c d)
  have hTest (R : E → Curvature ℝ) (h : ∀ a b c d, ContDiff ℝ ⊤ (fun x => R x a b c d))
      (i : I) : ContDiff ℝ ⊤ (fun x => contractChord (R x) (frame (t x) i)
        (frame (t x) 1) (frame (t x) 0)) := by
    unfold contractChord
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun c _ =>
      ContDiff.sum fun d _ => (((hf i a).mul (hf 1 b)).mul ((hf 0 c).mul (hf 1 d))).mul (h a b c d)
  exact ((hTest _ hR 2).prodMk (hTest _ hR 3)).prodMk ((hTest _ hW 2).prodMk (hTest _ hW 3))

private noncomputable def jacobiVector (R : Curvature ℝ) (u n : V) : V := fun a =>
  ∑ b, ∑ c, ∑ d, u b * (n c * u d) * R a b c d

private theorem dot_jacobiVector (R : Curvature ℝ) (w u n : V) :
    w ⬝ᵥ jacobiVector R u n = contractChord R w u n := by
  simp only [dotProduct, jacobiVector, contractChord, Finset.mul_sum]
  congr 1
  funext a
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

private noncomputable def transversePart (n u v : V) : V :=
  v - (n ⬝ᵥ v) • n - (u ⬝ᵥ v) • u

private theorem frame_detects_zero (t : TestCoordinates) (v : V)
    (h : ∀ i, frame t i ⬝ᵥ v = 0) : v = 0 := by
  let O : Matrix I I ℝ := frame t
  have hO : O * O.transpose = 1 := by
    ext i j
    exact (frame_dot t i j).trans (Matrix.one_apply (i := i) (j := j)).symm
  have hO' : O.transpose * O = 1 := Matrix.mul_eq_one_comm.mp hO
  have hOv : O.mulVec v = 0 := funext h
  calc
    v = (O.transpose * O).mulVec v := by rw [hO', Matrix.one_mulVec]
    _ = O.transpose.mulVec (O.mulVec v) := (Matrix.mulVec_mulVec v _ _).symm
    _ = 0 := by rw [hOv, Matrix.mulVec_zero]

private theorem transverse_zero_iff (v : V) (t : TestCoordinates) :
    transversePart (frame t 0) (frame t 1) v = 0 ↔ frame t 2 ⬝ᵥ v = 0 ∧ frame t 3 ⬝ᵥ v = 0 := by
  have hd (i : I) : frame t i ⬝ᵥ transversePart (frame t 0) (frame t 1) v =
      frame t i ⬝ᵥ v - (frame t 0 ⬝ᵥ v) * (if i = 0 then 1 else 0) -
        (frame t 1 ⬝ᵥ v) * (if i = 1 then 1 else 0) := by
    simp [transversePart, dotProduct_sub, dotProduct_smul, frame_dot]
  constructor
  · intro h
    have h₂ := hd 2
    have h₃ := hd 3
    simp [h] at h₂ h₃
    exact ⟨h₂.symm, h₃.symm⟩
  · rintro ⟨h₂,h₃⟩
    apply frame_detects_zero t
    intro i
    fin_cases i <;> rw [hd] <;> simp [h₂,h₃]

/-- The projected vector residual depends only on the compact test pair. -/
noncomputable def testsOnPair (R : Curvature ℝ) (H : I → I → Curvature ℝ)
    (p : TestPairs) : V × V :=
  let n := p.val.1
  let u := p.val.2
  let W : Curvature ℝ := fun a b c d => ∑ i, ∑ j, u i * u j * H i j a b c d
  (transversePart n u (jacobiVector R u n), transversePart n u (jacobiVector W u n))

/-- Testing against the two transverse frame vectors is equivalent to
vanishing of the actual projected vector tests. -/
theorem testsOnPair_zero_iff (R : Curvature ℝ) (H : I → I → Curvature ℝ) (t : TestCoordinates) :
    testsOnPair R H (testParam t) = 0 ↔ testsInFrame R H t = 0 := by
  let W : Curvature ℝ := fun a b c d => ∑ i, ∑ j, frame t 1 i * frame t 1 j * H i j a b c d
  change (transversePart (frame t 0) (frame t 1) (jacobiVector R (frame t 1) (frame t 0)),
      transversePart (frame t 0) (frame t 1) (jacobiVector W (frame t 1) (frame t 0))) = (0,0) ↔ _
  rw [Prod.mk.injEq, transverse_zero_iff, transverse_zero_iff]
  simp_rw [dot_jacobiVector]
  change _ ↔ ((_,_),(_,_)) = ((0,0),(0,0))
  simp only [Prod.mk.injEq, W]

noncomputable def jetTestsOnPair (A : MetricSecondPart I) (B : FourthMetricJet ℝ)
    (p : TestPairs) : V × V :=
  testsOnPair (curvatureFromSecond A)
    (fun m n a b c d => curvatureHessian B m n a b c d + secondCurvatureLower A m n a b c d) p

/-- The projected vector test is continuous on the product with the
compact unit-pair space. -/
theorem jetTestsOnPair_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → MetricSecondPart I) (B : E → FourthMetricJet ℝ)
    (hA : ∀ m n a b, ContDiff ℝ ⊤ (fun x => A x m n a b))
    (hB : ∀ m n a b c d, ContDiff ℝ ⊤ (fun x => B x m n a b c d)) :
    Continuous (fun p : E × TestPairs => jetTestsOnPair (A p.1) (B p.1) p.2) := by
  have hA' (m n a b : I) := (hA m n a b).continuous.comp (continuous_fst (X := E) (Y := TestPairs))
  have hB' (m n a b c d : I) := (hB m n a b c d).continuous.comp
    (continuous_fst (X := E) (Y := TestPairs))
  have hLower (m n a b c d : I) := (contDiff_secondCurvatureLower A hA m n a b c d).continuous.comp
    (continuous_fst (X := E) (Y := TestPairs))
  have hp : Continuous (fun p : E × TestPairs => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hn (i : I) : Continuous (fun p : E × TestPairs => p.2.val.1 i) :=
    (continuous_apply i).comp hp.fst
  have hu (i : I) : Continuous (fun p : E × TestPairs => p.2.val.2 i) :=
    (continuous_apply i).comp hp.snd
  have hR (a b c d : I) : Continuous (fun p : E × TestPairs => curvatureFromSecond (A p.1) a b c d) :=
    ((((hA' a d b c).sub (hA' b d a c)).sub (hA' a c b d)).add (hA' b c a d)).div_const _
  have hH (m n a b c d : I) : Continuous (fun p : E × TestPairs =>
      curvatureHessian (B p.1) m n a b c d + secondCurvatureLower (A p.1) m n a b c d) :=
    (((((hB' m n a d b c).sub (hB' m n b d a c)).sub (hB' m n a c b d)).add
      (hB' m n b c a d)).div_const _).add (hLower m n a b c d)
  have hW (a b c d : I) : Continuous (fun p : E × TestPairs => ∑ m, ∑ n,
      p.2.val.2 m * p.2.val.2 n * (curvatureHessian (B p.1) m n a b c d +
        secondCurvatureLower (A p.1) m n a b c d)) :=
    continuous_finset_sum _ fun m _ => continuous_finset_sum _ fun n _ =>
      ((hu m).mul (hu n)).mul (hH m n a b c d)
  have hJac (R : E × TestPairs → Curvature ℝ)
      (h : ∀ a b c d, Continuous (fun p => R p a b c d)) :
      Continuous (fun p => jacobiVector (R p) p.2.val.2 p.2.val.1) := by
    apply continuous_pi
    intro a
    exact continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun c _ =>
      continuous_finset_sum _ fun d _ => ((hu b).mul ((hn c).mul (hu d))).mul (h a b c d)
  have hProj (v : E × TestPairs → V) (hv : Continuous v) :
      Continuous (fun p => transversePart p.2.val.1 p.2.val.2 (v p)) := by
    have hDotN : Continuous (fun p : E × TestPairs => p.2.val.1 ⬝ᵥ v p) :=
      continuous_finset_sum _ fun i _ => (hn i).mul ((continuous_apply i).comp hv)
    have hDotU : Continuous (fun p : E × TestPairs => p.2.val.2 ⬝ᵥ v p) :=
      continuous_finset_sum _ fun i _ => (hu i).mul ((continuous_apply i).comp hv)
    exact (hv.sub (hDotN.smul hp.fst)).sub (hDotU.smul hp.snd)
  exact (hProj _ (hJac _ hR)).prodMk (hProj _ (hJac _ hW))

/-- The incidence conclusion for the actual stationary residual formula
in any smooth parametrization of the compatible metric jet slice. The
remaining geometric input is the transported lift identities. -/
theorem open_dense_of_transported_lifts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → MetricSecondPart I) (B : E → FourthMetricJet ℝ)
    (hA : ∀ m n a b, ContDiff ℝ ⊤ (fun x => A x m n a b))
    (hB : ∀ m n a b c d, ContDiff ℝ ⊤ (fun x => B x m n a b c d))
    (hLifts : ∀ x t, jetTestsOnPair (A x) (B x) (testParam t) = 0 →
      ∃ (horizontal : variations → E) (vertical : FourthMetricJet ℝ → E),
        let L := fderiv ℝ (fun p : E × TestCoordinates => jetTestsInFrame (A p.1) (B p.1) p.2) (x,t)
        (∀ J, J.val.2 = 0 → (L (horizontal J, 0)).1 = (chordResidual J).1) ∧
        (∀ C, SymmetricFourth C → (∀ m n b d, ricciHessian C m n b d = 0) →
          L (vertical C, 0) = (0, secondResidual C)))
    (hDim : 0 < Module.finrank ℝ E) :
    let good := {x | ∀ p : TestPairs, jetTestsOnPair (A x) (B x) p ≠ 0}
    IsOpen good ∧ Dense good := by
  let R := fun p : E × TestPairs => jetTestsOnPair (A p.1) (B p.1) p.2
  let F := fun p : E × TestCoordinates => jetTestsInFrame (A p.1) (B p.1) p.2
  have hF : ContDiff ℝ ⊤ F := jetTestsInFrame_smooth (A ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd
    (fun m n a b => (hA m n a b).comp contDiff_fst)
    (fun m n a b c d => (hB m n a b c d).comp contDiff_fst) contDiff_snd
  have hRank (n : ℕ) (x : E) (t : TestCoordinates) (_ : t ∈ (Set.univ : Set TestCoordinates))
      (hz : R (x,testParam t) = 0) :
      ∃ (L : (E × TestCoordinates) →L[ℝ] Residual) (horizontal : variations → E)
        (vertical : FourthMetricJet ℝ → E),
        HasStrictFDerivAt F L (x,t) ∧
        (∀ J, J.val.2 = 0 → (L (horizontal J, 0)).1 = (chordResidual J).1) ∧
        (∀ C, SymmetricFourth C → (∀ m n b d, ricciHessian C m n b d = 0) →
          L (vertical C, 0) = (0, secondResidual C)) := by
    obtain ⟨horizontal,vertical,hh,hv⟩ := hLifts x t hz
    exact ⟨fderiv ℝ F (x,t),horizontal,vertical,hF.contDiffAt.hasStrictFDerivAt (by simp),hh,hv⟩
  have hExcl := EinsteinStationaryIncidence.open_dense_good_of_stationary_lifts R
    (jetTestsOnPair_continuous A B hA hB) (fun _ => testParam) (fun _ => Set.univ)
    EinsteinStationaryTestCharts.testParam_cover (fun _ => F)
    (fun _ x t _ hz => (testsOnPair_zero_iff _ _ t).mp hz) hRank hDim
  exact hExcl.2

end KKM.EinsteinStationaryMetricResidual
