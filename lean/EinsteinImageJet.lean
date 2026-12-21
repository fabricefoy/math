import OriginalImageChart
import EinsteinCurvatureJetTransport

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.EinsteinImageJet

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussianMetricPullback
open EinsteinCurvatureJetTransport EinsteinSmoothAssembly
open EinsteinPrescribedOneJet (JetOn curvatureOneJetOn)
open AnalyticCurvatureJets (pairing_pullback)
open NonlinearRicciPullback (inverse_jacobians_differentiable)

open CoordinateCurvature (riemann)
open CubicHullCurvatureOverlap (riemann_coordinate_change)

section ArbitraryIndices

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

/-- In the transported basis the lowered curvature and covariant first
derivative are exactly the coordinate components of the normalized slice. -/
theorem image_jet_in_frame
    (G A : X → Mat I) {Q Ψ : X → X} {U W : Set X}
    (ho : IsOpen U) (h0 : (0 : X) ∈ U) (hU : U ⊆ chartRegion Q Ψ W)
    (hV : IsOpen (Q '' U))
    (hp : ∀ x ∈ Q '' U, (G x).PosDef)
    (hG : ∀ x ∈ Q '' U, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (ha : ∀ x ∈ U, (A x).PosDef)
    (hA : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ 3 (fun y => A y i j) x)
    (hback : EqOn (pullback G Q) A U) :
    let m := coordinateMetricConnection G (Q '' U) hV hp
      (fun x hx i j => (hG x hx i j).differentiableAt (by decide))
    let B i := fderiv ℝ Q 0 (axis i)
    (∀ a b c d, lowerR m (Q 0) (B a) (B b) (B c) (B d) = component A a b c d 0) ∧
    (∀ j a b c d, loweredCov m (Q 0) (B j) (B a) (B b) (B c) (B d) =
      derivativeComponent A j a b c d 0) ∧
    ∀ a b c d, lowerR m (Q 0) (fderiv ℝ Q 0 a) (fderiv ℝ Q 0 b)
      (fderiv ℝ Q 0 c) (fderiv ℝ Q 0 d) =
      metricPairing A 0 c (riemann (metricChristoffel A) 0 a b d) := by
  dsimp only
  let m := coordinateMetricConnection G (Q '' U) hV hp
    (fun x hx i j => (hG x hx i j).differentiableAt (by decide))
  let n := coordinateMetricConnection A U ho ha
    (fun x hx i j => (hA x hx i j).differentiableAt (by decide))
  have h0' := hU h0
  have hq : ContDiffAt ℝ 3 Q 0 := h0'.2.2.2.1.of_le (by decide)
  have hQ0 : Q 0 ∈ Q '' U := mem_image_of_mem _ h0
  have hm : ContDiffAt ℝ 2 m.Γ (Q 0) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hp _ hQ0)
      (fun i j => (hG _ hQ0 i j).of_le (by decide : (3 : WithTop ℕ∞) ≤ ∞))
  have hn : ContDiffAt ℝ 2 n.Γ 0 :=
    metricChristoffel_contDiffAt_succ (n := 2) (ha 0 h0) (hA 0 h0)
  have hΨ : ContDiffAt ℝ 1 Ψ (Q 0) := h0'.2.2.2.2.of_le (by decide)
  have hΨdiff : ∀ᶠ y in 𝓝 (Q 0), DifferentiableAt ℝ Ψ y :=
    (hΨ.eventually (by decide)).mono (fun _ h => h.differentiableAt (by decide))
  have hQdiff : ∀ᶠ y in 𝓝 (0 : X), DifferentiableAt ℝ Q y :=
    (hq.eventually (by decide)).mono (fun _ h => h.differentiableAt (by decide))
  have hInv := inverse_jacobians_differentiable hQdiff hΨdiff hq.continuousAt
    h0'.2.1 h0'.2.2.1
  have hUn : ∀ᶠ x in 𝓝 (0 : X), x ∈ U := ho.mem_nhds h0
  have hd : ∀ᶠ y in 𝓝 (0 : X), y ∈ n.domain ∧ Q y ∈ m.domain ∧
      Function.Surjective (fderiv ℝ Q y) ∧ ∀ v, v ≠ 0 → 0 < m.g (Q y) v v := by
    filter_upwards [hUn,hInv] with y hy ⟨K,_,hK⟩
    refine ⟨hy,mem_image_of_mem _ hy,?_,?_⟩
    · intro v
      exact ⟨K v, by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
        (congrArg (fun L : X →L[ℝ] X => L v) hK)⟩
    · exact fun v hv => CoordinateWeylJoin.metricPairing_positive (hp _ (mem_image_of_mem _ hy)) hv
  have hmetric : ∀ᶠ y in 𝓝 (0 : X), ∀ v w, n.g y v w =
      m.g (Q y) (fderiv ℝ Q y v) (fderiv ℝ Q y w) := by
    filter_upwards [hUn] with y hy
    intro v w
    change metricPairing A y v w = metricPairing G (Q y) (fderiv ℝ Q y v) (fderiv ℝ Q y w)
    rw [← pairing_pullback, metricPairing_eq_dotProduct, metricPairing_eq_dotProduct, hback hy]
  have hconn := metric_connection_law m n hq hd hmetric
  let D := fderiv ℝ Q 0
  have hR (a b c d : X) :
      lowerR m (Q 0) (D a) (D b) (D c) (D d) =
        metricPairing A 0 c (riemann (metricChristoffel A) 0 a b d) := by
    have hr := riemann_coordinate_change hq (hn.differentiableAt (by decide))
      (hm.differentiableAt (by decide)) hconn a b d
    have hp' := hmetric.self_of_nhds c (riemann n.Γ 0 a b d)
    unfold lowerR
    rw [hr]
    exact hp'.symm
  refine ⟨fun a b c d => hR (axis a) (axis b) (axis c) (axis d),?_,hR⟩
  intro j a b c d
  change loweredCov m (Q 0) (D (axis j)) (D (axis a)) (D (axis b))
    (D (axis c)) (D (axis d)) = _
  rw [← loweredCov_coordinate_change m n hq hm hn h0 hQ0 hmetric hconn]
  exact loweredCov_coordinate A n rfl rfl h0 hn j a b c d

end ArbitraryIndices

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords (Option I)
local notation "Idx" => Option I

/-- The original curvature one-jet, read on a chosen basis at the marked point. -/
noncomputable def jetAt (G : X → Mat Idx) {V : Set X} (ho : IsOpen V)
    (hp : ∀ x ∈ V, (G x).PosDef)
    (hG : ∀ x ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (p : X) (b : Idx → X) : JetOn I :=
  frameConnectionJet (coordinateMetricConnection G V ho hp
    (fun x hx i j => (hG x hx i j).differentiableAt (by decide))) p b

/-- The fixed chart transports both lowered curvature and its covariant
    derivative to the original marked tangent frame. -/
theorem marked_jet_of_pullback
    (G A : X → Mat Idx) {Q Ψ : X → X} {U W : Set X}
    (ho : IsOpen U) (h0 : (0 : X) ∈ U) (hU : U ⊆ chartRegion Q Ψ W)
    (hV : IsOpen (Q '' U))
    (hp : ∀ x ∈ Q '' U, (G x).PosDef)
    (hG : ∀ x ∈ Q '' U, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (ha : ∀ x ∈ U, (A x).PosDef)
    (hA : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ 3 (fun y => A y i j) x)
    (hback : EqOn (pullback G Q) A U)
    (b : Idx → X) (hb : ∀ i, b i = fderiv ℝ Q 0 (axis i)) :
    jetAt G hV hp hG (Q 0) b = curvatureOneJetOn A := by
  have hj := image_jet_in_frame G A ho h0 hU hV hp hG ha hA hback
  have hb' : b = fun i => fderiv ℝ Q 0 (axis i) := funext hb
  subst b
  apply Prod.ext
  · funext a b c d
    exact hj.1 a b c d
  · funext j a b c d
    exact hj.2.1 j a b c d

end KKM.EinsteinImageJet
