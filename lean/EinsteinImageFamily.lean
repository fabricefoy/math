import OriginalImageChart
import HarmonicPullbackEquations

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.EinsteinImageFamily

open CoordinateMetricJet EinsteinSmoothAssembly GaussianMetricPullback
open AnalyticDirectionalJets (d)
open ShortGeodesicChart CoordinateRicci NonlinearRicciPullback

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

/-- A slice defines a smooth Einstein metric on the entire chart image.
    In the chart its coefficients recover the supplied analytic slice. -/
theorem slice_on_image {A : X → Mat I} {Q Ψ : X → X} {U W : Set X}
    (ho : IsOpen U) (hU : U ⊆ chartRegion Q Ψ W)
    (hp : ∀ x ∈ U, (A x).PosDef)
    (ha : ∀ x ∈ U, ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (lam : ℝ) (he : ∀ x ∈ U, einsteinDefect A lam x = 0) :
    (∀ y ∈ Q '' U, (pullback A Ψ y).PosDef ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun z => pullback A Ψ z i j) y) ∧
      einsteinDefect (pullback A Ψ) lam y = 0) ∧
    EqOn (pullback (pullback A Ψ) Q) A U := by
  have h := metric_in_original_coordinates ho hU hp ha lam he
  refine ⟨?_, fun x hx => (h x hx).2.2.self_of_nhds⟩
  rintro _ ⟨x, hx, rfl⟩
  have hregion := hU hx
  have hl : Ψ (Q x) = x := hregion.2.1.self_of_nhds
  refine ⟨(h x hx).1, ?_, (h x hx).2.1⟩
  intro i j
  apply HarmonicPullbackEquations.pullback_regular (n := ∞) (i := i) (j := j)
  · simpa using hregion.2.2.2.2
  · rw [hl]
    exact fun i j => (ha x hx i j).contDiffAt

/-- A slice with normalized center value induces exactly the original
    inner product on the original marked tangent space. -/
theorem slice_center {g A : X → Mat I} {p : X} {lam : ℝ}
    {Q Ψ : X → X} {U W : Set X} (hN : NormalizedReference g p lam Q Ψ)
    (hU : U ⊆ chartRegion Q Ψ W) (h0 : (0 : X) ∈ U)
    (hA : A 0 = 1) : pullback A Ψ p = g p := by
  ext i j
  change metricPairing A (Ψ p) (d (axis i) Ψ p) (d (axis j) Ψ p) = g p i j
  rw [hN.inverse_center, metricPairing_eq_dotProduct, hA, Matrix.one_mulVec]
  exact (OriginalImageChart.center_pair hN hU h0 (axis i) (axis j)).1.trans (by
    simp [metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec, axis, Pi.single_apply, mul_ite])

/-- Equality with the normalized reference throughout an open coordinate
    region gives equality with the original metric throughout its image. -/
theorem central_slice_on_image {g A : X → Mat I} {Q Ψ : X → X} {U W : Set X}
    (hU : U ⊆ chartRegion Q Ψ W) (hA : EqOn A (pullback g Q) U) :
    EqOn (pullback A Ψ) g (Q '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  have hregion := hU hx
  have hl : Ψ (Q x) = x := hregion.2.1.self_of_nhds
  have hQ : ContDiffAt ℝ 1 Q (Ψ (Q x)) := by
    rw [hl]
    exact hregion.2.2.2.1.of_le (by decide)
  have h := pullback_inverse_smooth (g := g)
    (hregion.2.2.2.2.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)) hQ hregion.2.2.1
  ext i j
  calc
    pullback A Ψ (Q x) i j = pullback (pullback g Q) Ψ (Q x) i j := by
      simp only [pullback, hl, metricPairing_eq_dotProduct, hA hx]
    _ = g (Q x) i j := congrArg (fun B : Mat I => B i j) h.self_of_nhds

end KKM.EinsteinImageFamily
