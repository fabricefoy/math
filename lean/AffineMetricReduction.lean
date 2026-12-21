import EinsteinGermNormalization
import SmoothEinsteinAssembly
import HarmonicCoordinateChart

open Filter Set
open scoped Topology Matrix

namespace KKM.AffineMetricReduction

open GaussianMetricPullback CoordinateMetricJet CoordinateRicci ShortGeodesicChart
open CoordinateWeylJoin AnalyticDirectionalJets
open NonlinearRicciPullback
open private linear_frame from EinsteinGermNormalization


variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

/-- The normalized coordinates are centered at zero. -/
def frameMap (p : X) (L : X ≃L[ℝ] X) (x : X) : X := p + L x

noncomputable def frameInv (p : X) (L : X ≃L[ℝ] X) (y : X) : X := L.symm (y - p)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem frameInv_map (p : X) (L : X ≃L[ℝ] X) (x : X) :
    frameInv p L (frameMap p L x) = x := by simp [frameInv, frameMap]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem frameMap_inv (p : X) (L : X ≃L[ℝ] X) (y : X) :
    frameMap p L (frameInv p L y) = y := by simp [frameInv, frameMap]

omit [DecidableEq I] in
theorem frameMap_deriv (p : X) (L : X ≃L[ℝ] X) (x : X) :
    HasFDerivAt (frameMap p L) (L : X →L[ℝ] X) x := by
  change HasFDerivAt (fun y => p + L y) _ x
  simpa using (hasFDerivAt_const (𝕜 := ℝ) p x).add L.toContinuousLinearMap.hasFDerivAt

omit [DecidableEq I] in
theorem frameMap_contDiff (p : X) (L : X ≃L[ℝ] X) (n : WithTop ℕ∞) :
    ContDiff ℝ n (frameMap p L) := contDiff_const.add L.toContinuousLinearMap.contDiff

omit [DecidableEq I] in
theorem frameInv_contDiff (p : X) (L : X ≃L[ℝ] X) (n : WithTop ℕ∞) :
    ContDiff ℝ n (frameInv p L) :=
  L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

/-- Normalize a positive center without imposing analyticity on the original chart. -/
theorem exists_frame (g : X → Mat I) (p : X) (hp : (g p).PosDef) :
    ∃ L : X ≃L[ℝ] X, pullback g (frameMap p L) 0 = 1 := by
  obtain ⟨L, hL⟩ := linear_frame hp
  refine ⟨L, ?_⟩
  ext i j
  change metricPairing g (frameMap p L 0) (d (axis i) (frameMap p L) 0)
    (d (axis j) (frameMap p L) 0) = _
  simp only [d, (frameMap_deriv p L 0).fderiv, frameMap, map_zero, add_zero]
  change metricPairing g p (L (axis i)) (L (axis j)) = _
  rw [hL]
  simp [axis, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]

omit [DecidableEq I] in
@[simp] theorem frameMap_fderiv (p : X) (L : X ≃L[ℝ] X) (x : X) :
    fderiv ℝ (frameMap p L) x = (L : X →L[ℝ] X) := (frameMap_deriv p L x).fderiv

theorem frameMap_pullback (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X) (x : X) (i j : I) :
    pullback g (frameMap p L) x i j = metricPairing g (frameMap p L x) (L (axis i)) (L (axis j)) := by
  simp only [pullback, d, frameMap_fderiv]
  rfl

/-- Affine pullback preserves component regularity at every order. -/
theorem frameMap_regular (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X)
    (n : WithTop ℕ∞) (x : X)
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) (frameMap p L x)) (i j : I) :
    ContDiffAt ℝ n (fun y => pullback g (frameMap p L) y i j) x := by
  simp only [frameMap_pullback, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec]
  exact ContDiffAt.sum fun a _ => contDiffAt_const.mul
    (ContDiffAt.sum fun b _ => ((hg a b).comp x (frameMap_contDiff p L n).contDiffAt).mul contDiffAt_const)

theorem frameMap_posDef (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X) (x : X)
    (hp : (g (frameMap p L x)).PosDef) : (pullback g (frameMap p L) x).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, frameMap_pullback]
    exact metricPairing_symmetric hp _ _
  · intro v hv
    have hh : 0 < metricPairing g (frameMap p L x)
        (fderiv ℝ (frameMap p L) x v) (fderiv ℝ (frameMap p L) x v) := by
      rw [frameMap_fderiv]
      simpa only [metricPairing_eq_dotProduct, star_trivial] using
        hp.2 (L v) (fun h => hv (L.injective (h.trans (map_zero L).symm)))
    rw [← AnalyticCurvatureJets.pairing_pullback] at hh
    simpa only [metricPairing_eq_dotProduct, star_trivial] using hh

/-- Ricci covariance in the affine frame, with only finite regularity on the metric. -/
theorem frameMap_ricci (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X) (x : X)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) (frameMap p L x))
    (hp : ∀ᶠ y in 𝓝 (frameMap p L x), (g y).PosDef) :
    ricciTensor (pullback g (frameMap p L)) =ᶠ[𝓝 x] pullback (ricciTensor g) (frameMap p L) := by
  apply ricci_pullback_smooth_regular ((frameMap_contDiff p L 3).contDiffAt) hg hp
  filter_upwards [] with y
  exact ⟨L.symm.toContinuousLinearMap, by ext v; simp, by ext v; simp⟩

/-- The Einstein defect obeys the same affine covariance law. -/
theorem frameMap_defect (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X) (x : X) (lam : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) (frameMap p L x))
    (hp : ∀ᶠ y in 𝓝 (frameMap p L x), (g y).PosDef) :
    einsteinDefect (pullback g (frameMap p L)) lam =ᶠ[𝓝 x]
      pullback (einsteinDefect g lam) (frameMap p L) :=
  einstein_defect_pullback_smooth lam (frameMap_contDiff p L 3).contDiffAt
    (frameInv_contDiff p L 1).contDiffAt
    (Eventually.of_forall (frameInv_map p L))
    (Eventually.of_forall (frameMap_inv p L)) hg hp

/-- Composition puts the inverse harmonic chart back into the original coordinates. -/
theorem harmonic_pullback (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X) (χ : X → X) (z : X)
    (hχ : DifferentiableAt ℝ χ z) :
    pullback (pullback g (frameMap p L)) χ z = pullback g (frameMap p L ∘ χ) z :=
  EinsteinSmoothAssembly.pullback_comp_at g (frameMap_deriv p L (χ z)).differentiableAt hχ

omit [DecidableEq I] in
/-- The original-coordinate inverse is the harmonic inverse followed by the frame.
The two germs remain inverse after the change of frame. -/
theorem harmonic_inverse_germs (p : X) (L : X ≃L[ℝ] X) {χ φ : X → X} {z : X}
    (hl : φ ∘ χ =ᶠ[𝓝 z] id) (hr : χ ∘ φ =ᶠ[𝓝 (χ z)] id) :
    ((φ ∘ frameInv p L) ∘ (frameMap p L ∘ χ) =ᶠ[𝓝 z] id) ∧
    ((frameMap p L ∘ χ) ∘ (φ ∘ frameInv p L) =ᶠ[𝓝 (frameMap p L (χ z))] id) := by
  constructor
  · filter_upwards [hl] with y hy
    simpa only [Function.comp_apply, frameInv_map] using hy
  · have ht : frameInv p L (frameMap p L (χ z)) = χ z := frameInv_map _ _ _
    have hc := (frameInv_contDiff p L 1).continuous.continuousAt (x := frameMap p L (χ z))
    have he : ∀ᶠ y in 𝓝 (frameMap p L (χ z)), (χ ∘ φ) (frameInv p L y) = id (frameInv p L y) := by
      exact hc.tendsto.eventually (ht ▸ hr)
    filter_upwards [he] with y hy
    simpa only [Function.comp_apply, id_eq, frameMap_inv] using congrArg (frameMap p L) hy

/-- The inverse of the pulled-back metric matrix is positive definite as well. -/
theorem frameMap_inverse_posDef (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X) (x : X)
    (hp : (g (frameMap p L x)).PosDef) : ((pullback g (frameMap p L) x)⁻¹).PosDef :=
  (frameMap_posDef g p L x hp).inv

/-- The harmonic chart's inverse metric pullback recovers the original metric
    after composition with the affine frame. -/
theorem harmonic_metric_recover (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X)
    {χ φ : X → X} {z : X}
    (hχ : ContDiffAt ℝ 1 χ z) (hφ : ContDiffAt ℝ 1 φ (χ z))
    (hl : φ ∘ χ =ᶠ[𝓝 z] id) (hr : χ ∘ φ =ᶠ[𝓝 (χ z)] id) :
    pullback (pullback g (frameMap p L ∘ χ)) (φ ∘ frameInv p L) =ᶠ[𝓝 (frameMap p L (χ z))] g := by
  have hfi : frameInv p L (frameMap p L (χ z)) = χ z := frameInv_map _ _ _
  have hfm : ContDiffAt ℝ 1 (frameMap p L ∘ χ) z :=
    (frameMap_contDiff p L 1).contDiffAt.comp z hχ
  have hff : ContDiffAt ℝ 1 (φ ∘ frameInv p L) (frameMap p L (χ z)) :=
    (hfi ▸ hφ).comp _ (frameInv_contDiff p L 1).contDiffAt
  have hright := (harmonic_inverse_germs p L hl hr).2
  apply EinsteinSmoothAssembly.pullback_inverse_smooth hff
  · have hz : φ (χ z) = z := hl.self_of_nhds
    simpa only [Function.comp_apply, frameInv_map, hz] using hfm
  · exact hright

/-- A harmonic change of normalized coordinates gives the same contracted
    connection gauge for the metric pulled back from the original chart. -/
theorem harmonic_gauge_in_frame (g : X → Mat I) (p : X) (L : X ≃L[ℝ] X)
    (φ χ : X → X) (U V : Set X) (x : X)
    (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U) (hv : φ x ∈ V)
    (hg : ∀ y ∈ U, (pullback g (frameMap p L) y).PosDef)
    (hh : ∀ y ∈ V, (pullback (pullback g (frameMap p L)) χ y).PosDef)
    (dg : ∀ y ∈ U, ∀ i j, DifferentiableAt ℝ (fun z => pullback g (frameMap p L) z i j) y)
    (dh : ∀ y ∈ V, ∀ i j, DifferentiableAt ℝ
      (fun z => pullback (pullback g (frameMap p L)) χ z i j) y)
    (hφ : ContDiffAt ℝ 2 φ x) (hχ : ContDiffAt ℝ 1 χ (φ x))
    (hr : χ ∘ φ =ᶠ[𝓝 x] id)
    (J : X ≃L[ℝ] X) (hJ : HasFDerivAt φ (J : X →L[ℝ] X) x)
    (hΔ : ∀ k, HarmonicCoordinateChart.laplaceBeltrami
      (pullback g (frameMap p L) x) (J : X →L[ℝ] X)
      (metricChristoffel (pullback g (frameMap p L)) x)
      (fderiv ℝ (fderiv ℝ φ) x) k = 0) :
    ∀ k, HarmonicCoordinateChart.contractedChristoffel
      (pullback (pullback g (frameMap p L)) χ (φ x))
      (metricChristoffel (pullback (pullback g (frameMap p L)) χ) (φ x)) k = 0 := by
  have he := EinsteinSmoothAssembly.pullback_inverse_smooth (g := pullback g (frameMap p L)) (hφ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) hχ hr
  have hm : ∀ᶠ y in 𝓝 x, ∀ v w, metricPairing (pullback g (frameMap p L)) y v w =
      metricPairing (pullback (pullback g (frameMap p L)) χ) (φ y)
        (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
    filter_upwards [he] with y hy v w
    rw [← AnalyticCurvatureJets.pairing_pullback]
    simp only [metricPairing_eq_dotProduct, hy]
  exact HarmonicCoordinateChart.harmonic_chart_gauge _ _ U V hU hV hg hh dg dh
    hx hv hφ J hJ hm hΔ

end KKM.AffineMetricReduction

#print axioms KKM.AffineMetricReduction.exists_frame
#print axioms KKM.AffineMetricReduction.frameMap_regular
#print axioms KKM.AffineMetricReduction.frameMap_posDef
#print axioms KKM.AffineMetricReduction.frameMap_inverse_posDef
#print axioms KKM.AffineMetricReduction.frameMap_ricci
#print axioms KKM.AffineMetricReduction.frameMap_defect
#print axioms KKM.AffineMetricReduction.harmonic_inverse_germs
#print axioms KKM.AffineMetricReduction.harmonic_metric_recover
#print axioms KKM.AffineMetricReduction.harmonic_gauge_in_frame
