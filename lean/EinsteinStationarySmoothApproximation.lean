import EinsteinStationaryIntrinsic
import EinsteinStationaryReference
import EinsteinStationaryRelabel
import EinsteinStationaryChartComposition
import StationaryPullbackCancellation
import HarmonicEinsteinCoordinates

open Filter Set
open scoped Topology ContDiff

namespace KKM.EinsteinStationarySmoothApproximation

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussianMetricPullback
open EinsteinFourJetCoordinates (I X)
open EinsteinCubicVariation (metricThirdPart)
open EinsteinSmoothAssembly
open EinsteinWeylFrameDerivative (covariantRiemann)
open EinsteinStationaryIntrinsic (IntrinsicApproximation stationary_intrinsic_in_chart)
open EinsteinStationaryReference (NonspaceFormAt reference_geometry)
open EinsteinStationaryChartComposition (adapted_reference reparametrize)
open EinsteinStationaryRelabel
open StationaryPullbackCancellation (stationary_pullback_normalized)
open NonlinearRicciPullback (einsteinDefect)
open AnalyticDirectionalJets (jet congr_jet)

variable {M : Type*} [TopologicalSpace M] [T2Space M]

set_option maxHeartbeats 5500000 in
/-- Approximate a smooth stationary Einstein metric with nonzero Weyl
by stationary Einstein metrics with the prescribed radial ordinary hulls
on one relatively compact neighborhood of the original point. -/
theorem stationary_intrinsic_approximation (e : PartialHomeomorph M X) (p : M)
    (hp : p ∈ e.source) (g : X → Mat I) (κ : ℝ)
    (hpg : ∀ᶠ x in 𝓝 (e p), (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 (e p), ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 (e p), einsteinDefect g κ x = 0)
    (hstat : ∀ j a b d : X, covariantRiemann (metricChristoffel g) (e p) j a b d = 0)
    (hW : NonspaceFormAt g (e p) κ)
    {v w : X} (hv : metricPairing g (e p) v v = 1)
    (hw : metricPairing g (e p) w w = 1) (hvw : metricPairing g (e p) v w = 0) :
    IntrinsicApproximation e p g κ v w := by
  obtain ⟨q,ψ,hq0,hψp,hqn,hψn,hl,hr,ha⟩ :=
    HarmonicEinsteinCoordinates.exists_analytic_einstein_chart g (e p) κ hpg hg he
  obtain ⟨a,b,hN,hU⟩ := exists_normalized_reference_on g (e p) κ hq0 hψp hqn hψn hl hr
    hpg (fun i j => (hg.self_of_nhds i j).of_le (by decide)) he ha
    (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨Q,Ψ,hN',hU',hva,hwa⟩ := adapted_reference hN hU hv hw hvw
    (i := (2 : I)) (j := (3 : I)) (by decide)
  have hstat' := (reference_geometry hN' hU' hpg hg hstat hW).1
  let A := pullback g Q
  obtain ⟨c,hca,hc0,hcd,hBI,hBD,hBC⟩ :=
    stationary_pullback_normalized A (hN'.regular.mono fun _ h => h.1)
      hN'.regular.self_of_nhds.2.1 hN'.value hN'.first hstat'
  let E := ContinuousLinearEquiv.refl ℝ X
  have hstrict : HasStrictFDerivAt c E.toContinuousLinearMap 0 := by
    change HasStrictFDerivAt c (ContinuousLinearMap.id ℝ X) 0
    rw [← hcd.fderiv]
    exact (hca.contDiffAt (n := 1)).hasStrictFDerivAt le_rfl
  let f := hstrict.toPartialHomeomorph c
  let d : X → X := f.symm
  have hsrc : (0 : X) ∈ f.source := hstrict.mem_toPartialHomeomorph_source
  have hda : AnalyticAt ℝ d 0 := by
    rw [← hc0]
    exact f.analyticAt_symm' (i := E) hsrc hca hcd.fderiv
  have hdl : d ∘ c =ᶠ[𝓝 0] id := hstrict.eventually_left_inverse
  have hdr : c ∘ d =ᶠ[𝓝 0] id := by rw [← hc0]; exact hstrict.eventually_right_inverse
  have hd0 : d 0 = 0 := by
    have ht : d (c 0) = 0 := hdl.self_of_nhds
    simpa only [hc0] using ht
  have hdd : fderiv ℝ d 0 = ContinuousLinearMap.id ℝ X := by
    have hc' : DifferentiableAt ℝ d (c 0) := by rw [hc0]; exact hda.differentiableAt
    have hd := (hc'.hasFDerivAt.comp 0 hcd).fderiv
    rw [hc0,ContinuousLinearMap.comp_id] at hd
    exact hd.symm.trans (by simpa only [fderiv_id] using (hdl.fderiv (𝕜 := ℝ)).self_of_nhds)
  obtain ⟨hN'',hU'',hEq⟩ := reparametrize hN' hU' hc0 hd0 hca hda hdl hdr hBI hBD
  let Q' := Q ∘ c
  let Ψ' := d ∘ Ψ
  let B := pullback g Q'
  have hC : metricThirdPart B = 0 := by
    funext i j k l n
    have h := (congr_jet axis [k,j,i]
      (hEq.mono fun _ hx => congrFun (congrFun hx l) n)).self_of_nhds
    exact h.trans (hBC i j k l n)
  have hΨ : DifferentiableAt ℝ Ψ (e p) := hN'.center ▸
    (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ e.target from hU').self_of_nhds.2.2.2.2.differentiableAt
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hDΨ : fderiv ℝ Ψ' (e p) = fderiv ℝ Ψ (e p) := by
    have hd : DifferentiableAt ℝ d (Ψ (e p)) := by rw [hN'.inverse_center]; exact hda.differentiableAt
    have h := (hd.hasFDerivAt.comp (e p) hΨ.hasFDerivAt).fderiv
    rw [hN'.inverse_center,hdd,ContinuousLinearMap.id_comp] at h
    exact h
  have HW : EinsteinStationaryOrdinaryApproximation.markedWeyl B κ ≠ 0 :=
    (reference_geometry hN'' hU'' hpg hg hstat hW).2
  obtain ⟨HI,HP,HA,HD,HE,HC⟩ :=
    inPhysicalChart_normalized B κ hN''.value hN''.regular hN''.first hC
  apply stationary_intrinsic_in_chart e p hp g κ v w hN'' hU''
    (hDΨ ▸ hva) (hDΨ ▸ hwa)
    (inPhysicalChart B) (inHullChart_inPhysicalChart B) HI HP HA HD HE HC
  simpa only [inHullChart_inPhysicalChart] using HW

end KKM.EinsteinStationarySmoothApproximation
