import StationaryRadialHull
import StationaryJacobiRead
import StationaryJoint
import EinsteinSixHull

open Filter Set
open scoped Topology InnerProductSpace Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace KKM.StationaryRadialAssembly
open CoordinateMetricJet CoordinateRicci ShortGeodesicChart
open ParallelJacobi CovariantJacobi ShortChordJacobiJet EinsteinRadialHull StationaryRadialHull
open EinsteinStationaryMetricResidual EinsteinStationaryTestCharts
open EinsteinSixHull (span_of_metric toIncidenceFrame fromIncidenceFrame)
open EinsteinJetIncidence (CyclicFrame cyclicDet)
open StationaryJoint (axes generator₁ generator₂ secondJet)
open EinsteinJetRealization (normal_jet_symbol)
open GibbonsHawkingFamily (metric_contract contractChord)

private theorem marked_axis_two : fromIncidenceFrame axes generator₁ = axis 2 := by
  funext i
  simp [fromIncidenceFrame,generator₁,axis,Pi.single_apply,axes.injective.eq_iff]

private theorem marked_axis_three : fromIncidenceFrame axes generator₂ = axis 3 := by
  funext i
  simp [fromIncidenceFrame,generator₂,axis,Pi.single_apply,axes.injective.eq_iff]

private theorem read_curvature_contraction
    (G : Coords (Fin 4) → Mat (Fin 4)) {O : Set (Coords (Fin 4))}
    (ho : IsOpen O) (h₀ : 0 ∈ O) (hp : ∀ x ∈ O, (G x).PosDef)
    (ha : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0)
    (hI : G 0 = 1) (hD : ∀ i j k, D i (fun x => G x j k) 0 = 0)
    (n z : Coords (Fin 4)) :
    toIncidenceFrame axes z ⬝ᵥ (EinsteinFiveDensity.raw (secondJet (metricSecondPart G 0))
      (toIncidenceFrame axes n,generator₁)).1 =
      n ⬝ᵥ curvature (metricChristoffel G) 0 (fromIncidenceFrame axes generator₁) z := by
  let u := fromIncidenceFrame axes generator₁
  have hu (a : EinsteinJetGeneralDimension.Axis 0) : generator₁ a = u (axes.symm a) := by
    simp [u,fromIncidenceFrame]
  have hp₀ : ∀ᶠ x in 𝓝 (0 : Coords (Fin 4)), (G x).PosDef := (show ∀ᶠ x in 𝓝 (0 : Coords (Fin 4)), x ∈ O from ho.mem_nhds h₀).mono hp
  have hc (a b c d : Fin 4) : component G a b c d 0 =
      curvatureFromSecond (metricSecondPart G 0) a b c d :=
    (normal_jet_symbol hp₀ ha hI hD a b c d 0).1
  have h := metric_contract G 0 z u n
  rw [metricPairing_eq_dotProduct,hI,Matrix.one_mulVec] at h
  rw [h]
  change (∑ i : EinsteinJetGeneralDimension.Axis 0, z (axes.symm i) *
    (∑ a, ∑ b, ∑ c, curvatureFromSecond (metricSecondPart G 0)
      (axes.symm i) (axes.symm a) (axes.symm b) (axes.symm c) *
        generator₁ a * n (axes.symm b) * generator₁ c)) = _
  simp only [contractChord,hc,Finset.mul_sum,hu]
  apply Fintype.sum_equiv axes.symm
  intro i
  apply Fintype.sum_equiv axes.symm
  intro a
  apply Fintype.sum_equiv axes.symm
  intro b
  apply Fintype.sum_equiv axes.symm
  intro c
  ring

/-- Good stationary jets give ordinary, nonclosed radial minimizing hulls
for the prescribed adapted generators, with equality at every stage. -/
theorem radial_of_stationary_good
    (G : Coords (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) {O : Set (Coords (Fin 4))}
    (ho : IsOpen O) (h0 : (0 : Coords (Fin 4)) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i j, ContDiffAt ℝ 4 (fun y => G y i j) x)
    (hI : G 0 = 1) (hD : ∀ i j k, D i (fun y => G y j k) 0 = 0)
    (hgood : ∀ p : TestPairs, jetTestsOnPair (metricSecondPart G 0) (metricFourthPart G 0) p ≠ 0)
    {M} (hM : CyclicFrame M generator₁ generator₂)
    (hcyc : cyclicDet M generator₂ (secondJet (metricSecondPart G 0)) ≠ 0) :
    HasOrdinaryNonclosedRadialHullsIn G O (axis 2) (axis 3) := by
  have hww : (axis (3 : Fin 4)) ⬝ᵥ axis 3 = 1 := by
    simp [axis, dotProduct, Pi.single_apply]
  have hvw : (axis (2 : Fin 4)) ⬝ᵥ axis 3 = 0 := by
    simp [axis, dotProduct, Pi.single_apply]
  have hv : dotCLM (axis (0 : Fin 4)) (axis 2) = 0 := by
    rw [dotCLM_apply]
    simp [axis, dotProduct, Pi.single_apply]
  have hw : dotCLM (axis (0 : Fin 4)) (axis 3) = 0 := by
    rw [dotCLM_apply]
    simp [axis, dotProduct, Pi.single_apply]
  have hz : 0 < dotCLM (axis (0 : Fin 4)) (axis 0) := by
    rw [dotCLM_apply]
    simp [axis, dotProduct, Pi.single_apply]
  have hPoint : ∀ n u : EuclideanSpace ℝ (Fin 4), ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ axis 2 = 0 → N ⬝ᵥ axis 3 = 0 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 → N ⬝ᵥ curvature (metricChristoffel G) 0 U y = 0 ∧
        N ⬝ᵥ jacobiSecond (metricChristoffel G) 0 U y = 0) → False := by
    intro n u hn hu N U hn₂ hn₃ hnu
    have hn' : N ⬝ᵥ N = 1 := norm_one_dot n hn
    have hu' : U ⬝ᵥ U = 1 := norm_one_dot u hu
    have h₂ : N 2 = 0 := by simpa [axis, dotProduct, Pi.single_apply] using hn₂
    have h₃ : N 3 = 0 := by simpa [axis, dotProduct, Pi.single_apply] using hn₃
    exact StationaryJacobiRead.stationary_pair_excluded G ho h0 hp hg hI hD hgood N U
      h₂ h₃ hn' hu' hnu
  have hSpan := span_of_metric axes G (secondJet (metricSecondPart G 0)) hM
    StationaryJoint.generator_orthonormal.2.2 hcyc
    (read_curvature_contraction G ho h0 hp (fun i j => (hg 0 h0 i j).of_le (by decide)) hI hD)
  rw [marked_axis_two,marked_axis_three] at hSpan
  exact ordinary_radial_of_second_tests_in hww hvw (axis 0) (dotCLM (axis 0)) hv hw hz
    G ho h0 hp (fun x hx i j => (hg x hx i j).differentiableAt (by decide))
    (fun i j => hg 0 h0 i j) hI hSpan hPoint

#print axioms radial_of_stationary_good
end KKM.StationaryRadialAssembly
