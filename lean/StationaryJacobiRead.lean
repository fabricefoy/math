import EinsteinJacobiMetric
import EinsteinStationaryMetricResidual
import EinsteinJetRealization
import EinsteinCubicVariation

open Filter Set
open scoped Topology BigOperators Matrix
namespace KKM.StationaryJacobiRead
open CoordinateMetricJet ShortGeodesicChart CoordinateRicci
open GibbonsHawkingFamily (contractChord)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Finite linear combinations commute with the four-slot contraction. -/
theorem contractChord_sum_mul (c : J → ℝ) (R : J → I → I → I → I → ℝ)
    (w u n : Coords I) :
    contractChord (fun a b d e => ∑ j, c j * R j a b d e) w u n =
      ∑ j, c j * contractChord (R j) w u n := by
  classical
  unfold contractChord
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The second contraction in the stationary jet residual is the
actual second Jacobi contraction, when the connection vanishes at the
normalized point. -/
theorem second_pairing
    [DecidableEq I] (G : Coords I → Matrix I I ℝ) {O : Set (Coords I)}
    (ho : IsOpen O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i j, ContDiffAt ℝ 4 (fun y => G y i j) x)
    {x : Coords I} (hx : x ∈ O) (hI : G x = 1)
    (hD : ∀ i j k, D i (fun y => G y j k) x = 0) (w u n : Coords I) :
    n ⬝ᵥ ShortChordJacobiJet.jacobiSecond (metricChristoffel G) x u w =
      contractChord (fun a b c d => ∑ i, ∑ j, u i * u j *
        secondDerivativeComponent G i j a b c d x) w u n := by
  have h := EinsteinJacobiMetric.metric_jacobiSecond_contraction_at_rest G ho hp hg hx
    (EinsteinJacobiMetric.metricChristoffel_zero hD) w n u
  rw [metricPairing_eq_dotProduct, hI, Matrix.one_mulVec] at h
  rw [h]
  change (∑ i, u i * ∑ j, u j * Kerr.quad
    (fun a b c d => secondDerivativeComponent G i j a b c d x) w u n u) = _
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [contractChord_sum_mul]
  simp_rw [contractChord_sum_mul]
  rfl

open EinsteinStationaryMetricResidual EinsteinStationaryTestCharts CovariantJacobi
open EinsteinStationaryIncidence (TestCoordinates)
open EinsteinJetRealization
open GibbonsHawkingFamily (metric_contract)
open EinsteinStationarySecondJet
open EinsteinCubicVariation

/-- The adapted stationary jet exclusion implies the two actual Jacobi
contractions cannot both vanish at a normalized metric. -/
theorem stationary_frame_excluded
    (G : Coords (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) {O : Set (Coords (Fin 4))}
    (ho : IsOpen O) (h0 : (0 : Coords (Fin 4)) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i j, ContDiffAt ℝ 4 (fun y => G y i j) x)
    (hI : G 0 = 1) (hD : ∀ i j k, D i (fun y => G y j k) 0 = 0)
    (hgood : ∀ p : TestPairs, jetTestsOnPair (metricSecondPart G 0) (metricFourthPart G 0) p ≠ 0)
    (t : TestCoordinates) :
    ¬ (∀ y, frame t 0 ⬝ᵥ y = 0 →
      frame t 0 ⬝ᵥ curvature (metricChristoffel G) 0 (frame t 1) y = 0 ∧
      frame t 0 ⬝ᵥ ShortChordJacobiJet.jacobiSecond (metricChristoffel G) 0 (frame t 1) y = 0) := by
  intro h
  have hp0 : ∀ᶠ x in 𝓝 (0 : Coords (Fin 4)), (G x).PosDef :=
    (show ∀ᶠ x in 𝓝 (0 : Coords (Fin 4)), x ∈ O from ho.mem_nhds h0).mono hp
  have hg0 (i j : Fin 4) := hg 0 h0 i j
  have hr (a b c d : Fin 4) : component G a b c d 0 =
      curvatureFromSecond (metricSecondPart G 0) a b c d :=
    (normal_jet_symbol hp0 (fun i j => (hg0 i j).of_le (by decide)) hI hD a b c d 0).1
  have hh (i j a b c d : Fin 4) : secondDerivativeComponent G i j a b c d 0 =
      curvatureHessian (metricFourthPart G 0) i j a b c d +
        secondCurvatureLower (metricSecondPart G 0) i j a b c d :=
    normal_metric_second_curvature_jet hp0 hg0 hI hD i j a b c d
  have hR (y : Coords (Fin 4)) :
      frame t 0 ⬝ᵥ curvature (metricChristoffel G) 0 (frame t 1) y =
        contractChord (curvatureFromSecond (metricSecondPart G 0)) y (frame t 1) (frame t 0) := by
    have h' := metric_contract G 0 y (frame t 1) (frame t 0)
    rw [metricPairing_eq_dotProduct, hI, Matrix.one_mulVec] at h'
    simpa only [hr] using h'
  have hH (y : Coords (Fin 4)) :
      frame t 0 ⬝ᵥ ShortChordJacobiJet.jacobiSecond (metricChristoffel G) 0 (frame t 1) y =
        contractChord (fun a b c d => ∑ i, ∑ j, frame t 1 i * frame t 1 j *
          (curvatureHessian (metricFourthPart G 0) i j a b c d +
           secondCurvatureLower (metricSecondPart G 0) i j a b c d)) y (frame t 1) (frame t 0) := by
    simpa only [hh] using second_pairing G ho hp hg h0 hI hD y (frame t 1) (frame t 0)
  apply hgood (testParam t)
  apply (testsOnPair_zero_iff _ _ t).mpr
  have hz (i : Fin 4) (hi : i ≠ 0) :
      frame t 0 ⬝ᵥ frame t i = 0 := by simpa [Ne.symm hi] using frame_dot t 0 i
  have h₂ := h (frame t 2) (hz 2 (by decide))
  have h₃ := h (frame t 3) (hz 3 (by decide))
  rw [hR] at h₂ h₃
  rw [hH] at h₂ h₃
  exact Prod.ext (Prod.ext h₂.1 h₃.1) (Prod.ext h₂.2 h₃.2)

/-- Remove the angular parametrization from the exclusion statement. -/
theorem stationary_pair_excluded
    (G : Coords (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) {O : Set (Coords (Fin 4))}
    (ho : IsOpen O) (h0 : (0 : Coords (Fin 4)) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i j, ContDiffAt ℝ 4 (fun y => G y i j) x)
    (hI : G 0 = 1) (hD : ∀ i j k, D i (fun y => G y j k) 0 = 0)
    (hgood : ∀ p : TestPairs, jetTestsOnPair (metricSecondPart G 0) (metricFourthPart G 0) p ≠ 0)
    (n u : Coords (Fin 4)) (hn₂ : n 2 = 0) (hn₃ : n 3 = 0)
    (hn : n ⬝ᵥ n = 1) (hu : u ⬝ᵥ u = 1) (hnu : n ⬝ᵥ u = 0) :
    ¬ (∀ y, n ⬝ᵥ y = 0 → n ⬝ᵥ curvature (metricChristoffel G) 0 u y = 0 ∧
      n ⬝ᵥ ShortChordJacobiJet.jacobiSecond (metricChristoffel G) 0 u y = 0) := by
  let p : TestPairs := ⟨(n,u), hn₂, hn₃, hn, hu, hnu⟩
  obtain ⟨t, ht⟩ := testParam_surjective p
  have ht₀ : frame t 0 = n := congrArg (fun q : TestPairs => q.val.1) ht
  have ht₁ : frame t 1 = u := congrArg (fun q : TestPairs => q.val.2) ht
  simpa only [ht₀, ht₁] using stationary_frame_excluded G ho h0 hp hg hI hD hgood t

#print axioms stationary_pair_excluded
#print axioms stationary_frame_excluded
#print axioms contractChord_sum_mul
#print axioms second_pairing
end KKM.StationaryJacobiRead
