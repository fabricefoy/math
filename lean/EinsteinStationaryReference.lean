import EinsteinImageJet
import EinsteinStationaryOrdinaryApproximation

open Filter Set Metric
open scoped Topology ContDiff Matrix BigOperators

namespace KKM.EinsteinStationaryReference

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussianMetricPullback
open CoordinateCurvature CovariantJacobi EinsteinSmoothAssembly
open EinsteinWeylFrameDerivative (covariantRiemann)
open EinsteinCurvatureJetTransport (lowerR loweredCov)
open EinsteinFourJetCoordinates (I X)
open EinsteinStationaryOrdinaryApproximation (markedWeyl)
open AnalyticCurvatureJets (pairing_pullback)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem model_eq_on_all_vectors (m : GaussLemma.MetricConnection X) (κ : ℝ)
    (h : ∀ i j k l : I, lowerR m 0 (axis i) (axis j) (axis k) (axis l) =
      κ / 3 * ((1 : Mat I) i k * (1 : Mat I) j l - (1 : Mat I) i l * (1 : Mat I) j k))
    (a b c d : X) :
    lowerR m 0 a b c d = κ / 3 * ((a ⬝ᵥ c) * (b ⬝ᵥ d) - (a ⬝ᵥ d) * (b ⬝ᵥ c)) := by
  have hδ (v : X) (i : I) : ∑ j, v j * (1 : Mat I) i j = v i := by
    simp [Matrix.one_apply,mul_ite,eq_comm]
  have f₄ (i j k : I) : lowerR m 0 (axis i) (axis j) (axis k) d =
      κ / 3 * ((1 : Mat I) i k * d j - d i * (1 : Mat I) j k) := by
    rw [(EinsteinCurvatureJetTransport.lowerR_expand m 0 (axis i) (axis j) (axis k) d).2.2.2 d]
    simp_rw [← show ∀ l : I, axis l = (Pi.single l 1 : X) from fun l => rfl,h]
    calc
      _ = κ / 3 * ((1 : Mat I) i k * (∑ l, d l * (1 : Mat I) j l) -
          (∑ l, d l * (1 : Mat I) i l) * (1 : Mat I) j k) := by
        simp only [Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ = _ := by rw [hδ,hδ]
  have f₃ (i j : I) : lowerR m 0 (axis i) (axis j) c d =
      κ / 3 * (c i * d j - d i * c j) := by
    rw [(EinsteinCurvatureJetTransport.lowerR_expand m 0 (axis i) (axis j) c d).2.2.1 c]
    simp_rw [← show ∀ k : I, axis k = (Pi.single k 1 : X) from fun k => rfl,f₄]
    calc
      _ = κ / 3 * ((∑ k, c k * (1 : Mat I) i k) * d j -
          d i * ∑ k, c k * (1 : Mat I) j k) := by
        simp only [Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ = _ := by rw [hδ,hδ]
  have f₂ (i : I) : lowerR m 0 (axis i) b c d =
      κ / 3 * (c i * (b ⬝ᵥ d) - d i * (b ⬝ᵥ c)) := by
    rw [(EinsteinCurvatureJetTransport.lowerR_expand m 0 (axis i) b c d).2.1 b]
    simp_rw [← show ∀ j : I, axis j = (Pi.single j 1 : X) from fun j => rfl,f₃]
    simp only [dotProduct,Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [(EinsteinCurvatureJetTransport.lowerR_expand m 0 a b c d).1 a]
  simp_rw [← show ∀ i : I, axis i = (Pi.single i 1 : X) from fun i => rfl,f₂]
  calc
    _ = κ / 3 * ((∑ i, a i * c i) * (b ⬝ᵥ d) -
        (∑ i, a i * d i) * (b ⬝ᵥ c)) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    _ = _ := rfl

/-- Nonzero Weyl at a four-dimensional Einstein point means the actual
curvature differs from the space-form model of the same Einstein constant. -/
def NonspaceFormAt (g : X → Mat I) (p : X) (κ : ℝ) : Prop :=
  ∃ a b c d : X,
    metricPairing g p c (riemann (metricChristoffel g) p a b d) ≠
      κ / 3 * (metricPairing g p a c * metricPairing g p b d -
        metricPairing g p a d * metricPairing g p b c)

/-- The smooth geometric stationarity and nonzero Weyl hypotheses transfer
to the actual curvature components of the analytic normalized reference. -/
theorem reference_geometry {g : X → Mat I} {p : X} {κ : ℝ}
    {Q Ψ : X → X} {W : Set X}
    (hN : NormalizedReference g p κ Q Ψ) (hU : chartRegion Q Ψ W ∈ 𝓝 0)
    (hpg : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hstat : ∀ j a b d : X, covariantRiemann (metricChristoffel g) p j a b d = 0)
    (hw : NonspaceFormAt g p κ) :
    let A := pullback g Q
    (∀ j a b c d, derivativeComponent A j a b c d 0 = 0) ∧ markedWeyl A κ ≠ 0 := by
  let A := pullback g Q
  have hQr := (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU).self_of_nhds.2.2.2.1
  have hQt : Tendsto Q (𝓝 0) (𝓝 p) := by
    simpa only [hN.center] using hQr.continuousAt.tendsto
  have hneigh := ((show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU).and hN.regular).and
    (hQt.eventually (hpg.and hg))
  obtain ⟨U,hdata,ho,h0⟩ := _root_.eventually_nhds_iff.mp hneigh
  have hC : U ⊆ chartRegion Q Ψ W := fun x hx => (hdata x hx).1.1
  obtain ⟨C,hS,hT,_,_,_,_⟩ := OriginalImageChart.restricted_chart ho hC
  have hO : IsOpen (Q '' U) := hT ▸ C.open_target
  have hP : ∀ x ∈ Q '' U, (g x).PosDef := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hdata x hx).2.1
  have hd : ∀ x ∈ Q '' U, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hdata x hx).2.2
  have hA : ∀ x ∈ U, (A x).PosDef := fun x hx => (hdata x hx).1.2.1
  have hAr : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ 3 (fun y => A y i j) x :=
    fun x hx i j => ((hdata x hx).1.2.2.1 i j).contDiffAt
  let m := coordinateMetricConnection A U ho hA
    (fun x hx i j => (hAr x hx i j).differentiableAt (by decide))
  obtain ⟨_,hc,hR⟩ := EinsteinImageJet.image_jet_in_frame g A ho h0 hC hO hP hd hA hAr
    (fun _ _ => rfl)
  refine ⟨?_,?_⟩
  · intro j a b c d
    rw [← hc]
    rw [hN.center]
    change metricPairing g p (fderiv ℝ Q 0 (axis c))
      (covariantRiemann (metricChristoffel g) p (fderiv ℝ Q 0 (axis j))
        (fderiv ℝ Q 0 (axis a)) (fderiv ℝ Q 0 (axis b)) (fderiv ℝ Q 0 (axis d))) = 0
    rw [hstat,map_zero]
  · intro hz
    have hzero (i j k l : I) : lowerR m 0 (axis i) (axis j) (axis k) (axis l) =
        κ / 3 * ((1 : Mat I) i k * (1 : Mat I) j l - (1 : Mat I) i l * (1 : Mat I) j k) := by
      have ht : markedWeyl A κ i j k l = 0 :=
        congrArg (fun T : EinsteinJetSurjectivity.Curvature ℝ => T i j k l) hz
      change component A i j k l 0 - _ = 0 at ht
      exact sub_eq_zero.mp ht
    obtain ⟨a,b,c,d,hWeyl⟩ := hw
    let K := fderiv ℝ Ψ p
    let L := fderiv ℝ Q 0
    have hLK (v : X) : L (K v) = v := (OriginalImageChart.center_pair hN hC h0 v v).2.1
    have hPair (v w : X) : K v ⬝ᵥ K w = metricPairing g p v w :=
      (OriginalImageChart.center_pair hN hC h0 v w).1
    have ht := hR (K a) (K b) (K c) (K d)
    change _ = lowerR m 0 (K a) (K b) (K c) (K d) at ht
    rw [model_eq_on_all_vectors m κ hzero,hPair,hPair,hPair,hPair] at ht
    change _ at hWeyl
    apply hWeyl
    simpa only [hN.center,show ∀ v, fderiv ℝ Q 0 (K v) = v from hLK,lowerR] using ht

end KKM.EinsteinStationaryReference
