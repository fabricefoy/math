import HarmonicEinsteinCoordinates
import SmoothEinsteinAssembly

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.EinsteinSmoothAssembly

open CoordinateMetricJet CoordinateRicci GaussianMetricPullback ShortGeodesicChart AnalyticDirectionalJets
open NonlinearRicciPullback (einsteinDefect)
open HarmonicEinsteinCoordinates (exists_analytic_einstein_chart)
open AnalyticGaussianChart (Physical MetricFamily)
open EinsteinGaussianEvolution (atParameter)
open EinsteinPrescribedOneJet (Jet CompatibleJet curvatureOneJet curvatureOneJet_compatible
  variationCoordinates parameterDimension Parameters HigherSpatial)
open EinsteinJetGeneralDimension (Axis)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)

set_option maxHeartbeats 3000000 in
/-- The four-dimensional family and its hull approximation from a smooth
Einstein background. The harmonic and normalized chart are constructed. -/
theorem four_family_and_hulls_of_smooth_einstein
    (g : Domain → Mat Physical) (p : Domain) (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    {W : Set Domain} (hW : W ∈ 𝓝 p) :
    ∃ q ψ a b : Domain → Domain,
      let Q := q ∘ a
      let Ψ := b ∘ ψ
      ∃ hN : NormalizedReference g p lam Q Ψ,
      ∃ r > 0, ∃ R > 0, R ≤ r/2 ∧ closedBall 0 R ⊆ chartRegion Q Ψ W ∧
        ∃ G : MetricFamily parameterDimension,
        (∀ y ∈ ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
        (∀ θ x, atParameter θ x ∈ ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
        EqOn (G ∘ atParameter 0) (pullback g Q) (ball 0 r) ∧
        (∀ (J : Jet) (hJ : CompatibleJet lam J),
          let θ := variationCoordinates ⟨J - curvatureOneJet (pullback g Q),
            hJ.sub (curvatureOneJet_compatible lam hN.value
              (hN.regular.mono fun _ h => h.1)
              (fun i j => hN.regular.self_of_nhds.2.1 i j) hN.first
              (hN.regular.mono fun _ h => h.2.2))⟩
          θ ∈ ball 0 r → G (atParameter θ 0) = 1 ∧ curvatureOneJet (G ∘ atParameter θ) = J) ∧
        ∀ v w : Domain, metricPairing g p v v = 1 → metricPairing g p w w = 1 →
          metricPairing g p v w = 0 →
          fderiv ℝ Q 0 (fderiv ℝ Ψ p v) = v ∧ fderiv ℝ Q 0 (fderiv ℝ Ψ p w) = w ∧
          ∃ θ : ℕ → Parameters, Tendsto θ atTop (𝓝 0) ∧
            (∀ n, θ n ∈ ball 0 r ∧ G (atParameter (θ n) 0) = 1 ∧
              HasOrdinaryNonclosedRadialHullsIn (G ∘ atParameter (θ n)) (ball 0 R)
                (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)) ∧
            ∀ (d : List Physical) i j,
              TendstoUniformlyOn (fun n => jet axis d (fun x => G (atParameter (θ n) x) i j))
                (jet axis d (fun x => pullback g Q x i j)) atTop (closedBall 0 R) := by
  obtain ⟨q,ψ,hq0,hψp,hqn,hψn,hl,hr,ha⟩ := exists_analytic_einstein_chart g p lam hp hg he
  have h₂ (i j : Physical) : ContDiffAt ℝ 2 (fun x => g x i j) p :=
    (hg.self_of_nhds i j).of_le (by decide)
  obtain ⟨a,b,h⟩ := four_smooth_family_and_hulls g p lam hq0 hψp hqn hψn hl hr hp h₂ he ha hW
  exact ⟨q,ψ,a,b,h⟩

set_option maxHeartbeats 3000000 in
/-- The fixed-pair higher-dimensional sequence from a smooth Einstein
background. The chart is constructed before choosing the sequence. -/
theorem higher_ordinary_approximation_of_smooth_einstein
    {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (I : Option (HigherSpatial κ) ≃ Axis k)
    (g : Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)))
    (p : Coords (Option (HigherSpatial κ))) (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    {v w : Coords (Option (HigherSpatial κ))}
    (hv : metricPairing g p v v = 1) (hw : metricPairing g p w w = 1)
    (hvw : metricPairing g p v w = 0)
    {W : Set (Coords (Option (HigherSpatial κ)))} (hW : W ∈ 𝓝 p) :
    ∃ q ψ a b : Coords (Option (HigherSpatial κ)) → Coords (Option (HigherSpatial κ)),
      let Q := q ∘ a
      let Ψ := b ∘ ψ
      NormalizedReference g p lam Q Ψ ∧
      fderiv ℝ Q 0 (fderiv ℝ Ψ p v) = v ∧ fderiv ℝ Q 0 (fderiv ℝ Ψ p w) = w ∧
      ∃ R > 0, closedBall 0 R ⊆ chartRegion Q Ψ W ∧
        ∃ G : ℕ → Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)),
          (∀ n, G n 0 = 1 ∧
            (∀ x ∈ ball 0 R, (G n x).PosDef ∧
              (∀ i j, AnalyticAt ℝ (fun y => G n y i j) x) ∧ einsteinDefect (G n) lam x = 0) ∧
            HasOrdinaryNonclosedRadialHullsIn (G n) (ball 0 R)
              (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)) ∧
          ∀ (d : List (Option (HigherSpatial κ))) i j,
            TendstoUniformlyOn (fun n => jet axis d (fun x => G n x i j))
              (jet axis d (fun x => pullback g Q x i j)) atTop (closedBall 0 R) := by
  obtain ⟨q,ψ,hq0,hψp,hqn,hψn,hl,hr,ha⟩ := exists_analytic_einstein_chart g p lam hp hg he
  have h₂ (i j : Option (HigherSpatial κ)) : ContDiffAt ℝ 2 (fun x => g x i j) p :=
    (hg.self_of_nhds i j).of_le (by decide)
  obtain ⟨a,b,h⟩ := higher_smooth_ordinary_approximation I g p lam hq0 hψp hqn hψn hl hr
    hp h₂ he ha hv hw hvw hW
  exact ⟨q,ψ,a,b,h⟩

end KKM.EinsteinSmoothAssembly
