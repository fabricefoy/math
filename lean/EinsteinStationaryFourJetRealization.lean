import EinsteinFourJetRealization

/-! A common analytic Einstein family realizing the stationary four-jet slice. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinStationaryFourJetRealization

open CoordinateMetricJet CoordinateRicci
open EinsteinStationarySecondJet EinsteinStationaryJetSection EinsteinStationaryMetricResidual
open EinsteinCubicVariation EinsteinFourJetSection EinsteinFourJetRealization
open AnalyticGaussianChart (Physical MetricFamily)
open GaussianMetricPullback (Domain)
open EinsteinGaussianEvolution (atParameter)
open NonlinearRicciPullback (einsteinDefect)

set_option maxHeartbeats 2000000

/-- On the zero-cubic slice only the second-order trace equation remains. -/
theorem compatible_stationary_iff (κ : ℝ) (A : SecondPart)
    (B : symmetricFourthSpace) :
    IsCompatible κ (A, 0, B) ↔ SymmetricSecond A ∧ TraceCompatible κ A B.val := by
  have hC : SymmetricCubic (0 : CubicPart) := fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  have hT : ∀ m b d : I, (∑ a, curvatureFromSecond ((0 : CubicPart) m) a b a d) = 0 := by
    intro m b d
    simp [curvatureFromSecond]
  exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, hC, h.2, hT⟩⟩

/-- Compatible normalized jets with vanishing third metric derivatives. -/
abbrev StationaryJets (κ : ℝ) := {j : CompatibleJets κ // j.val.2.1 = 0}

/-- The same family realizes the whole nearby compatible jet neighborhood,
in particular its stationary slice. The spatial and parameter balls are common.
The central member agrees with the given metric on the spatial ball. -/
theorem realize_stationary_four_jet_patch
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0)
    (gC : (metricFourJet g gp ga).2.1 = 0) :
    let j₀ : StationaryJets κ := ⟨⟨metricFourJet g gp ga,
      metricFourJet_compatible κ gI gp ga gD ge⟩, gC⟩
    ∃ r > 0, ∃ G : MetricFamily parameterCount,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧
        ∀ i j, AnalyticAt ℝ (fun w => G w i j) y) ∧
      (∀ θ ∈ Metric.ball 0 r, ∀ x ∈ Metric.ball 0 r,
        einsteinDefect (G ∘ atParameter θ) κ x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∃ φ : StationaryJets κ → ParameterVector, Continuous φ ∧ φ j₀ = 0 ∧
        ∃ U ∈ 𝓝 j₀, ∀ j ∈ U, φ j ∈ Metric.ball 0 r ∧
          ∃ (hp : ∀ᶠ x in 𝓝 0, ((G ∘ atParameter (φ j)) x).PosDef)
            (ha : ∀ i k, AnalyticAt ℝ (fun x => (G ∘ atParameter (φ j)) x i k) 0),
            (G ∘ atParameter (φ j)) 0 = 1 ∧
            (∀ m i k, D m (fun x => (G ∘ atParameter (φ j)) x i k) 0 = 0) ∧
            metricFourJet (G ∘ atParameter (φ j)) hp ha = j.val.val := by
  dsimp only
  let z := inverseExtension κ (metricFourJet g gp ga)
  let j₀ : CompatibleJets κ := ⟨metricFourJet g gp ga, metricFourJet_compatible κ gI gp ga gD ge⟩
  let e := prescribedHomeomorph κ z
  have he0 : e 0 = j₀ := by
    apply Subtype.ext
    change prescribed κ z 0 = metricFourJet g gp ga
    rw [prescribed_zero]
    exact parametrization_inverse (metricFourJet_compatible κ gI gp ga gD ge)
  obtain ⟨r, hr, G, hreg, hE, hcenter, hjet⟩ :=
    realize_nearby_four_jets g κ gI gp ga gD ge
  let φ : StationaryJets κ → ParameterVector := fun j => e.symm j.val
  have hφ : Continuous φ := e.symm.continuous.comp continuous_subtype_val
  have hφ0 : φ ⟨j₀, gC⟩ = 0 := by
    change e.symm j₀ = 0
    rw [← he0, e.symm_apply_apply]
  have hU : φ ⁻¹' Metric.ball 0 r ∈ 𝓝 (⟨j₀, gC⟩ : StationaryJets κ) := by
    apply hφ.continuousAt.preimage_mem_nhds
    rw [hφ0]
    exact Metric.ball_mem_nhds _ hr
  refine ⟨r, hr, G, hreg, hE, hcenter, φ, hφ, hφ0, _, hU, ?_⟩
  intro j hj
  obtain ⟨hp, ha, hi, hd, he⟩ := hjet (φ j) hj
  refine ⟨hj, hp, ha, hi, hd, ?_⟩
  rw [he]
  change prescribed κ z (e.symm j.val) = j.val.val
  rw [← prescribedHomeomorph_value κ z, e.apply_symm_apply]

#print axioms compatible_stationary_iff
#print axioms realize_stationary_four_jet_patch

end KKM.EinsteinStationaryFourJetRealization
