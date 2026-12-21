import EinsteinJetIncidence

/-! Common-neighborhood realization of the dimension-six good-jet locus. -/

open Filter Set Metric
open scoped Topology Matrix

namespace KKM.EinsteinSixDensity

open CoordinateMetricJet (Coords axis D)
open CoordinateRicci (Mat)
open EinsteinPrescribedOneJet (SixSpatial JetOn VariationOn ParametersOn parameterDimensionOn
  variationCoordinatesOn curvatureOneJetOn realize_higher_prescribed_first_jets)
open EinsteinGaussianEquations (Space)
open EinsteinGaussianEvolution (atParameter)
open AnalyticGaussianChart (MetricFamilyOf)
open NonlinearRicciPullback (einsteinDefect)
open AnalyticDirectionalJets (jet)
open EinsteinJetGeneralDimension (Axis)
open EinsteinJetIncidence (Jet Variation CyclicFrame cyclicDet ResidualGood open_dense_einstein_jets)
open EinsteinFiveDensity (reindex reindexVariation uniform_spatial_jets)

set_option synthInstance.maxSize 400
set_option maxRecDepth 2048

abbrev Physical := Option SixSpatial
abbrev X := Space SixSpatial
abbrev V := Coords (Axis 2)
abbrev Parameters := ParametersOn SixSpatial
abbrev Family := MetricFamilyOf SixSpatial (parameterDimensionOn SixSpatial)

noncomputable def index : Physical ≃ Axis 2 :=
  Fintype.equivOfCardEq (by simp [SixSpatial, EinsteinPrescribedOneJet.HigherSpatial,
    EinsteinHigherConstraintNormal.Spatial, Axis])

/-- The fixed relabeling from the metric coordinates to the incidence frame. -/
noncomputable def frameJet (j : JetOn SixSpatial) : Jet 2 := reindex index.symm j

def Good {k : ℕ} (M : Matrix (Axis k) (Axis k) ℝ) (v w : Coords (Axis k)) (j : Jet k) : Prop :=
  cyclicDet M w j ≠ 0 ∧ ResidualGood v w j

set_option maxHeartbeats 1800000 in
/-- Each normalized analytic Einstein germ in the higher-dimensional model is the
central member of one Einstein family at the same constant, with
arbitrarily small parameters satisfying the two Jacobi tests. -/
theorem realize_good_higher {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (I : Option (EinsteinPrescribedOneJet.HigherSpatial κ) ≃ Axis k)
    (g : Space (EinsteinPrescribedOneJet.HigherSpatial κ) →
      Mat (Option (EinsteinPrescribedOneJet.HigherSpatial κ))) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space (EinsteinPrescribedOneJet.HigherSpatial κ)), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ k i j, D k (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space (EinsteinPrescribedOneJet.HigherSpatial κ)), einsteinDefect g lam y = 0)
    {v w : Coords (Axis k)} (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    ∃ (M : Matrix (Axis k) (Axis k) ℝ), CyclicFrame M v w ∧
      ∃ r > 0, ∃ G : MetricFamilyOf (EinsteinPrescribedOneJet.HigherSpatial κ)
        (EinsteinPrescribedOneJet.parameterDimensionOn (EinsteinPrescribedOneJet.HigherSpatial κ)),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      (∀ (a : List (Option (EinsteinPrescribedOneJet.HigherSpatial κ))) (i j : Option (EinsteinPrescribedOneJet.HigherSpatial κ)),
        TendstoUniformlyOn (fun θ y => jet axis a (fun z => G (atParameter θ z) i j) y)
          (jet axis a (fun z => g z i j)) (𝓝 0) (Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : ParametersOn (EinsteinPrescribedOneJet.HigherSpatial κ) in 𝓝 0, θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
        Good M v w (reindex I.symm (curvatureOneJetOn (G ∘ atParameter θ))) := by
  obtain ⟨r,hr,G,hreg,hE,hcentral,hJ⟩ :=
    realize_higher_prescribed_first_jets (κ := κ) g lam gI gp ga gD ge
  let base := reindex I.symm (curvatureOneJetOn g)
  obtain ⟨M,hM,_,hd,_⟩ := open_dense_einstein_jets hvv hww hvw base
  let A : ParametersOn (EinsteinPrescribedOneJet.HigherSpatial κ) ≃L[ℝ] VariationOn (EinsteinPrescribedOneJet.HigherSpatial κ) := (variationCoordinatesOn (ι := (EinsteinPrescribedOneJet.HigherSpatial κ))).symm
  let B : ParametersOn (EinsteinPrescribedOneJet.HigherSpatial κ) ≃L[ℝ] Variation k := A.trans (reindexVariation I)
  have hD : Dense {θ : ParametersOn (EinsteinPrescribedOneJet.HigherSpatial κ) | Good M v w (base + (B θ).val)} :=
    hd.preimage B.toHomeomorph.isOpenMap
  refine ⟨M,hM,r,hr,G,hreg,hE,hcentral,
    fun a i j => uniform_spatial_jets hr (fun y hy => (hreg y hy).2) hcentral a i j,?_⟩
  have hfreq := mem_closure_iff_frequently.mp (hD (0 : ParametersOn (EinsteinPrescribedOneJet.HigherSpatial κ)))
  refine (hfreq.and_eventually (Metric.ball_mem_nhds (0 : ParametersOn (EinsteinPrescribedOneJet.HigherSpatial κ)) hr)).mono ?_
  rintro θ ⟨hgood,hθ⟩
  have hp : variationCoordinatesOn (A θ) = θ :=
    (variationCoordinatesOn (ι := (EinsteinPrescribedOneJet.HigherSpatial κ))).apply_symm_apply θ
  have hj := hJ (A θ) (by rwa [hp])
  rw [hp] at hj
  refine ⟨hθ,hj.1,?_⟩
  rw [hj.2]
  exact hgood

set_option maxHeartbeats 1800000 in
/-- Each normalized analytic Einstein germ in dimension six is the
central member of one Einstein family at the same constant, with
arbitrarily small parameters satisfying the two Jacobi tests. -/
theorem realize_good_six (g : X → Mat Physical) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : X), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ k i j, D k (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : X), einsteinDefect g lam y = 0)
    {v w : V} (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    ∃ (M : Matrix (Axis 2) (Axis 2) ℝ), CyclicFrame M v w ∧
      ∃ r > 0, ∃ G : Family,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      (∀ (a : List Physical) (i j : Physical),
        TendstoUniformlyOn (fun θ y => jet axis a (fun z => G (atParameter θ z) i j) y)
          (jet axis a (fun z => g z i j)) (𝓝 0) (Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : Parameters in 𝓝 0, θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
        Good M v w (frameJet (curvatureOneJetOn (G ∘ atParameter θ))) :=
  realize_good_higher index g lam gI gp ga gD ge hvv hww hvw

#print axioms realize_good_six
#print axioms realize_good_higher

end KKM.EinsteinSixDensity
