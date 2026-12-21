import EinsteinStationaryOrdinaryApproximation

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinStationaryRelabel

open EinsteinFourJetCoordinates
open EinsteinCubicVariation (metricThirdPart)
open EinsteinFourJetRealization (metricFourJet)
open CoordinateMetricJet CoordinateRicci
open AnalyticGaussianChart (Physical)
open GaussianMetricPullback (Domain)
open NonlinearRicciPullback (einsteinDefect)

/-- The realization chart uses the same four coordinate axes with
the time axis labeled separately. -/
noncomputable def inPhysicalChart (A : X → Mat I) (x : Domain) : Mat Physical :=
  (A (changeLabels.symm x)).submatrix label.symm label.symm

@[simp] theorem inHullChart_inPhysicalChart (A : X → Mat I) :
    inHullChart (inPhysicalChart A) = A := by
  funext x
  ext i j
  simp [inHullChart,inPhysicalChart]

theorem inPhysicalChart_normalized
    (A : X → Mat I) (κ : ℝ) (hI : A 0 = 1)
    (hN : ∀ᶠ x in 𝓝 (0 : X), (A x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => A y i j) x) ∧ einsteinDefect A κ x = 0)
    (hD : ∀ i j k, D i (fun x => A x j k) 0 = 0)
    (hC : metricThirdPart A = 0) :
    let G := inPhysicalChart A
    G 0 = 1 ∧
      ∃ (hp : ∀ᶠ x in 𝓝 0, (G x).PosDef)
        (ha : ∀ i j, AnalyticAt ℝ (fun x => G x i j) 0),
        (∀ i j k, D i (fun x => G x j k) 0 = 0) ∧
        (∀ᶠ x in 𝓝 0, einsteinDefect G κ x = 0) ∧
        (metricFourJet G hp ha).2.1 = 0 := by
  let G := inPhysicalChart A
  have hGI : G 0 = 1 := by
    ext i j
    simp [G,inPhysicalChart,hI,Matrix.one_apply,label.symm.injective.eq_iff]
  have hN' : ∀ᶠ x in 𝓝 (0 : Domain), (A (changeLabels.symm x)).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => A y i j) (changeLabels.symm x)) ∧
      einsteinDefect A κ (changeLabels.symm x) = 0 :=
    (changeLabels.symm.continuous.tendsto' _ _ changeLabels.symm.map_zero).eventually hN
  have hPG (x : Domain) (hx : (A (changeLabels.symm x)).PosDef) : (G x).PosDef := by
    refine ⟨?_,?_⟩
    · ext i j
      exact congrFun (congrFun hx.1 (label.symm i)) (label.symm j)
    · intro u hu
      have hv : changeLabels.symm u ≠ 0 :=
        fun hz => hu (changeLabels.symm.injective (hz.trans changeLabels.symm.map_zero.symm))
      exact hx.2 (changeLabels.symm u) hv
  have hAG (x : Domain) (hx : ∀ i j, AnalyticAt ℝ (fun y => A y i j) (changeLabels.symm x))
      (i j : Physical) : AnalyticAt ℝ (fun y => G y i j) x :=
    (hx (label.symm i) (label.symm j)).comp (changeLabels.symm.analyticAt x)
  have hp := hN'.mono fun x hx => hPG x hx.1
  have ha := hAG 0 hN'.self_of_nhds.2.1
  refine ⟨hGI,hp,ha,?_,?_,?_⟩
  · intro i j k
    have h := inHullChart_first (g := G) (label.symm i) (label.symm j) (label.symm k) 0
    rw [inHullChart_inPhysicalChart] at h
    simpa only [map_zero,label.apply_symm_apply,hD] using h.symm
  · filter_upwards [hN'] with x hx
    have h := einsteinDefect_inHullChart (g := G) (x := changeLabels.symm x) κ
      (by simpa only [changeLabels.apply_symm_apply] using hPG x hx.1)
      (by rw [changeLabels.apply_symm_apply]; exact fun i j => (hAG x hx.2.1 i j).contDiffAt)
    rw [inHullChart_inPhysicalChart,changeLabels.apply_symm_apply,hx.2.2] at h
    ext i j
    simpa only [Matrix.submatrix_apply,Matrix.zero_apply,label.apply_symm_apply] using
      (congrFun (congrFun h (label.symm i)) (label.symm j)).symm
  · have ht := (inHullChart_parts hp ha).2.1
    rwa [inHullChart_inPhysicalChart,hC,eq_comm] at ht

end KKM.EinsteinStationaryRelabel
