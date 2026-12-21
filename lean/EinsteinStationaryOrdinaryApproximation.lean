import EinsteinStationaryApproximation
import EinsteinFourJetCoordinates
import StationaryRadialAssembly

open Set Filter Metric
open scoped Topology Matrix

namespace KKM.EinsteinStationaryOrdinaryApproximation

open CoordinateMetricJet CoordinateRicci
open EinsteinFourJetCoordinates
open EinsteinFourJetRealization (metricFourJet metricFourJet_compatible)
open EinsteinStationaryApproximation
open EinsteinJetRealization (normal_jet_symbol)
open EinsteinCubicVariation (metricThirdPart)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)
open StationaryJoint (curvatureDeviation constant_model)
open AnalyticDirectionalJets (jet)
open AnalyticGaussianChart (Physical)
open GaussianMetricPullback (Domain)
open NonlinearRicciPullback (einsteinDefect)

set_option maxHeartbeats 2500000

/-- The Weyl components at a marked Einstein point with identity metric. -/
noncomputable def markedWeyl (G : X → Mat I) (κ : ℝ) :
    EinsteinJetSurjectivity.Curvature ℝ :=
  fun a b c d => component G a b c d 0 -
    κ / 3 * ((1 : Mat I) a c * (1 : Mat I) b d - (1 : Mat I) a d * (1 : Mat I) b c)

theorem changeLabels_norm (x : X) : ‖changeLabels x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    exact norm_le_pi_norm x (label.symm i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (changeLabels x))]
    intro i
    simpa only [changeLabels_apply,label.symm_apply_apply] using
      norm_le_pi_norm (changeLabels x) (label i)

theorem changeLabels_ball (R : ℝ) :
    changeLabels ⁻¹' ball 0 R = ball (0 : X) R := by
  ext x
  simp only [mem_preimage, mem_ball, dist_zero_right, changeLabels_norm]

theorem changeLabels_closedBall (R : ℝ) :
    changeLabels ⁻¹' closedBall 0 R = closedBall (0 : X) R := by
  ext x
  simp only [mem_preimage, mem_closedBall, dist_zero_right, changeLabels_norm]

private theorem markedWeyl_read
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ i j k, D i (fun x => g x j k) 0 = 0)
    (j : EinsteinStationaryFourJetRealization.StationaryJets κ)
    (hj : metricFourJet g gp ga = j.val.val) :
    markedWeyl (inHullChart g) κ = curvatureDeviation κ (stationaryHomeomorph κ j) := by
  have hp : ∀ᶠ x in 𝓝 (0 : X), (inHullChart g x).PosDef :=
    (changeLabels.continuous.tendsto' _ _ changeLabels.map_zero).eventually gp |>.mono
      (fun _ hx => inHullChart_posDef hx)
  have hD (a i k : I) : D a (fun x => inHullChart g x i k) 0 = 0 := by
    rw [inHullChart_first,map_zero]
    exact gD _ _ _
  have ha (i k : I) : ContDiffAt ℝ 3 (fun x => inHullChart g x i k) 0 :=
    (inHullChart_analytic (by simpa only [map_zero] using ga) i k).contDiffAt
  have hA := (inHullChart_parts gp ga).1
  rw [hj] at hA
  funext a b c d
  change component (inHullChart g) a b c d 0 - _ =
    curvatureFromSecond j.val.val.1 a b c d - _
  rw [(normal_jet_symbol hp ha (inHullChart_one gI) hD a b c d 0).1,hA]
  simp only [constant_model]

/-- Analytic stationary Einstein germs in normalized marked coordinates
admit stationary approximants with nonzero Weyl and actual radial hulls. -/
theorem stationary_ordinary_approximation_in_frame
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ i j k, D i (fun x => g x j k) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0)
    (gC : (metricFourJet g gp ga).2.1 = 0)
    (gW : markedWeyl (inHullChart g) κ ≠ 0)
    {W : Set X} (hW : W ∈ 𝓝 (0 : X)) :
    ∃ R > 0, closedBall 0 R ⊆ W ∧ ∃ A : ℕ → X → Mat I,
      (∀ n, A n 0 = 1 ∧
        (∀ x ∈ ball 0 R, (A n x).PosDef ∧
          (∀ i j, AnalyticAt ℝ (fun y => A n y i j) x) ∧ einsteinDefect (A n) κ x = 0) ∧
        (∀ m a b c d, derivativeComponent (A n) m a b c d 0 = 0) ∧
        markedWeyl (A n) κ ≠ 0 ∧
        HasOrdinaryNonclosedRadialHullsIn (A n) (ball 0 R) (axis 2) (axis 3)) ∧
      ∀ (d : List I) i j,
        TendstoUniformlyOn (fun n => jet axis d (fun x => A n x i j))
          (jet axis d (fun x => inHullChart g x i j)) atTop (closedBall 0 R) := by
  let j₀ : EinsteinStationaryFourJetRealization.StationaryJets κ :=
    ⟨⟨metricFourJet g gp ga,metricFourJet_compatible κ gI gp ga gD ge⟩,gC⟩
  have gW' : curvatureDeviation κ (stationaryHomeomorph κ j₀) ≠ 0 :=
    (markedWeyl_read g κ gI gp ga gD j₀ rfl) ▸ gW
  have hW' : changeLabels.symm ⁻¹' W ∈ 𝓝 (0 : Domain) :=
    (changeLabels.symm.continuous.tendsto' _ _ changeLabels.symm.map_zero).eventually hW
  obtain ⟨M,hM,R,hR,hRW,A,hA,hconv⟩ :=
    stationary_approximation_in_frame g κ gI gp ga gD ge gC gW' hW'
  have hb : ∀ x ∈ ball (0 : X) R, changeLabels x ∈ ball 0 R := by
    intro x hx
    rw [← changeLabels_ball R] at hx
    exact hx
  have hclosed : ∀ x ∈ closedBall (0 : X) R, changeLabels x ∈ closedBall 0 R := by
    intro x hx
    rw [← changeLabels_closedBall R] at hx
    exact hx
  have h0 : (0 : X) ∈ ball 0 R := mem_ball_self hR
  refine ⟨R,hR,?_,fun n => inHullChart (A n),?_,?_⟩
  · intro x hx
    simpa only [mem_preimage,changeLabels.symm_apply_apply] using hRW (hclosed x hx)
  · intro n
    obtain ⟨hI,hD,hreg,j,⟨hp,ha,hj⟩,hW,hcyc,hres⟩ := hA n
    let B := inHullChart (A n)
    have hBI : B 0 = 1 := inHullChart_one hI
    have hBD (a i k : I) : D a (fun x => B x i k) 0 = 0 := by
      change D a (fun x => inHullChart (A n) x i k) 0 = 0
      rw [inHullChart_first,map_zero]
      exact hD _ _ _
    have hBa (x : X) (hx : x ∈ ball 0 R) (i k : I) :
        AnalyticAt ℝ (fun y => B y i k) x :=
      inHullChart_analytic (hreg _ (hb x hx)).2.1 i k
    have hBp (x : X) (hx : x ∈ ball 0 R) : (B x).PosDef :=
      inHullChart_posDef (hreg _ (hb x hx)).1
    have hBκ (x : X) (hx : x ∈ ball 0 R) : einsteinDefect B κ x = 0 := by
      have hr := hreg _ (hb x hx)
      rw [einsteinDefect_inHullChart κ hr.1 (fun i j => (hr.2.1 i j).contDiffAt),hr.2.2]
      rfl
    have hBp₀ : ∀ᶠ x in 𝓝 (0 : X), (B x).PosDef :=
      (show ∀ᶠ x in 𝓝 (0 : X), x ∈ ball 0 R from ball_mem_nhds (0 : X) hR).mono hBp
    obtain ⟨hsecond,hthird,hfourth⟩ := inHullChart_parts hp ha
    rw [hj] at hsecond hthird hfourth
    refine ⟨hBI,fun x hx => ⟨hBp x hx,hBa x hx,hBκ x hx⟩,?_,?_,?_⟩
    · intro m a b c d
      rw [(normal_jet_symbol hBp₀ (fun i j => (hBa 0 h0 i j).contDiffAt) hBI hBD a b c d m).2]
      change curvatureFromSecond (metricThirdPart B m) a b c d = 0
      rw [hthird,j.prop]
      simp [curvatureFromSecond]
    · rw [markedWeyl_read (A n) κ hI hp ha hD j hj]
      exact hW
    · apply StationaryRadialAssembly.radial_of_stationary_good B isOpen_ball h0 hBp
        (fun x hx i k => (hBa x hx i k).contDiffAt) hBI hBD
      · rw [hsecond,hfourth]
        exact hres
      · exact hM
      · rw [hsecond]
        exact hcyc
  · intro d i j U hU
    have h := hconv (d.map label) (label i) (label j) U hU
    filter_upwards [h] with n hn x hx
    rw [show (fun y => inHullChart (A n) y i j) = (fun y => A n y (label i) (label j)) ∘
        changeLabels from rfl, show (fun y => inHullChart g y i j) =
        (fun y => g y (label i) (label j)) ∘ changeLabels from rfl, jet_relabel,jet_relabel]
    have hj (f : Domain → ℝ) (w : List I) : jet (axis ∘ label) w f = jet axis (w.map label) f := by
      induction w generalizing f with
      | nil => rfl
      | cons a w ih => simp only [List.map_cons,jet,Function.comp_apply,ih]
    simpa only [Function.comp_apply,hj] using hn (changeLabels x) (hclosed x hx)

end KKM.EinsteinStationaryOrdinaryApproximation
