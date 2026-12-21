import HarmonicEinsteinCutoffApplication
import HarmonicPullbackEquations
import AnalyticInverseChart
import WeightedNormalizedMetric

open Filter Set
open scoped Topology ContDiff Matrix

noncomputable section
namespace KKM.HarmonicEinsteinCoordinates

open CoordinateMetricJet CoordinateRicci CoordinateWeylJoin ShortGeodesicChart GaussianMetricPullback
open NonlinearRicciPullback AffineMetricReduction HarmonicPullbackEquations
open HarmonicRicci HarmonicFinalRegularity

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "X" => Coords ι
local notation "order" => (2 * Fintype.card ι + 2)

omit [Nonempty ι] in
private theorem frameInv_harmonic (g : X → Mat ι) (L : X ≃L[ℝ] X) (x : X)
    (h : ∀ i, contractedChristoffel g x i = 0) (k : ι) :
    coordinateLaplacian g (frameInv 0 L) x k = 0 := by
  let P : X →L[ℝ] ℝ := (ContinuousLinearMap.proj k : X →L[ℝ] ℝ).comp L.symm.toContinuousLinearMap
  have he : (fun y : X => frameInv 0 L y k) = (P : X → ℝ) := by
    funext y
    simp [frameInv, P]
  have hD : fderiv ℝ (fun y : X => frameInv 0 L y k) = fun _ => P := by
    funext y
    rw [he, ContinuousLinearMap.fderiv]
  unfold coordinateLaplacian
  rw [hD, fderiv_const]
  have hz (l : ι) :
      (∑ i, ∑ j, (g x)⁻¹ i j * ShortGeodesicChart.christoffelEntry g l i j x) = 0 := h l
  simp [hz, ContinuousLinearMap.zero_apply]

/-- Analytic regularity for a harmonic metric with an arbitrary positive center,
using a linear change of harmonic coordinates followed by analytic recovery. -/
theorem analyticAt_of_harmonic_Einstein
    (g : X → Mat ι) (lam : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ (order : WithTop ℕ∞) (fun x => g x i j) 0)
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (he : ∀ᶠ x in 𝓝 0, einsteinDefect g lam x = 0)
    (hh : ∀ᶠ x in 𝓝 0, ∀ k, contractedChristoffel g x k = 0) :
    ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0 := by
  obtain ⟨L,hI⟩ := exists_frame g 0 hp.self_of_nhds
  let q := frameMap 0 L
  let ψ := frameInv 0 L
  let h := pullback g q
  have hq0 : q 0 = 0 := by simp [q, frameMap]
  have hψ0 : ψ 0 = 0 := by simp [ψ, frameInv]
  have hqa (n : WithTop ℕ∞) : ContDiffAt ℝ n q 0 := (frameMap_contDiff 0 L n).contDiffAt
  have hψa (n : WithTop ℕ∞) : ContDiffAt ℝ n ψ 0 := (frameInv_contDiff 0 L n).contDiffAt
  have hl : q ∘ ψ =ᶠ[𝓝 0] id := Eventually.of_forall (frameMap_inv 0 L)
  have hr : ψ ∘ q =ᶠ[𝓝 0] id := Eventually.of_forall (frameInv_map 0 L)
  have hle : (2 : WithTop ℕ∞) ≤ (order : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 _
  have h₂ : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) 0 :=
    fun i j => (hg i j).of_le hle
  have hg₂ : ∀ᶠ x in 𝓝 0, ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (h₂ i j).eventually (by decide)
  have hΔ : ∀ᶠ x in 𝓝 0, ∀ k, coordinateLaplacian g ψ x k = 0 :=
    hh.mono fun x hx k => frameInv_harmonic g L x hx k
  have hhg := harmonic_pullback_equations g ψ q lam (hp.and hg₂)
    (hψa 3) (hqa 3) hψ0 hq0 hl hr hΔ he
  have hn : ∀ i j, ContDiffAt ℝ (order : WithTop ℕ∞) (fun x => h x i j) 0 :=
    frameMap_regular g 0 L _ 0 (by simpa [frameMap] using hg)
  have ha := KKM.WienerPolynomial.analyticAt_of_local_harmonic_Einstein h hI hn lam
    (hhg.mono fun _ h => h.1) (hhg.mono fun _ h => h.2.2.1) (hhg.mono fun _ h => h.2.2.2)
  have hψA : AnalyticAt ℝ ψ 0 := by
    have e : ψ = (L.symm : X → X) := funext fun x => by simp [ψ, frameInv]
    rw [e]
    exact L.symm.toContinuousLinearMap.analyticAt (0 : X)
  have hqψ : ContDiffAt ℝ 1 q (ψ 0) := by simpa only [hψ0] using hqa 1
  have hRec := EinsteinSmoothAssembly.pullback_inverse_smooth (g := g) (hψa 1) hqψ hl
  intro i j
  exact (pullback_analytic hψA (by simpa only [hψ0] using ha) i j).congr
    (hRec.mono fun x hx => congrFun (congrFun hx i) j)

set_option maxHeartbeats 3000000 in
/-- A smooth positive Einstein metric admits a smooth chart and inverse with
analytic metric coefficients near any marked point. -/
theorem exists_analytic_einstein_chart
    (g : X → Mat ι) (p : X) (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0) :
    ∃ q φ : X → X, q 0 = p ∧ φ p = 0 ∧
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x) ∧
      (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ φ x) ∧
      φ ∘ q =ᶠ[𝓝 0] id ∧ q ∘ φ =ᶠ[𝓝 p] id ∧
      ∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0 := by
  obtain ⟨L,hL⟩ := exists_frame g p hp.self_of_nhds
  let F := frameMap p L
  let G := pullback g F
  have hF0 : F 0 = p := by simp [F, frameMap]
  have hF : Tendsto F (𝓝 0) (𝓝 p) := by
    have h : Tendsto F (𝓝 0) (𝓝 (F 0)) :=
      ((frameMap_contDiff p L 1).continuous.continuousAt (x := (0 : X))).tendsto
    rwa [hF0] at h
  have hreg : ∀ᶠ x in 𝓝 0, (G x).PosDef ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x := by
    filter_upwards [hF.eventually (hp.and hg)] with x hx
    exact ⟨frameMap_posDef g p L x hx.1, frameMap_regular g p L ∞ x hx.2⟩
  have hE : ∀ᶠ x in 𝓝 0, einsteinDefect G lam x = 0 := by
    have h₂ (i j : ι) : ContDiffAt ℝ 2 (fun x => g x i j) (F 0) :=
      (hF0.symm ▸ hg.self_of_nhds i j).of_le (by decide)
    have hzero := frameMap_defect g p L 0 lam h₂ (by simpa [frameMap] using hp)
    filter_upwards [hzero, hF.eventually he] with x hx hz
    rw [hx]
    change einsteinDefect g lam (frameMap p L x) = 0 at hz
    ext i j
    simp [pullback, hz, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec]
  obtain ⟨U,hU,hoU,h0U⟩ := eventually_nhds_iff.mp hreg
  let m := order + 1
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨φ,q,hφ,hφ0,hq,hl,hr,hΔ⟩ :=
    KKM.FourierRegularity.exists_cm_harmonic_coordinates m hm G hoU h0U hL
      (fun x hx => (hU x hx).1)
      (fun i j x hx => ((hU x hx).2 i j).contDiffWithinAt)
  have hq0 : q 0 = 0 := by
    have hp₀ := hl.self_of_nhds
    simpa only [Function.comp_apply, hφ0, id_eq] using hp₀
  have h3 : (3 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast (show 3 ≤ m by dsimp [m]; omega)
  have hφ3 : ContDiffAt ℝ 3 φ 0 := hφ.contDiffAt.of_le h3
  have hq3 : ContDiffAt ℝ 3 q 0 := hq.of_le h3
  have hG2 : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) 0 :=
    fun i j => ((hU 0 h0U).2 i j).of_le (by decide)
  have hh := harmonic_pullback_equations G φ q lam
    (hreg.mono (fun _ e => ⟨e.1, fun i j => (e.2 i j).of_le (by decide)⟩))
    hφ3 hq3 hφ0 hq0 hl hr hΔ hE
  have hQuse : ContDiffAt ℝ ((order : WithTop ℕ∞) + 1) q 0 := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using hq
  have hn (i j : ι) : ContDiffAt ℝ (order : WithTop ℕ∞) (fun x => pullback G q x i j) 0 := by
    apply pullback_regular hQuse
    intro a b
    simpa only [hq0] using ((hU 0 h0U).2 a b).of_le
      (WithTop.coe_le_coe.mpr le_top : (order : WithTop ℕ∞) ≤ ∞)
  have ha := analyticAt_of_harmonic_Einstein (pullback G q) lam hn
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2.2.1) (hh.mono fun _ h => h.2.2.2)
  exact original_chart_from_analytic_germs g p L hp hg hq0 hφ0 hq3 (hφ3.of_le (by decide))
    hr hl (hh.mono fun _ h => h.1) ha

end KKM.HarmonicEinsteinCoordinates
