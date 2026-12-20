import EinsteinGermNormalization
import EinsteinFourOrdinaryHull

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinFourDensityOrdinary

open CoordinateMetricJet CoordinateRicci AnalyticDirectionalJets
open AnalyticGaussianChart (Physical)
open GaussianMetricPullback (Domain pullback)
open NonlinearRicciPullback (einsteinDefect)
open EinsteinFourJetCoordinates
open EinsteinFourHullDensity EinsteinFourOrdinaryHull
open EinsteinGermNormalization

/-- Local density at a fixed Einstein constant, starting in arbitrary
analytic coordinates. One normalized chart and one domain serve the
whole sequence. The minimizing comparison is relative to that domain. -/
theorem einstein_germ_approximation_ordinary_hulls
    (g : Domain → Mat Physical) (p : Domain) (κ : ℝ)
    (gp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) p)
    (ge : ∀ᶠ x in 𝓝 p, einsteinDefect g κ x = 0) :
    ∃ q ψ : Domain → Domain, q 0 = p ∧ ψ p = 0 ∧
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ ψ p ∧
      ψ ∘ q =ᶠ[𝓝 0] id ∧ q ∘ ψ =ᶠ[𝓝 p] id ∧
      pullback (pullback g q) ψ =ᶠ[𝓝 p] g ∧
      pullback g q 0 = 1 ∧ (∀ a i j, D a (fun x => pullback g q x i j) 0 = 0) ∧
      ∃ r > 0, ∃ G : ℕ → X → Mat I,
        let V := Metric.ball (0 : Domain) (r / 2)
        let O := changeLabels ⁻¹' V
        AnalyticOnNhd ℝ q V ∧ AnalyticOnNhd ℝ ψ (q '' V) ∧ IsOpen (q '' V) ∧
        EqOn (ψ ∘ q) id V ∧ EqOn (q ∘ ψ) id (q '' V) ∧
        (∀ x ∈ V, (pullback g q x).PosDef ∧
          (∀ i j, AnalyticAt ℝ (fun y => pullback g q y i j) x) ∧
          einsteinDefect (pullback g q) κ x = 0) ∧
        (∀ n, (∀ x ∈ O, (G n x).PosDef ∧
          (∀ i j, AnalyticAt ℝ (fun y => G n y i j) x) ∧
          einsteinDefect (G n) κ x = 0) ∧ HasOrdinaryNonclosedFiniteHulls (G n) O) ∧
        ∀ (w : List I) (i j : I),
          TendstoUniformlyOn (fun n => jet axis w (fun x => G n x i j))
            (jet axis w (fun x => inHullChart (pullback g q) x i j)) atTop
            (changeLabels ⁻¹' Metric.closedBall 0 (r / 2)) := by
  obtain ⟨q, ψ, hq0, hψ0, hq, hψ, hl, hr, hrec, hI, hp, ha, hD, he⟩ :=
    normalize_einstein_germ g p κ gp ga ge
  obtain ⟨T, hT, hTo, hpT⟩ := eventually_nhds_iff.mp (hr.and hψ.eventually_analyticAt)
  have hqT : ∀ᶠ x in 𝓝 (0 : Domain), q x ∈ T :=
    hq.continuousAt.tendsto.eventually (hq0.symm ▸ hTo.mem_nhds hpT)
  have ha' : ∀ᶠ x in 𝓝 (0 : Domain), ∀ i j, AnalyticAt ℝ (fun y => pullback g q y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  have hU : ∀ᶠ x in 𝓝 (0 : Domain), q x ∈ T ∧ AnalyticAt ℝ q x ∧
      (ψ ∘ q) x = id x ∧ (pullback g q x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => pullback g q y i j) x) ∧
      einsteinDefect (pullback g q) κ x = 0 :=
    hqT.and (hq.eventually_analyticAt.and (hl.and (hp.and (ha'.and he))))
  obtain ⟨r, hr', hsub, G, hG, hconv⟩ :=
    exists_normalized_einstein_approximation (pullback g q) κ hI hp ha hD he hU
  let V := Metric.ball (0 : Domain) (r / 2)
  have hv {x : Domain} (hx : x ∈ V) := hsub (Metric.ball_subset_closedBall hx)
  have hlV : EqOn (ψ ∘ q) id V := fun _ hx => (hv hx).2.2.1
  have hqVT : q '' V ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hv hx).1
  have hψT : AnalyticOnNhd ℝ ψ T := fun y hy => (hT y hy).2
  have hqV : q '' V = T ∩ ψ ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hleft : ψ (q x) = x := hlV hx
      exact ⟨(hv hx).1, show ψ (q x) ∈ V by rwa [hleft]⟩
    · rintro ⟨hyT, hyV⟩
      exact ⟨ψ y, hyV, (hT y hyT).1⟩
  have hqo : IsOpen (q '' V) := by
    rw [hqV]
    exact hψT.continuousOn.isOpen_inter_preimage hTo Metric.isOpen_ball
  have h0 : (0 : X) ∈ changeLabels ⁻¹' Metric.ball 0 (r / 2) := by
    change changeLabels (0 : X) ∈ Metric.ball 0 (r / 2)
    rw [map_zero]
    exact Metric.mem_ball_self (by positivity)
  refine ⟨q, ψ, hq0, hψ0, hq, hψ, hl, hr, hrec, hI, hD, r, hr', G,
    fun _ hx => (hv hx).2.1, hψT.mono hqVT, hqo, hlV,
    fun y hy => (hT y (hqVT hy)).1, fun _ hx => (hv hx).2.2.2, ?_, hconv⟩
  intro n
  obtain ⟨hreg, hId, hhull⟩ := hG n
  exact ⟨hreg, hasOrdinaryNonclosedFiniteHulls_of_hasNonclosedFiniteHulls hhull
    (fun i j => ((hreg 0 h0).2.1 i j).contDiffAt) hId⟩

end KKM.EinsteinFourDensityOrdinary
