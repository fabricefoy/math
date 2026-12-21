import EinsteinStationaryOrdinaryApproximation
import EinsteinImageJet
import EinsteinIntrinsicPaper
import StationaryDerivativeBasis

open Filter Set Metric
open scoped Topology ContDiff

namespace KKM.EinsteinStationaryIntrinsic

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussianMetricPullback
open EinsteinFourJetCoordinates
open EinsteinFourJetRealization (metricFourJet)
open EinsteinStationaryOrdinaryApproximation (markedWeyl stationary_ordinary_approximation_in_frame)
open EinsteinCurvatureJetTransport (lowerR loweredCov)
open EinsteinWeylFrameDerivative (covariantRiemann)
open EinsteinIntrinsicPaper (HasRadialManifoldHulls radial_hulls_on_neighborhood)
open EinsteinManifoldChart (neighborhood neighborhood_compact_closure)
open AnalyticGaussianChart (Physical)
open NonlinearRicciPullback (einsteinDefect)
open EinsteinSmoothAssembly (NormalizedReference chartRegion)
open SmoothMetricConvergence (JetConv)

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The original metric is stationary with nonzero Weyl at the marked
point. The Weyl components are read in the displayed orthonormal basis. -/
def StationaryCurvature (G : X → Mat I) {U : Set X} (ho : IsOpen U)
    (hP : ∀ x ∈ U, (G x).PosDef)
    (hD : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (p : X) (b : Basis I ℝ X) (κ : ℝ) : Prop :=
  let m := coordinateMetricConnection G U ho hP hD
  (∀ j a b' d : X, covariantRiemann m.Γ p j a b' d = 0) ∧
    (fun a b' c d => lowerR m p (b a) (b b') (b c) (b d) -
      κ / 3 * ((1 : Mat I) a c * (1 : Mat I) b' d - (1 : Mat I) a d * (1 : Mat I) b' c)) ≠ 0

private theorem stationaryCurvature_congr {G G' : X → Mat I} {U V : Set X}
    (hG : G = G') (hU : U = V) {ho : IsOpen U} {ho' : IsOpen V}
    {hP : ∀ x ∈ U, (G x).PosDef} {hP' : ∀ x ∈ V, (G' x).PosDef}
    {hD : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x}
    {hD' : ∀ x ∈ V, ∀ i j, DifferentiableAt ℝ (fun y => G' y i j) x}
    (p : X) (b : Basis I ℝ X) (κ : ℝ) :
    StationaryCurvature G ho hP hD p b κ ↔ StationaryCurvature G' ho' hP' hD' p b κ := by
  subst G'
  subst V
  rfl

/-- Stationary approximation on one relatively compact manifold
neighborhood, with the original tangent pair as the marked generators. -/
def IntrinsicApproximation (e : PartialHomeomorph M X) (p : M)
    (g : X → Mat I) (κ : ℝ) (v w : X) : Prop :=
    ∃ C : PartialHomeomorph X X, C 0 = e p ∧
      (let V := neighborhood e C.target
       p ∈ V ∧ IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ e.source) ∧
      ∃ b : Basis I ℝ X, b 2 = v ∧ b 3 = w ∧
        (∀ i j, metricPairing g (e p) (b i) (b j) = (1 : Mat I) i j) ∧
      ∃ A : ℕ → X → Mat I, let G := fun n => pullback (A n) C.symm
        (∀ n, G n (e p) = g (e p) ∧
          (∀ y ∈ C.target,
            (∀ i j, ContDiffAt ℝ ∞ (fun z => G n z i j) y) ∧ einsteinDefect (G n) κ y = 0) ∧
          ∃ (hP : ∀ x ∈ C.target, (G n x).PosDef)
            (hD : ∀ x ∈ C.target, ∀ i j, DifferentiableAt ℝ (fun y => G n y i j) x),
            StationaryCurvature (G n) C.open_target hP hD (e p) b κ ∧
            HasRadialManifoldHulls e C (A n) (G n) (e p) v w hP hD) ∧
        ∀ i j, JetConv C.target (fun n y => G n y i j) (fun y => g y i j)

set_option maxHeartbeats 4500000 in
/-- Stationary Einstein approximation and the original minimizing stages
on one manifold neighborhood, given the adapted stationary chart. -/
theorem stationary_intrinsic_in_chart (e : PartialHomeomorph M X) (p : M)
    (hp : p ∈ e.source) (g : X → Mat I) (κ : ℝ) (v w : X)
    {Q Ψ : X → X} (hN : NormalizedReference g (e p) κ Q Ψ)
    (hU : chartRegion Q Ψ e.target ∈ 𝓝 (0 : X))
    (hv : fderiv ℝ Ψ (e p) v = axis 2) (hw : fderiv ℝ Ψ (e p) w = axis 3)
    (H : Domain → Mat Physical) (hH : inHullChart H = pullback g Q)
    (HI : H 0 = 1) (Hp : ∀ᶠ x in 𝓝 0, (H x).PosDef)
    (Ha : ∀ i j, AnalyticAt ℝ (fun x => H x i j) 0)
    (HD : ∀ i j k, D i (fun x => H x j k) 0 = 0)
    (HE : ∀ᶠ x in 𝓝 0, einsteinDefect H κ x = 0)
    (HC : (metricFourJet H Hp Ha).2.1 = 0)
    (HW : markedWeyl (inHullChart H) κ ≠ 0) :
    IntrinsicApproximation e p g κ v w := by
  unfold IntrinsicApproximation
  let U := chartRegion Q Ψ e.target ∩
    {x | ∀ i j, AnalyticAt ℝ (fun y => pullback g Q y i j) x}
  have hU' : U ∈ 𝓝 (0 : X) := inter_mem hU (hN.regular.mono fun _ h => h.2.1)
  obtain ⟨R,hR,hsub₀,A,hA,hcv⟩ :=
    stationary_ordinary_approximation_in_frame H κ HI Hp Ha HD HE HC HW hU'
  have hsub : closedBall 0 R ⊆ chartRegion Q Ψ e.target := fun x hx => (hsub₀ hx).1
  obtain ⟨C,hS,hT,hQ,hΨ,hC,hC',hc,heT⟩ := OriginalImageChart.ball_chart_at_radius hsub
  have hout : closure C.target ⊆ e.target := hT.symm ▸ heT
  have hV := neighborhood_compact_closure e (hT.symm ▸ hc) hout
  have h0 : (0 : X) ∈ ball 0 R := mem_ball_self hR
  have hct : C 0 = e p := by change (C : X → X) 0 = e p; rw [hQ,hN.center]
  have hpc : e p ∈ C.target := hct ▸ C.map_source (hS.symm ▸ h0)
  have hsub' := (ball_subset_closedBall : ball (0 : X) R ⊆ closedBall 0 R).trans hsub
  have hv₀ : fderiv ℝ Q 0 (fderiv ℝ Ψ (e p) v) = v :=
    (OriginalImageChart.center_pair hN hsub' h0 v v).2.1
  have hw₀ : fderiv ℝ Q 0 (fderiv ℝ Ψ (e p) w) = w :=
    (OriginalImageChart.center_pair hN hsub' h0 w w).2.1
  obtain ⟨b,hb,hbmetric⟩ := EinsteinIntrinsicPaper.marked_frame hN (hsub' h0)
  have hbv : b 2 = v := by rw [hb,← hv,hv₀]
  have hbw : b 3 = w := by rw [hb,← hw,hw₀]
  have hOpen : IsOpen (Q '' ball (0 : X) R) := hT ▸ C.open_target
  have hg (x : X) (hx : x ∈ ball 0 R) i j :
      ContDiffAt ℝ ∞ (fun y => pullback g Q y i j) x :=
    ((hsub₀ (ball_subset_closedBall hx)).2 i j).contDiffAt
  have hcv' := hcv
  rw [hH] at hcv'
  refine ⟨C,hct,⟨⟨hp,hpc⟩,e.isOpen_inter_preimage C.open_target,hV⟩,b,hbv,hbw,
    hbmetric,A,?_,?_⟩
  · intro n
    obtain ⟨hAI,hreg,hstat,hweyl,hHull⟩ := hA n
    have hPos (x : X) (hx : x ∈ ball 0 R) := (hreg x hx).1
    have hAna (x : X) (hx : x ∈ ball 0 R) := (hreg x hx).2.1
    have hE (x : X) (hx : x ∈ ball 0 R) := (hreg x hx).2.2
    obtain ⟨hImg,hThis⟩ := EinsteinImageFamily.slice_on_image isOpen_ball hsub' hPos hAna κ hE
    have hP : ∀ x ∈ C.target, (pullback (A n) C.symm x).PosDef := by
      rw [hT,hΨ]
      exact fun x hx => (hImg x hx).1
    have hS' : ∀ x ∈ C.target, (∀ i j, ContDiffAt ℝ ∞
        (fun y => pullback (A n) C.symm y i j) x) ∧
        einsteinDefect (pullback (A n) C.symm) κ x = 0 := by
      rw [hT,hΨ]
      exact fun x hx => (hImg x hx).2
    have hD (x) (hx : x ∈ C.target) (i j : I) := ((hS' x hx).1 i j).differentiableAt (by decide)
    refine ⟨by rw [hΨ]; exact EinsteinImageFamily.slice_center hN hsub' h0 hAI,
      hS',hP,hD,?_,?_⟩
    · apply (stationaryCurvature_congr (congrArg (pullback (A n)) hΨ) hT (e p) b κ).mpr
      let G := pullback (A n) Ψ
      have hjet := EinsteinImageJet.image_jet_in_frame G (A n)
        isOpen_ball h0 hsub' hOpen (fun x hx => (hImg x hx).1)
        (fun x hx => (hImg x hx).2.1) hPos
        (fun x hx i j => (hAna x hx i j).contDiffAt) hThis
      unfold StationaryCurvature
      rw [← hN.center]
      refine ⟨?_,?_⟩
      · apply StationaryDerivativeBasis.covariant_zero_of_basis _ _ b
        · exact fun z hz => CoordinateWeylJoin.metricPairing_positive
            ((hImg (Q 0) (mem_image_of_mem Q h0)).1) hz
        · intro j a b c d
          simpa only [hb] using (hjet.2.1 j a b c d).trans (hstat j a b c d)
      · intro bad
        apply hweyl
        funext a b c d
        have bad' := congrFun (congrFun (congrFun (congrFun bad a) b) c) d
        simp only [Pi.zero_apply,hb] at bad'
        have ht := hjet.1 a b c d
        dsimp only [G] at ht
        rw [ht] at bad'
        exact bad'
    · apply radial_hulls_on_neighborhood e C (A n) _ (e p) v w R hR hS hct
        (hC.of_le (by decide)) (hC'.of_le (by decide))
        (subset_closure.trans hout) hP hD rfl
        (fun i j => (hAna 0 h0 i j).contDiffAt)
      · rwa [hQ,hΨ]
      · rwa [hQ,hΨ]
      · simpa only [hΨ,hv,hw] using hHull
  · rw [hT,hΨ]
    exact SmoothMetricConvergence.ball_convergence R hsub g A hg
      (fun n x hx i j => ((hA n).2.1 x hx).2.1 i j |>.contDiffAt) hcv'

end KKM.EinsteinStationaryIntrinsic
