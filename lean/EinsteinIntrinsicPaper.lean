import EinsteinSmoothPaper
import EinsteinManifoldChart
import SmoothMetricConvergence
import RadialOriginalTransport
import EinsteinImageJet

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.EinsteinIntrinsicPaper

open CoordinateMetricJet CoordinateRicci GaussianMetricPullback ShortGeodesicChart
open AnalyticDirectionalJets EinsteinSmoothAssembly
open NonlinearRicciPullback (einsteinDefect)
open EinsteinPrescribedOneJet (HigherSpatial)
open EinsteinJetGeneralDimension (Axis)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)
open SmoothMetricConvergence (JetConv ball_convergence)
open EinsteinImageFamily

variable {J : Type} [Fintype J] [DecidableEq J]

open AnalyticCurvatureJets (pairing_pullback)

/-- The differential of the normalized chart sends the coordinate basis
    to an orthonormal basis for the original marked inner product. -/
theorem marked_frame {g : Coords J → Mat J} {p : Coords J} {lam : ℝ}
    {Q Ψ : Coords J → Coords J} {W : Set (Coords J)}
    (hN : NormalizedReference g p lam Q Ψ) (h0 : (0 : Coords J) ∈ chartRegion Q Ψ W) :
    ∃ b : Basis J ℝ (Coords J),
      (∀ i, b i = fderiv ℝ Q 0 (axis i)) ∧
      ∀ i j, metricPairing g p (b i) (b j) = (1 : Mat J) i j := by
  let L := fderiv ℝ Q 0
  let K := fderiv ℝ Ψ p
  have hdiffQ := h0.2.2.2.1.differentiableAt (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hdiffΨ := h0.2.2.2.2.differentiableAt (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hl : K.comp L = ContinuousLinearMap.id ℝ (Coords J) := by
    have hl' := (hdiffΨ.hasFDerivAt.comp 0 hdiffQ.hasFDerivAt).fderiv
    rw [hN.center] at hl'
    exact hl'.symm.trans (by simpa only [fderiv_id] using
      (hN.left_inv.fderiv (𝕜 := ℝ)).self_of_nhds)
  have hi : Function.Injective L := by
    intro u v hv
    simpa only [← ContinuousLinearMap.comp_apply, hl,ContinuousLinearMap.id_apply] using
      congrArg K hv
  have hs : Function.Surjective L := fun v =>
    ⟨K v,(OriginalImageChart.center_pair hN (Subset.rfl : chartRegion Q Ψ W ⊆ chartRegion Q Ψ W)
      h0 v v).2.1⟩
  let E := LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩
  let b : Basis J ℝ (Coords J) := (Pi.basisFun ℝ J).map E
  have hbi (i : J) : b i = fderiv ℝ Q 0 (axis i) := by
    change L ((Pi.basisFun ℝ J) i) = L (axis i)
    congr 1
    ext k
    simp [axis, Pi.basisFun_apply, Pi.single_apply]
  refine ⟨b,hbi,fun i j => ?_⟩
  rw [hbi,hbi,← hN.center,← pairing_pullback]
  simp [metricPairing_eq_dotProduct, hN.value, dotProduct, Matrix.mulVec, axis, Pi.single_apply, mul_ite]

/-- The compact convergence statement controls all entries and all
    derivatives up to any fixed order with one index threshold. -/
theorem finite_order_convergence {U : Set (Coords J)}
    {A : ℕ → Coords J → Mat J} {g : Coords J → Mat J}
    (h : ∀ i j, JetConv U (fun n x => A n x i j) (fun x => g x i j))
    (k : ℕ) {K : Set (Coords J)} (hK : IsCompact K) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (w : List J), w.length ≤ k → ∀ i j x, x ∈ K →
      dist (jet axis w (fun y => A n y i j) x) (jet axis w (fun y => g y i j) x) < ε := by
  have hh : ∀ᶠ n in atTop, ∀ (m : Fin (k+1)) (a : Fin m.val → J) (i j : J) x, x ∈ K →
      dist (jet axis (List.ofFn a) (fun y => A n y i j) x)
        (jet axis (List.ofFn a) (fun y => g y i j) x) < ε := by
    apply eventually_all.mpr
    intro m
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    simpa only [dist_comm] using Metric.tendstoUniformlyOn_iff.mp (h i j (List.ofFn a) K hK hKU) ε hε
  filter_upwards [hh] with n hn w hw i j x hx
  have H := hn ⟨w.length, Nat.lt_succ_of_le hw⟩ w.get i j x hx
  simpa only [List.ofFn_get] using H

open ManifoldLength NormalChartLength GaussLemma

set_option maxHeartbeats 3000000 in
/-- Transport the fixed-pair approximation metrics and convergence to
    the original chart image, retaining the normalized hulls. -/
theorem higher_approximation_on_image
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
    ∃ Q Ψ : Coords (Option (HigherSpatial κ)) → Coords (Option (HigherSpatial κ)),
      NormalizedReference g p lam Q Ψ ∧
      ∃ R > 0, closedBall 0 R ⊆ chartRegion Q Ψ W ∧
      ∃ A : ℕ → Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)),
        let U := ball (0 : Coords (Option (HigherSpatial κ))) R
        let V := Q '' U
        let G := fun n => pullback (A n) Ψ
        (∀ n, A n 0 = 1 ∧ G n p = g p ∧
          (∀ x ∈ U, (A n x).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun y => A n y i j) x) ∧
          (∀ y ∈ V, (G n y).PosDef ∧
            (∀ i j, ContDiffAt ℝ ∞ (fun z => G n z i j) y) ∧ einsteinDefect (G n) lam y = 0) ∧
          EqOn (pullback (G n) Q) (A n) U ∧
          HasOrdinaryNonclosedRadialHullsIn (A n) U
            (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)) ∧
        ∀ i j, JetConv V (fun n y => G n y i j) (fun y => g y i j) := by
  let W' := W ∩ {x | ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x}
  have hW' : W' ∈ 𝓝 p := (show ∀ᶠ x in 𝓝 p, x ∈ W from hW).and hg
  obtain ⟨q,ψ,a,b,hN,_,_,R,hR,hsub,A,hA,hcv⟩ :=
    higher_ordinary_approximation_of_smooth_einstein I g p lam hp hg he hv hw hvw hW'
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have hsub' : closedBall 0 R ⊆ chartRegion Q Ψ W := fun x hx =>
    ⟨(hsub hx).1.1, (hsub hx).2⟩
  have hb := ball_subset_closedBall.trans hsub'
  have h0 : (0 : Coords (Option (HigherSpatial κ))) ∈ ball 0 R := mem_ball_self hR
  have href (x : Coords (Option (HigherSpatial κ))) (hx : x ∈ ball 0 R) (i j : _) :
      ContDiffAt ℝ ∞ (fun y => pullback g Q y i j) x := by
    have hregion := hsub (ball_subset_closedBall hx)
    exact HarmonicPullbackEquations.pullback_regular (n := ∞)
      (by simpa using hregion.2.2.2.1) hregion.1.2 i j
  refine ⟨Q,Ψ,hN,R,hR,hsub',A,?_,?_⟩
  · intro n
    have hreg (x) (hx : x ∈ ball 0 R) := (hA n).2.1 x hx
    have hslice := slice_on_image (A := A n) isOpen_ball hb
      (fun x hx => (hreg x hx).1) (fun x hx => (hreg x hx).2.1) lam
      (fun x hx => (hreg x hx).2.2)
    exact ⟨(hA n).1, slice_center hN hb h0 (hA n).1,
      fun x hx => ⟨(hreg x hx).1,(hreg x hx).2.1⟩,
      hslice.1, hslice.2, (hA n).2.2⟩
  · exact ball_convergence R hsub' g A href
      (fun n x hx i j => ((hA n).2.1 x hx).2.1 i j |>.contDiffAt) hcv

open AnalyticGaussianChart (Physical MetricFamily)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball_finite)
open EinsteinPrescribedOneJet (Jet CompatibleJet curvatureOneJet curvatureOneJet_compatible
  variationCoordinates parameterDimension Parameters)

noncomputable def compatibleParameter {lam : ℝ} (J₀ : Jet)
    (h₀ : CompatibleJet lam J₀) (J : {J : Jet // CompatibleJet lam J}) : Parameters :=
  variationCoordinates ⟨J.val - J₀,J.prop.sub h₀⟩

/-- The parameter ball corresponds to a relatively open neighborhood of
    the reference inside the space of compatible curvature jets. -/
theorem compatible_jet_parameter_open {lam : ℝ} (J₀ : Jet) (h₀ : CompatibleJet lam J₀)
    {r : ℝ} (hr : 0 < r) :
    IsOpen ((compatibleParameter J₀ h₀) ⁻¹' ball 0 r) ∧
    (⟨J₀,h₀⟩ : {J : Jet // CompatibleJet lam J}) ∈ (compatibleParameter J₀ h₀) ⁻¹' ball 0 r := by
  have hc : Continuous (compatibleParameter J₀ h₀) :=
    variationCoordinates.continuous.comp
      ((continuous_subtype_val.sub continuous_const).subtype_mk (fun J => J.prop.sub h₀))
  refine ⟨isOpen_ball.preimage hc, ?_⟩
  change variationCoordinates ⟨J₀ - J₀, h₀.sub h₀⟩ ∈ ball 0 r
  have hzero : (⟨J₀ - J₀,h₀.sub h₀⟩ : EinsteinPrescribedOneJet.Variation) = 0 :=
    Subtype.ext (sub_self J₀)
  rw [hzero, map_zero]
  exact mem_ball_self hr

set_option maxHeartbeats 3000000 in
/-- Transport the four-dimensional family and pairwise convergence to
    the original chart image, retaining its normalized jet and hull witnesses. -/
theorem four_family_on_image
    (g : Domain → Mat Physical) (p : Domain) (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    {W : Set Domain} (hW : W ∈ 𝓝 p) :
    ∃ Q Ψ : Domain → Domain, ∃ hN : NormalizedReference g p lam Q Ψ,
      ∃ r > 0, ∃ R > 0, R ≤ r/2 ∧ closedBall 0 R ⊆ chartRegion Q Ψ W ∧
      ∃ A : MetricFamily parameterDimension,
        let U := ball (0 : Domain) R
        let V := Q '' U
        let G := fun θ => pullback (A ∘ atParameter θ) Ψ
        (∀ y ∈ ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => A z i j) y) ∧
        EqOn (G 0) g V ∧
        (∀ θ ∈ ball 0 r,
          (∀ x ∈ U, (A (atParameter θ x)).PosDef) ∧
          (∀ y ∈ V, (G θ y).PosDef ∧
            (∀ i j, ContDiffAt ℝ ∞ (fun z => G θ z i j) y) ∧ einsteinDefect (G θ) lam y = 0) ∧
          EqOn (pullback (G θ) Q) (A ∘ atParameter θ) U) ∧
        (∀ (J : Jet) (hJ : CompatibleJet lam J),
          let θ := variationCoordinates ⟨J - curvatureOneJet (pullback g Q),
            hJ.sub (curvatureOneJet_compatible lam hN.value
              (hN.regular.mono fun _ h => h.1)
              (fun i j => hN.regular.self_of_nhds.2.1 i j) hN.first
              (hN.regular.mono fun _ h => h.2.2))⟩
          θ ∈ ball 0 r → A (atParameter θ 0) = 1 ∧ G θ p = g p ∧
            curvatureOneJet (A ∘ atParameter θ) = J) ∧
        ∀ v w : Domain, metricPairing g p v v = 1 → metricPairing g p w w = 1 →
          metricPairing g p v w = 0 →
          ∃ θ : ℕ → Parameters, Tendsto θ atTop (𝓝 0) ∧
            (∀ n, θ n ∈ ball 0 r ∧ A (atParameter (θ n) 0) = 1 ∧ G (θ n) p = g p ∧
              HasOrdinaryNonclosedRadialHullsIn (A ∘ atParameter (θ n)) U
                (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)) ∧
            ∀ i j, JetConv V (fun n y => G (θ n) y i j) (fun y => g y i j) := by
  obtain ⟨q,ψ,a,b,hN,r,hr,R,hR,hRr,hsub,A,hreg,hEin,hcentral,hJet,hpair⟩ :=
    four_family_and_hulls_of_smooth_einstein g p lam hp hg he hW
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have hsmall : ball (0 : Domain) R ⊆ ball 0 r := ball_subset_ball (hRr.trans (by linarith))
  have hb := ball_subset_closedBall.trans hsub
  have h0 : (0 : Domain) ∈ ball 0 R := mem_ball_self hR
  have hpos θ (hθ : θ ∈ ball 0 r) x (hx : x ∈ ball 0 R) :=
    (hreg _ ((atParameter_mem_ball_finite hr).mpr ⟨hsmall hx,hθ⟩)).1
  have hana θ (hθ : θ ∈ ball 0 r) x (hx : x ∈ ball 0 R) (i j : Physical) :
      AnalyticAt ℝ (fun y => A (atParameter θ y) i j) x :=
    ((hreg _ ((atParameter_mem_ball_finite hr).mpr ⟨hsmall hx,hθ⟩)).2 i j).comp
      (atParameter_analytic θ x)
  have hcentral' : EqOn (A ∘ atParameter 0) (pullback g Q) (ball 0 R) :=
    hcentral.mono hsmall
  have href x (hx : x ∈ ball 0 R) (i j : Physical) :
      ContDiffAt ℝ ∞ (fun y => pullback g Q y i j) x := by
    have hE : (fun y => A (atParameter 0 y) i j) =ᶠ[𝓝 x]
        (fun y => pullback g Q y i j) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ ball 0 R from isOpen_ball.mem_nhds hx).mono
        (fun y hy => congrArg (fun B : Mat Physical => B i j) (hcentral' hy))
    exact (hana 0 (mem_ball_self hr) x hx i j).contDiffAt.congr_of_eventuallyEq hE.symm
  refine ⟨Q,Ψ,hN,r,hr,R,hR,hRr,hsub,A,fun y hy => (hreg y hy).2,
    central_slice_on_image hb hcentral',?_,?_,?_⟩
  · intro θ hθ
    have hs := slice_on_image (A := A ∘ atParameter θ) isOpen_ball hb
      (hpos θ hθ) (hana θ hθ) lam
      (fun x hx => hEin θ x ((atParameter_mem_ball_finite hr).mpr ⟨hsmall hx,hθ⟩))
    exact ⟨hpos θ hθ,hs.1,hs.2⟩
  · intro J hJ
    dsimp only
    intro ht
    obtain ⟨hC,hT⟩ := hJet J hJ ht
    exact ⟨hC,slice_center hN hb h0 hC,hT⟩
  · intro v w hv hw hvw
    obtain ⟨_,_,θ,hθ,hA,hcv⟩ := hpair v w hv hw hvw
    refine ⟨θ,hθ,fun n => ⟨(hA n).1,(hA n).2.1,slice_center hN hb h0 (hA n).2.1,
      (hA n).2.2⟩,?_⟩
    exact ball_convergence R hsub g (fun n => A ∘ atParameter (θ n)) href
      (fun n x hx i j => (hana (θ n) (hA n).1 x hx i j).contDiffAt) hcv

open EinsteinManifoldChart (neighborhood coordinate_atlas inclusion_closure neighborhood_compact_closure)
open EinsteinRadialHull (ec)
open EinsteinRepeatedAmbientHull (stage hull)
open ShortRadialTriangle (radialTriangle)
open ShortChordOrdinaryTransfer (shortInterp)
open HullInterpolation (shortHull)

section RadialManifold
variable {M : Type*} [TopologicalSpace M] [T2Space M]
local notation "X" => Coords J
local notation "E" => EuclideanSpace ℝ J

/-- The radial hull conclusions on the original comparison neighborhood,
    with actual affine geodesics and every minimizing stage. -/
def HasRadialManifoldHulls
    (e : PartialHomeomorph M X) (C : PartialHomeomorph X X)
    (A G : X → Mat J) (p v w : X)
    (hp : ∀ x ∈ C.target, (G x).PosDef)
    (hd : ∀ x ∈ C.target, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) : Prop :=
    let V := neighborhood e C.target
    ∃ B : MetricAtlas Unit E V, (B.chart ()).source = univ ∧
      (B.chart () : V → E) = (fun x : V => ec (e x.val)) ∧
      B.metric () = CurvedNormalChart.euclideanCoordinateConnectionIn G C.target C.open_target
        hp hd (ec (ι := J)).symm ∧
      ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel A)) 0,
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          let F := fun x => ec (C x)
          let S := radialTriangle g r (fderiv ℝ (C.symm : X → X) p v)
            (fderiv ℝ (C.symm : X → X) p w)
          let T := (B.chart ()).symm '' (F '' S)
          let H := hull B T
          (∀ k, (B.chart ()) '' stage B T k =
            F '' HullStageDescent.stage (shortInterp g) S k) ∧
          IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
          IsCompact (closure (Subtype.val '' H : Set M)) ∧
          (interior (closure (Subtype.val '' H : Set M))).Nonempty ∧
          ¬ IsClosed (Subtype.val '' H : Set M) ∧
          (∃ z ∈ closure H \ H, ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
            ∀ D : AffineChord B a b, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ z) ∧
          ∀ d ∈ ({-v, v, w} : Set X),
            ∃ D : AffineChord B ((B.chart ()).symm (ec p))
                ((B.chart ()).symm (F (g.endpoint (0,r • fderiv ℝ (C.symm : X → X) p d)))),
              HasDerivWithinAt ((B.chart ()) ∘ D.pos) (ec (r • d)) times 0

set_option maxHeartbeats 3000000 in
/-- Transfer a radial hull on the chosen normalization ball to the
    corresponding neighborhood of the original manifold. Length
    comparisons use the whole neighborhood of the approximating metric. -/
theorem radial_hulls_on_neighborhood
    (e : PartialHomeomorph M X) (C : PartialHomeomorph X X)
    (A G : X → Mat J) (p v w : X) (R : ℝ)
    (hR : 0 < R) (hs : C.source = ball 0 R) (hct : C 0 = p)
    (he : ContDiffOn ℝ 2 (C : X → X) C.source)
    (he' : ContDiffOn ℝ 2 (C.symm : X → X) C.target)
    (hsub : C.target ⊆ e.target)
    (hp : ∀ x ∈ C.target, (G x).PosDef)
    (hd : ∀ x ∈ C.target, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : G = pullback A C.symm)
    (hA : ∀ i j, ContDiffAt ℝ 3 (fun x => A x i j) 0)
    (hv : fderiv ℝ (C : X → X) 0 (fderiv ℝ (C.symm : X → X) p v) = v)
    (hw : fderiv ℝ (C : X → X) 0 (fderiv ℝ (C.symm : X → X) p w) = w)
    (hHull : HasOrdinaryNonclosedRadialHullsIn A (ball 0 R)
      (fderiv ℝ (C.symm : X → X) p v) (fderiv ℝ (C.symm : X → X) p w)) :
    HasRadialManifoldHulls e C A G p v w hp hd := by
  let V := neighborhood e C.target
  have hV : IsOpen V := e.isOpen_inter_preimage C.open_target
  have h0 : (0 : X) ∈ C.source := hs.symm ▸ mem_ball_self hR
  have hp₀ : p ∈ C.target := hct ▸ C.map_source h0
  obtain ⟨B,hB,heB,hm⟩ := coordinate_atlas e G C.open_target hsub ⟨p,hp₀⟩ hp hd
  obtain ⟨g,hg⟩ := RadialOriginalTransport.ordinary_radial_in_original_chart
    hHull C hs he he' hp hd hG hA
  refine ⟨B,hB,heB,hm,g,?_⟩
  filter_upwards [hg] with r hr
  dsimp only at hr ⊢
  let F := fun x => ec (C x)
  let S := radialTriangle g r (fderiv ℝ (C.symm : X → X) p v)
    (fderiv ℝ (C.symm : X → X) p w)
  let T := (B.chart ()).symm '' (F '' S)
  let H := hull B T
  have hstage : ∀ k, EinsteinRepeatedMinimizingHull.stage (B.metric ()) (F '' S) k =
      F '' HullStageDescent.stage (shortInterp g) S k := by
    rw [hm]
    exact hr.1
  have hc : IsCompact (closure (EinsteinRepeatedMinimizingHull.minimizingHull (B.metric ()) (F '' S))) := by
    rw [hm]
    exact hr.2.2.2.1
  have hclDom : closure (EinsteinRepeatedMinimizingHull.minimizingHull (B.metric ()) (F '' S)) ⊆
      (B.metric ()).domain := by
    rw [hm]
    exact hr.2.2.2.2.2.2.1
  have hS : F '' S ⊆ (B.chart ()).target := by
    rw [← B.domain ()]
    exact (fun x hx => hclDom (subset_closure (Set.mem_iUnion.mpr ⟨0,hx⟩)))
  obtain ⟨hst, _, _, hcmp, hInt, hnc, hnode⟩ :=
    GlobalChartOrdinaryHull.transport_hull hB (F '' S) hS hc (B.domain () ▸ hclDom)
      (by rw [hm]; exact hr.2.2.2.2.1)
      (by rw [hm]; exact hr.2.2.2.2.2.1)
      (by rw [hm]; exact hr.2.2.2.2.2.2.2.1)
  obtain ⟨_,hcomp',hint',hnc'⟩ := inclusion_closure hV hcmp
  refine ⟨fun k => (hst k).trans (hstage k),hcmp,hInt,hnc,hcomp',hint' hInt,hnc' hnc,
    hnode,?_⟩
  have hpB : ec p ∈ (B.chart ()).target := by
    rw [← B.domain (),hm]
    change ec.symm (ec p) ∈ C.target
    rwa [ec.symm_apply_apply]
  intro d hd₀
  let d' := fderiv ℝ (C.symm : X → X) p d
  have hdi : d' ∈ ({-(fderiv ℝ (C.symm : X → X) p v),
      fderiv ℝ (C.symm : X → X) p v, fderiv ℝ (C.symm : X → X) p w} : Set X) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hd₀
    rcases hd₀ with rfl | rfl | rfl <;> simp [d']
  have hvel : fderiv ℝ (C : X → X) 0 d' = d := by
    simp only [mem_insert_iff,mem_singleton_iff] at hd₀
    rcases hd₀ with rfl | rfl | rfl <;> simp [d', hv, hw]
  have hγ := hr.2.2.2.2.2.2.2.2 d' hdi
  have hγ' : ∃ γ : ChartCurve (B.metric ()).domain (ec (C 0)) (F (g.endpoint (0,r • d'))),
      γ.vel 0 = ec (fderiv ℝ (C : X → X) 0 (r • d')) ∧ IsAffine (B.metric ()) γ := by
    rw [hm]
    obtain ⟨γ,_,hv',hΓ⟩ := hγ
    exact ⟨γ,hv',hΓ⟩
  rw [hct] at hγ'
  obtain ⟨γ,hvel',hΓ⟩ := hγ'
  have hy : F (g.endpoint (0,r • d')) ∈ (B.chart ()).target := by
    rw [← B.domain (), ← γ.finish]
    exact γ.mem ⟨zero_le_one,le_rfl⟩
  let f := B.chart ()
  have hstart : f (f.symm (ec p)) = ec p := f.right_inv hpB
  have hfinish : f (f.symm (F (g.endpoint (0,r • d')))) = F (g.endpoint (0,r • d')) :=
    f.right_inv hy
  let γ' : ChartCurve (B.metric ()).domain (f (f.symm (ec p)))
      (f (f.symm (F (g.endpoint (0,r • d'))))) :=
    { pos := γ.pos, vel := γ.vel, start := γ.start.trans hstart.symm
      finish := γ.finish.trans hfinish.symm, mem := γ.mem, deriv := γ.deriv, vel_cont := γ.vel_cont }
  obtain ⟨D,_,hD⟩ := GlobalChartOrdinaryHull.affine_from_chart hB γ' hΓ
  have hvD : γ'.vel 0 = ec (r • d) := by
    change γ.vel 0 = _
    rw [hvel', map_smul, hvel]
  exact ⟨D,hvD ▸ hD⟩

set_option maxHeartbeats 3000000 in
/-- The fixed-pair approximation on the original manifold neighborhood,
    from a smooth Einstein metric in one of its original charts. -/
theorem higher_intrinsic_approximation
    {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (I : Option (HigherSpatial κ) ≃ Axis k)
    (e : PartialHomeomorph M (Coords (Option (HigherSpatial κ)))) (p : M) (hp : p ∈ e.source)
    (g : Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ))) (lam : ℝ)
    (hpos : ∀ᶠ x in 𝓝 (e p), (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 (e p), ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 (e p), einsteinDefect g lam x = 0)
    {v w : Coords (Option (HigherSpatial κ))}
    (hv : metricPairing g (e p) v v = 1) (hw : metricPairing g (e p) w w = 1)
    (hvw : metricPairing g (e p) v w = 0) :
    ∃ C : PartialHomeomorph (Coords (Option (HigherSpatial κ))) (Coords (Option (HigherSpatial κ))),
      C 0 = e p ∧
      (let V := neighborhood e C.target
       p ∈ V ∧ IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ e.source) ∧
      ∃ A : ℕ → Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)),
        let G := fun n => pullback (A n) C.symm
        (∀ n, G n (e p) = g (e p) ∧
          (∀ y ∈ C.target,
            (∀ i j, ContDiffAt ℝ ∞ (fun z => G n z i j) y) ∧ einsteinDefect (G n) lam y = 0) ∧
          ∃ (hP : ∀ x ∈ C.target, (G n x).PosDef)
            (hD : ∀ x ∈ C.target, ∀ i j, DifferentiableAt ℝ (fun y => G n y i j) x),
            HasRadialManifoldHulls e C (A n) (G n) (e p) v w hP hD) ∧
        ∀ i j, JetConv C.target (fun n y => G n y i j) (fun y => g y i j) := by
  obtain ⟨Q,Ψ,hN,R,hR,hsub,A,hA,hcv⟩ :=
    higher_approximation_on_image I g (e p) lam hpos hg he hv hw hvw
      (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨C,hS,hT,hQ,hΨ,hC,hC',hc,heT⟩ := OriginalImageChart.ball_chart_at_radius hsub
  have hout : closure C.target ⊆ e.target := hT.symm ▸ heT
  have hV := neighborhood_compact_closure e (hT.symm ▸ hc) hout
  have h0 : (0 : Coords (Option (HigherSpatial κ))) ∈ ball 0 R := mem_ball_self hR
  have hct : C 0 = e p := by change (C : _ → _) 0 = e p; rw [hQ, hN.center]
  have hv₀ : fderiv ℝ (C : _ → _) 0 (fderiv ℝ (C.symm : _ → _) (e p) v) = v := by
    rw [hQ,hΨ]
    exact (OriginalImageChart.center_pair hN (ball_subset_closedBall.trans hsub) h0 v v).2.1
  have hw₀ : fderiv ℝ (C : _ → _) 0 (fderiv ℝ (C.symm : _ → _) (e p) w) = w := by
    rw [hQ,hΨ]
    exact (OriginalImageChart.center_pair hN (ball_subset_closedBall.trans hsub) h0 w w).2.1
  have hpc : e p ∈ C.target := hct ▸ C.map_source (hS.symm ▸ h0)
  refine ⟨C,hct,⟨⟨hp,hpc⟩,
    e.isOpen_inter_preimage C.open_target,hV⟩,A,?_,?_⟩
  · intro n
    have hP : ∀ x ∈ C.target, (pullback (A n) C.symm x).PosDef := by
      rw [hT,hΨ]
      exact fun x hx => ((hA n).2.2.2.1 x hx).1
    have hS' : ∀ x ∈ C.target, (∀ i j, ContDiffAt ℝ ∞
        (fun y => pullback (A n) C.symm y i j) x) ∧
        einsteinDefect (pullback (A n) C.symm) lam x = 0 := by
      rw [hT,hΨ]
      exact fun x hx => ((hA n).2.2.2.1 x hx).2
    have hD (x) (hx : x ∈ C.target) (i j : _) := ((hS' x hx).1 i j).differentiableAt (by decide)
    refine ⟨by rw [hΨ]; exact (hA n).2.1,hS',hP,hD,?_⟩
    apply radial_hulls_on_neighborhood e C (A n) _ (e p) v w R hR hS hct
      (hC.of_le (by decide)) (hC'.of_le (by decide))
      (subset_closure.trans hout) hP hD rfl
      (fun i j => ((hA n).2.2.1 0 h0).2 i j |>.contDiffAt) hv₀ hw₀
    rw [hΨ]
    exact (hA n).2.2.2.2.2
  · rw [hT,hΨ]
    exact hcv

open EinsteinImageJet (jetAt marked_jet_of_pullback)
open EinsteinCurvatureJetTransport (curvatureOneJetOn_eqOn_ball)

set_option maxHeartbeats 4000000 in
/-- One jointly analytic family on one original manifold neighborhood
    realizes all nearby compatible curvature one-jets. Each prescribed
    original orthonormal pair has its own sequence of radial hull examples. -/
theorem four_intrinsic_realization
    (e : PartialHomeomorph M Domain) (p : M) (hp : p ∈ e.source)
    (g : Domain → Mat Physical) (lam : ℝ)
    (hpos : ∀ᶠ x in 𝓝 (e p), (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 (e p), ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 (e p), einsteinDefect g lam x = 0) :
    ∃ C : PartialHomeomorph Domain Domain, C 0 = e p ∧ (0 : Domain) ∈ C.source ∧
      ContDiffOn ℝ ∞ (C : Domain → Domain) C.source ∧
      ContDiffOn ℝ ∞ (C.symm : Domain → Domain) C.target ∧
      closure C.target ⊆ e.target ∧
      (let V := neighborhood e C.target
       p ∈ V ∧ IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ e.source) ∧
      ∃ b : Basis Physical ℝ Domain,
        (∀ i, b i = fderiv ℝ (C : Domain → Domain) 0 (axis i)) ∧
        (∀ i j, metricPairing g (e p) (b i) (b j) = (1 : Mat Physical) i j) ∧
      ∃ r > 0, C.source ⊆ ball 0 r ∧ ∃ A : MetricFamily parameterDimension,
        let G := fun θ => pullback (A ∘ atParameter θ) C.symm
        (∀ y ∈ ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => A z i j) y) ∧
        EqOn (G 0) g C.target ∧
        (∀ θ ∈ ball 0 r,
          (∀ y ∈ C.target, (G θ y).PosDef ∧
            (∀ i j, ContDiffAt ℝ ∞ (fun z => G θ z i j) y) ∧
            einsteinDefect (G θ) lam y = 0) ∧
          EqOn (pullback (G θ) C) (A ∘ atParameter θ) C.source) ∧
        (∃ (hP : ∀ x ∈ C.target, (g x).PosDef)
          (hS : ∀ x ∈ C.target, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
          (hJ₀ : CompatibleJet lam (jetAt g C.open_target hP hS (e p) b)),
          let J₀ := jetAt g C.open_target hP hS (e p) b
          IsOpen (compatibleParameter J₀ hJ₀ ⁻¹' ball 0 r) ∧
          (⟨J₀,hJ₀⟩ : {J : Jet // CompatibleJet lam J}) ∈ compatibleParameter J₀ hJ₀ ⁻¹' ball 0 r ∧
          ∀ J : {J : Jet // CompatibleJet lam J},
            let θ := compatibleParameter J₀ hJ₀ J
            θ ∈ ball 0 r → G θ (e p) = g (e p) ∧
            ∃ (hpθ : ∀ x ∈ C.target, (G θ x).PosDef)
              (hsθ : ∀ x ∈ C.target, ∀ i j, ContDiffAt ℝ ∞ (fun y => G θ y i j) x),
              jetAt (G θ) C.open_target hpθ hsθ (e p) b = J.val) ∧
        ∀ v w : Domain, metricPairing g (e p) v v = 1 → metricPairing g (e p) w w = 1 →
          metricPairing g (e p) v w = 0 →
          ∃ θ : ℕ → Parameters, Tendsto θ atTop (𝓝 0) ∧
            (∀ n, θ n ∈ ball 0 r ∧ G (θ n) (e p) = g (e p) ∧
              ∃ (hP : ∀ x ∈ C.target, (G (θ n) x).PosDef)
                (hD : ∀ x ∈ C.target, ∀ i j, DifferentiableAt ℝ (fun y => G (θ n) y i j) x),
                HasRadialManifoldHulls e C (A ∘ atParameter (θ n)) (G (θ n)) (e p) v w hP hD) ∧
            ∀ i j, JetConv C.target (fun n y => G (θ n) y i j) (fun y => g y i j) := by
  obtain ⟨Q,Ψ,hN,r,hr,R,hR,hRr,hsub,A,hreg,hcentral,hFam,hJet,hPairs⟩ :=
    four_family_on_image g (e p) lam hpos hg he (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨C,hS,hT,hQ,hΨ,hC,hC',hc,heT⟩ := OriginalImageChart.ball_chart_at_radius hsub
  have hout : closure C.target ⊆ e.target := hT.symm ▸ heT
  have hV := neighborhood_compact_closure e (hT.symm ▸ hc) hout
  have h0 : (0 : Domain) ∈ ball 0 R := mem_ball_self hR
  have hct : C 0 = e p := by change (C : Domain → Domain) 0 = e p; rw [hQ,hN.center]
  have hpc : e p ∈ C.target := hct ▸ C.map_source (hS.symm ▸ h0)
  have hbU := ball_subset_closedBall.trans hsub
  obtain ⟨b,hb,hbortho⟩ := marked_frame hN (hbU h0)
  let G := fun θ => pullback (A ∘ atParameter θ) C.symm
  have hsmall : ball (0 : Domain) R ⊆ ball 0 r := ball_subset_ball (hRr.trans (by linarith))
  have hAna θ (hθ : θ ∈ ball 0 r) x (hx : x ∈ ball 0 R) (i j : Physical) :
      AnalyticAt ℝ (fun y => A (atParameter θ y) i j) x :=
    (hreg _ ((atParameter_mem_ball_finite hr).mpr ⟨hsmall hx,hθ⟩) i j).comp
      (atParameter_analytic θ x)
  have hregG θ (hθ : θ ∈ ball 0 r) x (hx : x ∈ C.target) :
      (G θ x).PosDef ∧ (∀ i j, ContDiffAt ℝ ∞ (fun y => G θ y i j) x) ∧
      einsteinDefect (G θ) lam x = 0 := by
    change _ ∧ _ ∧ einsteinDefect (pullback (A ∘ atParameter θ) C.symm) lam x = 0
    simpa only [G, hΨ] using (hFam θ hθ).2.1 x (hT ▸ hx)
  have hback θ (hθ : θ ∈ ball 0 r) : EqOn (pullback (G θ) Q) (A ∘ atParameter θ) (ball 0 R) := by
    simpa only [G,hΨ] using (hFam θ hθ).2.2
  have hcent : EqOn (G 0) g C.target := by
    rw [hT]
    simpa only [G,hΨ] using hcentral
  have hpRef (x) (hx : x ∈ C.target) : (g x).PosDef :=
    hcent hx ▸ (hregG 0 (mem_ball_self hr) x hx).1
  have hsRef x (hx : x ∈ C.target) (i j : Physical) :
      ContDiffAt ℝ ∞ (fun y => g y i j) x := by
    have hh : (fun y => g y i j) =ᶠ[𝓝 x] fun y => G 0 y i j :=
      (show ∀ᶠ y in 𝓝 x, y ∈ C.target from C.open_target.mem_nhds hx).mono
        (fun y hy => congrArg (fun Z : Mat Physical => Z i j) (hcent hy).symm)
    exact ((hregG 0 (mem_ball_self hr) x hx).2.1 i j).congr_of_eventuallyEq hh
  have hEq : EqOn (pullback g Q) (A ∘ atParameter 0) (ball 0 R) := by
    intro x hx
    have hE := hcent (hT.symm ▸ mem_image_of_mem Q hx)
    ext i j
    rw [← congrArg (fun B : Mat Physical => B i j) (hback 0 (mem_ball_self hr) hx)]
    simp only [pullback, metricPairing_eq_dotProduct, hE]
  have hJetRead θ (hθ : θ ∈ ball 0 r) :
      jetAt (G θ) C.open_target (fun x hx => (hregG θ hθ x hx).1)
        (fun x hx => (hregG θ hθ x hx).2.1) (e p) b =
        curvatureOneJet (A ∘ atParameter θ) := by
    rw [← hN.center]
    exact marked_jet_of_pullback (G θ) (A ∘ atParameter θ) isOpen_ball h0 hbU
      (hT ▸ C.open_target)
      (fun x hx => (hregG θ hθ x (hT.symm ▸ hx)).1)
      (fun x hx => (hregG θ hθ x (hT.symm ▸ hx)).2.1)
      ((hFam θ hθ).1) (fun x hx i j => (hAna θ hθ x hx i j).contDiffAt)
      (hback θ hθ) b hb
  have hBase : jetAt g C.open_target hpRef hsRef (e p) b = curvatureOneJet (pullback g Q) := by
    rw [← hN.center]
    have hh : curvatureOneJet (pullback g Q) = curvatureOneJet (A ∘ atParameter 0) :=
      curvatureOneJetOn_eqOn_ball hR hEq
    rw [hh]
    exact marked_jet_of_pullback g (A ∘ atParameter 0) isOpen_ball h0 hbU
      (hT ▸ C.open_target) (fun x hx => hpRef x (hT.symm ▸ hx))
      (fun x hx => hsRef x (hT.symm ▸ hx)) (hFam 0 (mem_ball_self hr)).1
      (fun x hx i j => (hAna 0 (mem_ball_self hr) x hx i j).contDiffAt) hEq b hb
  have hCompat := curvatureOneJet_compatible lam hN.value
    (hN.regular.mono fun _ h => h.1) (fun i j => hN.regular.self_of_nhds.2.1 i j)
    hN.first (hN.regular.mono fun _ h => h.2.2)
  have hCompat' := hBase.symm ▸ hCompat
  refine ⟨C,hct,hS.symm ▸ h0,hC,hC',hout,
    ⟨⟨hp,hpc⟩,e.isOpen_inter_preimage C.open_target,hV⟩,b,
    (by rw [hQ]; exact hb),hbortho,r,hr,hS.symm ▸ hsmall,A,hreg,hcent,?_,?_,?_⟩
  · intro θ hθ
    refine ⟨hregG θ hθ,?_⟩
    rw [hQ,hS]
    exact hback θ hθ
  · refine ⟨hpRef,hsRef,hCompat',(compatible_jet_parameter_open _ _ hr).1,
      (compatible_jet_parameter_open _ _ hr).2,?_⟩
    intro J
    dsimp only
    let θ := compatibleParameter (jetAt g C.open_target hpRef hsRef (e p) b) hCompat' J
    change θ ∈ ball 0 r → _
    intro ht
    have hθ : θ = compatibleParameter (curvatureOneJet (pullback g Q)) hCompat J := by
      unfold θ compatibleParameter
      apply congrArg variationCoordinates
      exact Subtype.ext (congrArg (fun K : Jet => J.val - K) hBase)
    have ht' : compatibleParameter (curvatureOneJet (pullback g Q)) hCompat J ∈ ball 0 r := hθ ▸ ht
    obtain ⟨_,hcenter,hreal⟩ := hJet J.val J.prop ht'
    refine ⟨?_, fun x hx => (hregG θ ht x hx).1, fun x hx => (hregG θ ht x hx).2.1,?_⟩
    · change G θ (e p) = g (e p)
      rw [hθ]
      simpa only [G,hΨ,compatibleParameter] using hcenter
    · rw [hJetRead θ ht,hθ]
      exact hreal
  · intro v w hv hw hvw
    obtain ⟨θ,hθ,hA,hconv⟩ := hPairs v w hv hw hvw
    refine ⟨θ,hθ,?_,?_⟩
    · intro n
      have hP (x) (hx : x ∈ C.target) := (hregG (θ n) (hA n).1 x hx).1
      have hD x (hx : x ∈ C.target) (i j : Physical) :=
        ((hregG (θ n) (hA n).1 x hx).2.1 i j).differentiableAt (by decide)
      have hv₀ : fderiv ℝ (C : Domain → Domain) 0 (fderiv ℝ (C.symm : Domain → Domain) (e p) v) = v := by
        rw [hQ,hΨ]
        exact (OriginalImageChart.center_pair hN hbU h0 v v).2.1
      have hw₀ : fderiv ℝ (C : Domain → Domain) 0 (fderiv ℝ (C.symm : Domain → Domain) (e p) w) = w := by
        rw [hQ,hΨ]
        exact (OriginalImageChart.center_pair hN hbU h0 w w).2.1
      refine ⟨(hA n).1,by simpa only [G,hΨ] using (hA n).2.2.1,hP,hD,?_⟩
      apply radial_hulls_on_neighborhood e C (A ∘ atParameter (θ n)) _ (e p) v w R hR hS hct
        (hC.of_le (by decide)) (hC'.of_le (by decide)) (subset_closure.trans hout) hP hD rfl
        (fun i j => (hAna (θ n) (hA n).1 0 h0 i j).contDiffAt) hv₀ hw₀
      rw [hΨ]
      exact (hA n).2.2.2
    · rw [hT,hΨ]
      exact hconv

end RadialManifold

end KKM.EinsteinIntrinsicPaper
