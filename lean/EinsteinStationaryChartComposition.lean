import EinsteinIntrinsicPaper
import EinsteinStationaryAdaptedFrame
import EinsteinJacobiMetric
import HarmonicPullbackEquations

open Filter Set
open scoped Topology ContDiff Matrix

namespace KKM.EinsteinStationaryChartComposition

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussianMetricPullback
open EinsteinSmoothAssembly
open NonlinearRicciPullback (einsteinDefect einstein_defect_pullback_smooth
  inverse_jacobians_differentiable einsteinDefect_congr)
open HarmonicPullbackEquations (pullback_pos)

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

/-- Reparametrize an analytic Einstein chart by an analytic inverse pair,
retaining its smooth identification with the original metric. -/
theorem reparametrize
    {g : X → Mat I} {p : X} {κ : ℝ} {Q Ψ a b : X → X} {W : Set X}
    (hN : NormalizedReference g p κ Q Ψ) (hU : chartRegion Q Ψ W ∈ 𝓝 0)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hl : b ∘ a =ᶠ[𝓝 0] id) (hr : a ∘ b =ᶠ[𝓝 0] id)
    (hI : pullback (pullback g Q) a 0 = 1)
    (hD : ∀ i j k, D i (fun x => pullback (pullback g Q) a x j k) 0 = 0) :
    NormalizedReference g p κ (Q ∘ a) (b ∘ Ψ) ∧
      chartRegion (Q ∘ a) (b ∘ Ψ) W ∈ 𝓝 0 ∧
      pullback g (Q ∘ a) =ᶠ[𝓝 0] pullback (pullback g Q) a := by
  let A := pullback g Q
  let Q' := Q ∘ a
  let Ψ' := b ∘ Ψ
  have hQ' : Q' 0 = p := by simp [Q',ha0,hN.center]
  have hΨ' : Ψ' p = 0 := by simp [Ψ',hb0,hN.inverse_center]
  have hT : Tendsto a (𝓝 0) (𝓝 0) := by
    simpa only [ha0] using ha.continuousAt.tendsto
  have hQr : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ Q x :=
    (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU).mono fun x hx => hx.2.2.2.1
  have hΨr : ContDiffAt ℝ ∞ Ψ p := by
    rw [← hN.center]
    exact (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU).self_of_nhds.2.2.2.2
  have hΨt : Tendsto Ψ (𝓝 p) (𝓝 0) :=
    by simpa only [hN.inverse_center] using hΨr.continuousAt.tendsto
  have hleft : Ψ' ∘ Q' =ᶠ[𝓝 0] id := by
    filter_upwards [hl,hT.eventually hN.left_inv] with x hx hy
    change b (Ψ (Q (a x))) = x
    change Ψ (Q (a x)) = a x at hy
    rw [hy]
    exact hx
  have hright : Q' ∘ Ψ' =ᶠ[𝓝 p] id := by
    filter_upwards [hN.right_inv,hΨt.eventually hr] with y hy hz
    change Q (a (b (Ψ y))) = y
    change a (b (Ψ y)) = Ψ y at hz
    rw [hz]
    exact hy
  have hQn : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ Q' x := by
    filter_upwards [ha.eventually_analyticAt,hT.eventually hQr] with x hx hy
    exact hy.comp x hx.contDiffAt
  have hΨn : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ Ψ' (Q' x) := by
    filter_upwards [hT.eventually
      (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU),
      hT.eventually hb.eventually_analyticAt] with x hx hy
    have hcomp : Ψ (Q' x) = a x := hx.2.1.self_of_nhds
    change ContDiffAt ℝ ∞ (b ∘ Ψ) (Q' x)
    exact (by rw [hcomp]; exact hy.contDiffAt :
      ContDiffAt ℝ ∞ b (Ψ (Q' x))).comp _ hx.2.2.2.2
  have hregion : chartRegion Q' Ψ' W ∈ 𝓝 0 := by
    have hQt : Tendsto Q' (𝓝 0) (𝓝 p) := by
      simpa only [hQ'] using hQn.self_of_nhds.continuousAt.tendsto
    have hright' : ∀ᶠ x in 𝓝 0, Q' ∘ Ψ' =ᶠ[𝓝 (Q' x)] id :=
      hQt.eventually hright.eventually_nhds
    filter_upwards [hT.eventually (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU),
      hleft.eventually_nhds,hright',hQn,hΨn] with x hx hlx hrx hqx hψx
    exact ⟨hx.1,hlx,hrx,hqx,hψx⟩
  have hcomp : pullback g Q' =ᶠ[𝓝 0] pullback A a := by
    filter_upwards [ha.eventually_analyticAt,hT.eventually hQr] with x hx hy
    exact (pullback_comp_at g (hy.differentiableAt (by decide)) hx.differentiableAt).symm
  have hp : ∀ᶠ x in 𝓝 0, (A x).PosDef := hN.regular.mono fun _ h => h.1
  have ht : ∀ᶠ x in 𝓝 0, ∀ i j, AnalyticAt ℝ (fun y => A y i j) x :=
    hN.regular.mono fun _ h => h.2.1
  have hrA : ∀ᶠ x in 𝓝 0, einsteinDefect A κ x = 0 := hN.regular.mono fun _ h => h.2.2
  have hAp : ∀ᶠ x in 𝓝 0, (A x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => A y i j) x) := hp.and ht
  have hd := inverse_jacobians_differentiable
    (ha.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    (by rw [ha0]; exact hb.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    ha.continuousAt hl (by simpa only [ha0] using hr)
  have hcov := einstein_defect_pullback_smooth κ (ha.contDiffAt (n := 3))
    (by rw [ha0]; exact hb.contDiffAt (n := 1)) hl (by simpa only [ha0] using hr)
    (fun i j => by rw [ha0]; exact (ht.self_of_nhds i j).contDiffAt)
    (by simpa only [ha0] using hp)
  have hnew : ∀ᶠ x in 𝓝 0, (pullback A a x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => pullback A a y i j) x) ∧
      einsteinDefect (pullback A a) κ x = 0 := by
    filter_upwards [hT.eventually hAp,ha.eventually_analyticAt,hd,hcov,hT.eventually hrA]
      with x hx hax ⟨K,hK,_⟩ hcx hex
    refine ⟨pullback_pos hx.1 ?_,pullback_analytic hax hx.2,?_⟩
    · intro u v huv
      simpa only [← ContinuousLinearMap.comp_apply,hK,ContinuousLinearMap.id_apply] using
        congrArg K huv
    · rw [hcx]
      ext i j
      simp [pullback,metricPairing_eq_dotProduct,hex]
  have hrec : pullback (pullback g Q') Ψ' =ᶠ[𝓝 p] g := by
    have hψ := (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q' Ψ' W from hregion).self_of_nhds.2.2.2.2
    rw [hQ'] at hψ
    apply pullback_inverse_smooth (hψ.of_le (by decide))
      (by rw [hΨ']; exact hQn.self_of_nhds.of_le (by decide)) hright
  refine ⟨⟨hQ',hΨ',hleft,hright,hrec,hcomp.self_of_nhds.trans hI,?_,?_⟩,hregion,hcomp⟩
  · filter_upwards [hnew,hcomp,einsteinDefect_congr κ hcomp,hcomp.eventually_nhds]
      with x hx hmx hEx hmx'
    refine ⟨hmx.symm ▸ hx.1,fun i j => ?_,hEx.trans hx.2.2⟩
    exact (hx.2.1 i j).congr (hmx'.mono fun _ hy => (congrFun (congrFun hy i) j).symm)
  · intro i j k
    rw [(D_congr i (hcomp.mono fun _ hx => congrFun (congrFun hx j) k)).self_of_nhds]
    exact hD i j k

end KKM.EinsteinStationaryChartComposition

namespace KKM.EinsteinStationaryChartComposition

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussianMetricPullback
open EinsteinSmoothAssembly AnalyticDirectionalJets
open EinsteinJacobiMetric (metricChristoffel_zero)
open EinsteinStationaryAdaptedFrame (exists_pair_frame)

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

/-- A linear isometry of the normalized frame preserves the marked
metric and the vanishing first derivative. -/
theorem linear_preserves_normal_input {A : X → Mat I}
    (hpos : ∀ᶠ x in 𝓝 (0 : X), (A x).PosDef)
    (hreg : ∀ᶠ x in 𝓝 (0 : X), ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hI : A 0 = 1)
    (hD : ∀ i j k, D i (fun x => A x j k) 0 = 0)
    (L : X ≃L[ℝ] X) (hL : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b) :
    pullback A L 0 = 1 ∧ (∀ i j k, D i (fun x => pullback A L x j k) 0 = 0) := by
  constructor
  · ext i j
    have hf : fderiv ℝ (L : X → X) 0 = L.toContinuousLinearMap :=
      L.toContinuousLinearMap.fderiv
    change metricPairing A (L 0) ((fderiv ℝ (L : X → X) 0) (axis i))
      ((fderiv ℝ (L : X → X) 0) (axis j)) = (1 : Mat I) i j
    rw [map_zero,hf,metricPairing_eq_dotProduct,hI,Matrix.one_mulVec]
    change L (axis i) ⬝ᵥ L (axis j) = (1 : Mat I) i j
    rw [hL]
    simp [axis,Matrix.one_apply,Pi.single_apply,dotProduct,mul_ite,eq_comm]
  · obtain ⟨O,hO,ho,h0⟩ := eventually_nhds_iff.mp (hpos.and hreg)
    let m := coordinateMetricConnection A O ho (fun x hx => (hO x hx).1)
      (fun x hx i j => ((hO x hx).2 i j).differentiableAt)
    intro i j k
    have hconst (v : X) : d v (L : X → X) = fun _ => L v := by
      funext x
      exact congrFun (congrArg DFunLike.coe (L.toContinuousLinearMap.fderiv (x := x))) v
    have hΓ : m.Γ 0 = 0 := metricChristoffel_zero hD
    have hq : (L : X → X) 0 ∈ m.domain := by simpa only [map_zero] using h0
    have hder (v : X) : DifferentiableAt ℝ (d v (L : X → X)) 0 := by rw [hconst]; exact differentiableAt_const _
    have h := pairing_directional m hq L.toContinuousLinearMap.differentiableAt
      (hder (axis j)) (hder (axis k)) (axis i)
    change d (axis i) (fun x => m.g (L x) (d (axis j) (L : X → X) x)
      (d (axis k) (L : X → X) x)) 0 = 0
    rw [h]
    simp only [hconst,d,fderiv_const,map_zero,hΓ,ContinuousLinearMap.zero_apply,
      add_zero,zero_add]
    simp

/-- A normalized analytic chart can realize any prescribed orthonormal
ordered pair as two specified coordinate tangent vectors. -/
theorem adapted_reference
    {g : X → Mat I} {p : X} {κ : ℝ} {Q Ψ : X → X} {W : Set X}
    (hN : NormalizedReference g p κ Q Ψ) (hU : chartRegion Q Ψ W ∈ 𝓝 0)
    {v w : X} (hv : metricPairing g p v v = 1) (hw : metricPairing g p w w = 1)
    (hvw : metricPairing g p v w = 0) {i j : I} (hij : i ≠ j) :
    ∃ Q' Ψ' : X → X, NormalizedReference g p κ Q' Ψ' ∧
      chartRegion Q' Ψ' W ∈ 𝓝 0 ∧
      fderiv ℝ Ψ' p v = axis i ∧ fderiv ℝ Ψ' p w = axis j := by
  have h0 := (show ∀ᶠ x in 𝓝 0, x ∈ chartRegion Q Ψ W from hU).self_of_nhds
  have hQd := h0.2.2.2.1.differentiableAt (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hΨd : DifferentiableAt ℝ Ψ p := hN.center ▸
    h0.2.2.2.2.differentiableAt (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hpair (u z : X) := (normalized_pair g hN.center hN.inverse_center hQd hΨd
    hN.right_inv hN.value u z).1
  obtain ⟨L,hL,hLv,hLw⟩ := exists_pair_frame ((hpair v v).trans hv)
    ((hpair w w).trans hw) ((hpair v w).trans hvw) hij
  let a : X → X := L
  let b : X → X := L.symm
  have hl : b ∘ a =ᶠ[𝓝 0] id := Eventually.of_forall L.symm_apply_apply
  have hr : a ∘ b =ᶠ[𝓝 0] id := Eventually.of_forall L.apply_symm_apply
  obtain ⟨hI,hD⟩ := linear_preserves_normal_input (hN.regular.mono fun _ h => h.1)
    (hN.regular.mono fun _ h => h.2.1) hN.value hN.first L hL
  obtain ⟨hN',hU',_⟩ := reparametrize hN hU (a := a) (b := b) L.map_zero L.symm.map_zero
    (L.toContinuousLinearMap.analyticAt 0) (L.symm.toContinuousLinearMap.analyticAt 0)
    hl hr hI hD
  have hd : fderiv ℝ (b ∘ Ψ) p = L.symm.toContinuousLinearMap.comp (fderiv ℝ Ψ p) :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp p hΨd.hasFDerivAt).fderiv
  refine ⟨Q ∘ a,b ∘ Ψ,hN',hU',?_,?_⟩
  · rw [hd]
    exact (congrArg L.symm hLv.symm).trans (L.symm_apply_apply _)
  · rw [hd]
    exact (congrArg L.symm hLw.symm).trans (L.symm_apply_apply _)

end KKM.EinsteinStationaryChartComposition
