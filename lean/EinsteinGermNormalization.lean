import EinsteinRadialHull
import NonlinearRicciPullback
import MetricOrthonormalFrame

/-! A quadratic analytic coordinate change normalizes a positive metric germ.
The Einstein equation is preserved by the checked coordinate covariance. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinGermNormalization

open CoordinateMetricJet CoordinateRicci CoordinateWeylJoin ShortGeodesicChart
open GaussianMetricPullback AnalyticDirectionalJets
open EinsteinRadialHull (ec dot_ec)
open NonlinearRicciPullback (einsteinDefect einstein_defect_pullback)

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "X" => Coords I

omit [DecidableEq I] in
private theorem linear_frame {g : X → Mat I} {p : X} (hp : (g p).PosDef) :
    ∃ L : X ≃L[ℝ] X, ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w := by
  let e₀ := ec (ι := I)
  let B := (metricPairing g p).bilinearComp e₀.symm.toContinuousLinearMap
    e₀.symm.toContinuousLinearMap
  obtain ⟨e, he⟩ := CurvedNormalChart.exists_metric_frame B
    (fun v w => metricPairing_symmetric hp (e₀.symm v) (e₀.symm w))
    (fun v hv => metricPairing_positive hp (fun h => hv (e₀.symm.injective (h.trans (map_zero _).symm))))
  exact ⟨(e₀.trans e).trans e₀.symm, fun v w => (he (e₀ v) (e₀ w)).trans (dot_ec v w).symm⟩

private noncomputable def quadraticChart (p : X) (L : X ≃L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] X)
    (x : X) : X := p + L x - (1 / 2 : ℝ) • B x x

omit [DecidableEq I] in
private theorem quadraticChart_analytic (p : X) (L : X ≃L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] X)
    (x : X) : AnalyticAt ℝ (quadraticChart p L B) x := by
  have hdiag : AnalyticAt ℝ (fun y : X => (y, y)) x := analyticAt_id.prod analyticAt_id
  have hquad : AnalyticAt ℝ (fun y => B y y) x :=
    (B.analyticAt_bilinear ((fun y : X => (y, y)) x)).comp (f := fun y : X => (y, y)) hdiag
  exact (analyticAt_const.add (L.toContinuousLinearMap.analyticAt x)).sub
    ((analyticAt_const (v := (1 / 2 : ℝ))).smul hquad)

omit [DecidableEq I] in
private theorem quadraticChart_fderiv (p : X) (L : X ≃L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] X)
    (hs : ∀ v w, B v w = B w v) (x : X) :
    fderiv ℝ (quadraticChart p L B) x = L.toContinuousLinearMap - B x := by
  have h := ((hasFDerivAt_const p x).add L.toContinuousLinearMap.hasFDerivAt).sub
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (1 / 2 : ℝ))
  have hder : fderiv ℝ (quadraticChart p L B) x = _ := h.fderiv
  rw [hder]
  ext1 v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.zero_apply, zero_add, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, id_eq, ContinuousLinearMap.smulRight_apply, one_smul]
  rw [hs v x]
  module

/-- Choose analytic inverse germs taking the origin to the given point,
orthonormalizing the metric there and killing its first derivatives. -/
theorem normalize_einstein_germ (g : X → Mat I) (p : X) (κ : ℝ)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => g x i j) p)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g κ x = 0) :
    ∃ q ψ : X → X, q 0 = p ∧ ψ p = 0 ∧ AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ ψ p ∧
      ψ ∘ q =ᶠ[𝓝 0] id ∧ q ∘ ψ =ᶠ[𝓝 p] id ∧
      pullback (pullback g q) ψ =ᶠ[𝓝 p] g ∧
      pullback g q 0 = 1 ∧
      (∀ᶠ x in 𝓝 0, (pullback g q x).PosDef) ∧
      (∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0) ∧
      (∀ m i j, D m (fun x => pullback g q x i j) 0 = 0) ∧
      ∀ᶠ x in 𝓝 0, einsteinDefect (pullback g q) κ x = 0 := by
  obtain ⟨L, hL⟩ := linear_frame hp.self_of_nhds
  have ha' : ∀ᶠ x in 𝓝 p, ∀ i j, AnalyticAt ℝ (fun y => g y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨O, hO, ho, hpo⟩ := eventually_nhds_iff.mp (hp.and ha')
  let m := coordinateMetricConnection g O ho (fun x hx => (hO x hx).1)
    (fun x hx i j => ((hO x hx).2 i j).differentiableAt)
  let B := (m.Γ p).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap
  have hB (v w : X) : B v w = B w v := m.torsion_free p hpo (L v) (L w)
  let q := quadraticChart p L B
  have hq0 : q 0 = p := by simp [q, quadraticChart]
  have hq : AnalyticAt ℝ q 0 := quadraticChart_analytic p L B 0
  have hD (x : X) : fderiv ℝ q x = L.toContinuousLinearMap - B x :=
    quadraticChart_fderiv p L B hB x
  have hD0 : fderiv ℝ q 0 = L.toContinuousLinearMap := by rw [hD, map_zero, sub_zero]
  have hstrict : HasStrictFDerivAt q L.toContinuousLinearMap 0 := by
    rw [← hD0]
    exact (hq.contDiffAt (n := (1 : WithTop ℕ∞))).hasStrictFDerivAt le_rfl
  let e := hstrict.toPartialHomeomorph q
  have hsrc : (0 : X) ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hinv : AnalyticAt ℝ e.symm (q 0) := e.analyticAt_symm' (i := L) hsrc hq hD0
  have hl : e.symm ∘ q =ᶠ[𝓝 0] id := hstrict.eventually_left_inverse
  have hr : q ∘ e.symm =ᶠ[𝓝 (q 0)] id := hstrict.eventually_right_inverse
  have han (i j : I) : AnalyticAt ℝ (fun x => pullback g q x i j) 0 :=
    pullback_analytic hq (by simpa only [hq0] using ha) i j
  have hI : pullback g q 0 = 1 := by
    ext i j
    simp only [pullback, d, hq0, hD0, ContinuousLinearEquiv.coe_coe, hL]
    simp [axis, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hsym : ∀ᶠ x in 𝓝 0, (pullback g q x).IsHermitian := by
    filter_upwards [hq.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (q 0), (g y).PosDef by simpa only [hq0] using hp)] with x hx
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, pullback]
    exact metricPairing_symmetric hx _ _
  have hψ0 : e.symm p = 0 := by
    rw [← hq0]
    exact hl.self_of_nhds
  have hinv' : AnalyticAt ℝ e.symm p := hq0 ▸ hinv
  have hr' : q ∘ e.symm =ᶠ[𝓝 p] id := hq0 ▸ hr
  have hrecover : pullback (pullback g q) e.symm =ᶠ[𝓝 p] g :=
    AnalyticCurvatureJets.pullback_inverse hinv' (by rwa [hψ0]) hr'
  refine ⟨q, e.symm, hq0, hψ0, hq, hinv', hl, hr', hrecover, hI,
    EinsteinGaussianEvolution.posDef_near_one hI hsym (fun i j => (han i j).continuousAt), han, ?_, ?_⟩
  · intro a i j
    have hd (v : X) : d v q 0 = L v := by simp [d, hD0]
    have hdd (u v : X) : d u (d v q) 0 = -B u v := by
      have heq : d v q = fun x => L v - B.flip v x := by
        funext x
        simp [d, hD]
      rw [heq]
      have h := (hasFDerivAt_const (L v) (0 : X)).sub (B.flip v).hasFDerivAt
      change fderiv ℝ (fun x => L v - B.flip v x) 0 u = _
      rw [h.fderiv]
      simp
    have hx : q 0 ∈ m.domain := by simpa only [hq0] using hpo
    have hd' := pairing_directional m hx hq.differentiableAt
      (analytic_d hq (axis i)).differentiableAt (analytic_d hq (axis j)).differentiableAt (axis a)
    change d (axis a) (fun y => pullback g q y i j) 0 = 0
    rw [show (fun y => pullback g q y i j) =
      (fun y => m.g (q y) (d (axis i) q y) (d (axis j) q y)) from rfl, hd']
    simp only [hdd, hd, hq0, B, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, add_zero]
  · have hcov := einstein_defect_pullback κ hq hinv hl hr
      (by simpa only [hq0] using ha) (by simpa only [hq0] using hp)
    filter_upwards [hcov, hq.continuousAt.tendsto.eventually
      (show ∀ᶠ y in 𝓝 (q 0), einsteinDefect g κ y = 0 by simpa only [hq0] using he)] with x hx hzero
    rw [hx]
    ext i j
    simp [pullback, metricPairing_eq_dotProduct, hzero]

end KKM.EinsteinGermNormalization
