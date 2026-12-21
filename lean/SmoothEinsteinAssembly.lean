import EinsteinGermNormalization
import EinsteinSixHull

open Filter Set Metric
open scoped Topology Matrix ContDiff

namespace KKM.EinsteinSmoothAssembly

open CoordinateMetricJet CoordinateRicci GaussianMetricPullback ShortGeodesicChart AnalyticDirectionalJets
open AnalyticCurvatureJets (pairing_pullback)
open NonlinearRicciPullback (einsteinDefect einstein_defect_pullback_smooth einsteinDefect_congr)
open EinsteinGermNormalization

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Successive metric pullbacks agree with the pullback by the composite. -/
theorem pullback_comp_at (g : Coords I → Mat I) {q a : Coords I → Coords I}
    {x : Coords I} (hq : DifferentiableAt ℝ q (a x)) (ha : DifferentiableAt ℝ a x) :
    pullback (pullback g q) a x = pullback g (q ∘ a) x := by
  ext i j
  change metricPairing (pullback g q) (a x) (d (axis i) a x) (d (axis j) a x) = _
  rw [pairing_pullback]
  simp only [pullback, d, (hq.hasFDerivAt.comp x ha.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- Smooth local inverse charts recover the original metric. -/
theorem pullback_inverse_smooth {g : Coords I → Mat I} {q ψ : Coords I → Coords I}
    {x : Coords I} (hψ : ContDiffAt ℝ 1 ψ x) (hq : ContDiffAt ℝ 1 q (ψ x))
    (hi : q ∘ ψ =ᶠ[𝓝 x] id) : pullback (pullback g q) ψ =ᶠ[𝓝 x] g := by
  filter_upwards [hψ.eventually (by norm_num),
    hψ.continuousAt.tendsto.eventually (hq.eventually (by norm_num)),
    hi.fderiv (𝕜 := ℝ), hi] with y hy hqy hd he
  have heq : fderiv ℝ (q ∘ ψ) y = ContinuousLinearMap.id ℝ (Coords I) := by simpa using hd
  have hD : (fderiv ℝ q (ψ y)).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ (Coords I) :=
    ((hqy.differentiableAt (by decide)).hasFDerivAt.comp y
      (hy.differentiableAt (by decide)).hasFDerivAt).fderiv.symm.trans heq
  ext i j
  change metricPairing (pullback g q) (ψ y) (d (axis i) ψ y) (d (axis j) ψ y) = g y i j
  rw [pairing_pullback]
  change metricPairing g ((q ∘ ψ) y)
    (((fderiv ℝ q (ψ y)).comp (fderiv ℝ ψ y)) (axis i))
    (((fderiv ℝ q (ψ y)).comp (fderiv ℝ ψ y)) (axis j)) = _
  rw [hD, he]
  simp [metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec, axis, Pi.single_apply, mul_ite]


open ShortGeodesicChart AnalyticDirectionalJets CoordinateWeylJoin

private theorem pullback_posDef {g : Coords I → Mat I} {q : Coords I → Coords I}
    {x : Coords I} (hp : (g (q x)).PosDef) (hi : Function.Injective (fderiv ℝ q x)) :
    (pullback g q x).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, pullback]
    exact metricPairing_symmetric hp _ _
  · intro u hu
    let J := fderiv ℝ q x
    have hJu : J u ≠ 0 := fun h => hu (hi (h.trans (map_zero J).symm))
    have hh : 0 < metricPairing g (q x) (J u) (J u) := by
      simpa only [metricPairing_eq_dotProduct, star_trivial] using hp.2 (J u) hJu
    rw [← pairing_pullback g q x u u] at hh
    simpa only [metricPairing_eq_dotProduct, star_trivial] using hh

/-- Normalize in an analytic pullback chart, retaining its identification
with the original smooth Einstein metric. The chart pair is supplied. -/
theorem normalize_smooth_reference (g : Coords I → Mat I) (p : Coords I) (lam : ℝ)
    {q ψ : Coords I → Coords I} (hq0 : q 0 = p) (hψp : ψ p = 0)
    (hq : ContDiffAt ℝ ∞ q 0) (hψ : ContDiffAt ℝ ∞ ψ p)
    (hl : ψ ∘ q =ᶠ[𝓝 0] id) (hr : q ∘ ψ =ᶠ[𝓝 p] id)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) p)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0) :
    ∃ a b : Coords I → Coords I,
      a 0 = 0 ∧ b 0 = 0 ∧ AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧
      let Q := q ∘ a
      let Ψ := b ∘ ψ
      let H := pullback g Q
      Q 0 = p ∧ Ψ p = 0 ∧ ContDiffAt ℝ ∞ Q 0 ∧ ContDiffAt ℝ ∞ Ψ p ∧
      Ψ ∘ Q =ᶠ[𝓝 0] id ∧ Q ∘ Ψ =ᶠ[𝓝 p] id ∧
      pullback H Ψ =ᶠ[𝓝 p] g ∧ H 0 = 1 ∧
      (∀ᶠ x in 𝓝 0, (H x).PosDef ∧
        (∀ i j, AnalyticAt ℝ (fun y => H y i j) x) ∧ einsteinDefect H lam x = 0) ∧
      (∀ k i j, D k (fun x => H x i j) 0 = 0) := by
  have hq' : ContDiffAt ℝ 3 q 0 := hq.of_le (by decide)
  have hψ' : ContDiffAt ℝ 1 ψ p := hψ.of_le (by decide)
  have hG : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) (q 0) := by simpa [hq0] using hg
  have hP : ∀ᶠ x in 𝓝 (q 0), (g x).PosDef := by simpa [hq0] using hp
  have hdq : ∀ᶠ x in 𝓝 (0 : Coords I), DifferentiableAt ℝ q x :=
    ((hq.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hdψ : ∀ᶠ x in 𝓝 (q 0), DifferentiableAt ℝ ψ x := by
    rw [hq0]
    exact ((hψ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hJ := NonlinearRicciPullback.inverse_jacobians_differentiable
    hdq hdψ hq.continuousAt hl
    (show q ∘ ψ =ᶠ[𝓝 (q 0)] id by simpa [hq0] using hr)
  have hpq : ∀ᶠ x in 𝓝 (0 : Coords I), (pullback g q x).PosDef := by
    filter_upwards [hJ, hq.continuousAt.tendsto.eventually hP] with x hJx hx
    obtain ⟨K,hK,_⟩ := hJx
    apply pullback_posDef hx
    intro u v huv
    simpa only [← ContinuousLinearMap.comp_apply, hK, ContinuousLinearMap.id_apply] using congrArg K huv
  have hcov := einstein_defect_pullback_smooth lam hq' (by simpa [hq0] using hψ') hl
    (by simpa [hq0] using hr) hG hP
  have heq : ∀ᶠ x in 𝓝 (0 : Coords I), einsteinDefect (pullback g q) lam x = 0 := by
    filter_upwards [hcov, hq.continuousAt.tendsto.eventually
      (show ∀ᶠ x in 𝓝 (q 0), einsteinDefect g lam x = 0 by simpa [hq0] using he)] with x hx hxe
    rw [hx]
    ext i j
    simp [pullback, metricPairing_eq_dotProduct, hxe]
  obtain ⟨a,b,ha0,hb0,haa,hba,hab,hba',hrec,hI,hpos,han,hD,hE⟩ :=
    normalize_einstein_germ (pullback g q) 0 lam hpq ha heq
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have hQ0 : Q 0 = p := by simp [Q, ha0, hq0]
  have hΨp : Ψ p = 0 := by simp [Ψ, hψp, hb0]
  have hQs : ContDiffAt ℝ ∞ Q 0 := by
    exact (show ContDiffAt ℝ ∞ q (a 0) by simpa [ha0] using hq).comp 0
      (haa.contDiffAt)
  have hΨs : ContDiffAt ℝ ∞ Ψ p := by
    exact (show ContDiffAt ℝ ∞ b (ψ p) by simpa [hψp] using hba.contDiffAt).comp p hψ
  have hleft : Ψ ∘ Q =ᶠ[𝓝 0] id := by
    have hla : ∀ᶠ x in 𝓝 (0 : Coords I), ψ (q (a x)) = a x :=
      haa.continuousAt.tendsto.eventually (by simpa [ha0] using hl)
    filter_upwards [hla, hab] with x hx hy
    change b (ψ (q (a x))) = x
    rw [hx]
    exact hy
  have hright : Q ∘ Ψ =ᶠ[𝓝 p] id := by
    have hrb : ∀ᶠ x in 𝓝 p, a (b (ψ x)) = ψ x :=
      hψ.continuousAt.tendsto.eventually (by simpa [hψp] using hba')
    filter_upwards [hrb, hr] with x hx hy
    change q (a (b (ψ x))) = x
    rw [hx]
    exact hy
  have hcomp : pullback (pullback g q) a =ᶠ[𝓝 0] pullback g Q := by
    filter_upwards [haa.eventually_analyticAt,
      haa.continuousAt.tendsto.eventually (show ∀ᶠ x in 𝓝 (a 0), DifferentiableAt ℝ q x by
        rw [ha0]; exact ((hq.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))]
        with x hx hy
    exact pullback_comp_at g hy hx.differentiableAt
  have hH := hcomp.symm
  have hposH : ∀ᶠ x in 𝓝 (0 : Coords I), (pullback g Q x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => pullback g Q y i j) x) ∧
      einsteinDefect (pullback g Q) lam x = 0 := by
    have han' : ∀ᶠ x in 𝓝 (0 : Coords I), ∀ i j,
        AnalyticAt ℝ (fun y => pullback (pullback g q) a y i j) x :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (han i j).eventually_analyticAt
    filter_upwards [hcomp, hcomp.eventually_nhds, hpos, han', hE, (einsteinDefect_congr lam hH)] with x hx hnx hp' ha' he' hd
    exact ⟨hx ▸ hp', fun i j => (ha' i j).congr (by
      exact hnx.mono fun y hy => congrFun (congrFun hy i) j), hd.trans he'⟩
  have hI' : pullback g Q 0 = 1 := hcomp.self_of_nhds.symm.trans hI
  have hD' (k i j : I) : D k (fun x => pullback g Q x i j) 0 = 0 := by
    rw [(D_congr k (hcomp.mono fun x hx => congrFun (congrFun hx.symm i) j)).self_of_nhds]
    exact hD k i j
  exact ⟨a,b,ha0,hb0,haa,hba,hQ0,hΨp,hQs,hΨs,hleft,hright,
    pullback_inverse_smooth (g := g) (q := Q) (ψ := Ψ) (x := p)
      (hΨs.of_le (by decide)) (by rw [hΨp]; exact hQs.of_le (by decide)) hright,
    hI',hposH,hD'⟩


/-- The inverse chart derivative carries the prescribed generators to the
normalized chart, with their original inner products. -/
theorem normalized_pair (g : Coords I → Mat I) {p : Coords I}
    {Q Ψ : Coords I → Coords I} (hQ0 : Q 0 = p) (hΨp : Ψ p = 0)
    (hQ : DifferentiableAt ℝ Q 0) (hΨ : DifferentiableAt ℝ Ψ p)
    (hr : Q ∘ Ψ =ᶠ[𝓝 p] id) (hI : pullback g Q 0 = 1) (v w : Coords I) :
    (fderiv ℝ Ψ p v ⬝ᵥ fderiv ℝ Ψ p w) = metricPairing g p v w ∧
      fderiv ℝ Q 0 (fderiv ℝ Ψ p v) = v ∧ fderiv ℝ Q 0 (fderiv ℝ Ψ p w) = w := by
  have hD : (fderiv ℝ Q 0).comp (fderiv ℝ Ψ p) = ContinuousLinearMap.id ℝ (Coords I) := by
    have hh := ((show DifferentiableAt ℝ Q (Ψ p) by rw [hΨp]; exact hQ).hasFDerivAt.comp
      p hΨ.hasFDerivAt).fderiv
    rw [hΨp] at hh
    have hi : fderiv ℝ (Q ∘ Ψ) p = ContinuousLinearMap.id ℝ (Coords I) := by
      simpa using (hr.fderiv (𝕜 := ℝ)).self_of_nhds
    exact hh.symm.trans hi
  have hd (u : Coords I) : fderiv ℝ Q 0 (fderiv ℝ Ψ p u) = u :=
    congrArg (fun L : Coords I →L[ℝ] Coords I => L u) hD
  have hh := pairing_pullback g Q 0 (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)
  rw [hQ0, hd, hd] at hh
  simp only [metricPairing_eq_dotProduct, hI, Matrix.one_mulVec] at hh
  refine ⟨?_, hd v, hd w⟩
  simpa only [metricPairing_eq_dotProduct, Matrix.one_mulVec] using hh



/-- The part of the normalized chart on which the original coordinate
neighborhood and its smooth inverse can be used. -/
def chartRegion (Q Ψ : Coords I → Coords I) (W : Set (Coords I)) : Set (Coords I) :=
  {x | Q x ∈ W ∧ (Ψ ∘ Q =ᶠ[𝓝 x] id) ∧ (Q ∘ Ψ =ᶠ[𝓝 (Q x)] id) ∧
    ContDiffAt ℝ ∞ Q x ∧ ContDiffAt ℝ ∞ Ψ (Q x)}

/-- Data relating the normalized metric to the given original metric. -/
structure NormalizedReference (g : Coords I → Mat I) (p : Coords I) (lam : ℝ)
    (Q Ψ : Coords I → Coords I) : Prop where
  center : Q 0 = p
  inverse_center : Ψ p = 0
  left_inv : Ψ ∘ Q =ᶠ[𝓝 0] id
  right_inv : Q ∘ Ψ =ᶠ[𝓝 p] id
  recover : pullback (pullback g Q) Ψ =ᶠ[𝓝 p] g
  value : pullback g Q 0 = 1
  regular : ∀ᶠ x in 𝓝 0, (pullback g Q x).PosDef ∧
    (∀ i j, AnalyticAt ℝ (fun y => pullback g Q y i j) x) ∧
    einsteinDefect (pullback g Q) lam x = 0
  first : ∀ k i j, D k (fun x => pullback g Q x i j) 0 = 0

/-- Normalize the supplied smooth chart, with a common usable coordinate
neighborhood in the prescribed original domain. -/
theorem exists_normalized_reference_on (g : Coords I → Mat I) (p : Coords I) (lam : ℝ)
    {q ψ : Coords I → Coords I} (hq0 : q 0 = p) (hψp : ψ p = 0)
    (hqn : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x)
    (hψn : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ ψ x)
    (hl : ψ ∘ q =ᶠ[𝓝 0] id) (hr : q ∘ ψ =ᶠ[𝓝 p] id)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) p)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0)
    {W : Set (Coords I)} (hW : W ∈ 𝓝 p) :
    ∃ a b : Coords I → Coords I,
      NormalizedReference g p lam (q ∘ a) (b ∘ ψ) ∧
      chartRegion (q ∘ a) (b ∘ ψ) W ∈ 𝓝 0 := by
  obtain ⟨a,b,ha0,hb0,haa,hba,hQ0,hΨp,hQs,hΨs,hleft,hright,hrec,hI,hreg,hD⟩ :=
    normalize_smooth_reference g p lam hq0 hψp hqn.self_of_nhds hψn.self_of_nhds
      hl hr hp hg he ha
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have hQn : ∀ᶠ x in 𝓝 (0 : Coords I), ContDiffAt ℝ ∞ Q x := by
    have hq' : ∀ᶠ x in 𝓝 (a 0), ContDiffAt ℝ ∞ q x := by simpa [ha0] using hqn
    filter_upwards [haa.eventually_analyticAt, haa.continuousAt.tendsto.eventually hq'] with x hx hy
    exact hy.comp x hx.contDiffAt
  have hΨn : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Ψ x := by
    have hb' : ∀ᶠ x in 𝓝 (ψ p), AnalyticAt ℝ b x := by simpa [hψp] using hba.eventually_analyticAt
    filter_upwards [hψn, hψn.self_of_nhds.continuousAt.tendsto.eventually hb'] with x hx hy
    exact hy.contDiffAt.comp x hx
  refine ⟨a,b,⟨hQ0,hΨp,hleft,hright,hrec,hI,hreg,hD⟩,?_⟩
  have hW' : ∀ᶠ x in 𝓝 (0 : Coords I), Q x ∈ W :=
    hQs.continuousAt.tendsto.eventually (by simpa only [hQ0] using hW)
  have hΨ' : ∀ᶠ x in 𝓝 (0 : Coords I), ContDiffAt ℝ ∞ Ψ (Q x) :=
    hQs.continuousAt.tendsto.eventually (by rw [hQ0]; exact hΨn)
  have hleft' : ∀ᶠ x in 𝓝 (0 : Coords I), Ψ ∘ Q =ᶠ[𝓝 x] id := hleft.eventually_nhds
  have hright' : ∀ᶠ x in 𝓝 (0 : Coords I), Q ∘ Ψ =ᶠ[𝓝 (Q x)] id := by
    have hQ0 : Q 0 = p := hQ0
    have hn : ∀ᶠ y in 𝓝 (Q 0), Q ∘ Ψ =ᶠ[𝓝 y] id := by
      rw [hQ0]
      exact hright.eventually_nhds
    exact hQs.continuousAt.tendsto.eventually hn
  exact hW'.and (hleft'.and (hright'.and (hQn.and hΨ')))

section Higher

open EinsteinPrescribedOneJet (HigherSpatial ParametersOn)
open EinsteinGaussianEquations (Space)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball_finite)
open AnalyticDirectionalJets (jet)
open EinsteinJetGeneralDimension (Axis)
open EinsteinSixHull (toIncidenceFrame fromIncidenceFrame)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)

/-- The coordinate permutation used by the higher-dimensional incidence test. -/
private theorem dot_incidence {σ : Type} [Fintype σ] {k : ℕ}
    (I : Option σ ≃ Axis k) (v w : Coords (Option σ)) :
    toIncidenceFrame I v ⬝ᵥ toIncidenceFrame I w = v ⬝ᵥ w :=
  Equiv.sum_comp I.symm (fun i => v i * w i)

private theorem from_to_incidence {σ : Type} {k : ℕ}
    (I : Option σ ≃ Axis k) (v : Coords (Option σ)) :
    fromIncidenceFrame I (toIncidenceFrame I v) = v := by
  funext i
  exact congrArg v (I.symm_apply_apply i)

set_option maxHeartbeats 3500000 in
/-- Fixed generators on a common ball contained in the prescribed
neighborhood. The ball is chosen before the minimizing-hull theorem. -/
theorem higher_approximation_in_chart
    {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (I : Option (HigherSpatial κ) ≃ Axis k)
    (g : Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ))) (lam : ℝ)
    (hI : g 0 = 1) (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hD : ∀ a i j, D a (fun x => g x i j) 0 = 0)
    (hE : ∀ᶠ x in 𝓝 0, einsteinDefect g lam x = 0)
    {v w : Coords (Option (HigherSpatial κ))}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    {U : Set (Coords (Option (HigherSpatial κ)))} (hU : U ∈ 𝓝 0) :
    ∃ R > 0, closedBall 0 R ⊆ U ∧
      ∃ G : ℕ → Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)),
        (∀ n, G n 0 = 1 ∧
          (∀ x ∈ ball 0 R, (G n x).PosDef ∧
            (∀ i j, AnalyticAt ℝ (fun y => G n y i j) x) ∧ einsteinDefect (G n) lam x = 0) ∧
          HasOrdinaryNonclosedRadialHullsIn (G n) (ball 0 R) v w) ∧
        ∀ (a : List (Option (HigherSpatial κ))) i j,
          TendstoUniformlyOn (fun n => jet axis a (fun x => G n x i j))
            (jet axis a (fun x => g x i j)) atTop (closedBall 0 R) := by
  let V := toIncidenceFrame I v
  let W := toIncidenceFrame I w
  have hV : V ⬝ᵥ V = 1 := (dot_incidence I v v).trans hv
  have hW : W ⬝ᵥ W = 1 := (dot_incidence I w w).trans hw
  have hVW : V ⬝ᵥ W = 0 := (dot_incidence I v w).trans hvw
  obtain ⟨M,hM,r,hr,G,hreg,hEin,hcenter,hconv,hfreq⟩ :=
    EinsteinSixDensity.realize_good_higher I g lam hI hp ha hD hE hV hW hVW
  obtain ⟨θ,hθ,hlim⟩ := mem_closure_iff_seq_limit.mp hfreq.mem_closure
  obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp hU
  let R := min (r/2) (d/2)
  have hR : 0 < R := lt_min (half_pos hr) (half_pos hd)
  have hRr : R ≤ r/2 := min_le_left _ _
  have hRd : R < d := (min_le_right _ _).trans_lt (by linarith)
  have hsub : closedBall (0 : Coords (Option (HigherSpatial κ))) R ⊆ U :=
    (closedBall_subset_ball hRd).trans hdU
  have hsmall : ball (0 : Coords (Option (HigherSpatial κ))) R ⊆ ball 0 r :=
    ball_subset_ball (hRr.trans (by linarith))
  let G' (n : ℕ) := G ∘ atParameter (θ n)
  have hP (n : ℕ) (x : Coords (Option (HigherSpatial κ))) (hx : x ∈ ball 0 R) :=
    (atParameter_mem_ball_finite hr).mpr ⟨hsmall hx, (hθ n).1⟩
  have hA (n : ℕ) (x : Coords (Option (HigherSpatial κ))) (hx : x ∈ ball 0 R) (i j : _) :
      AnalyticAt ℝ (fun y => G' n y i j) x :=
    ((hreg _ (hP n x hx)).2 i j).comp (atParameter_analytic (θ n) x)
  refine ⟨R,hR,hsub,G',?_,?_⟩
  · intro n
    have h0 : (0 : Coords (Option (HigherSpatial κ))) ∈ ball 0 R := mem_ball_self hR
    refine ⟨(hθ n).2.1, fun x hx => ⟨(hreg _ (hP n x hx)).1,
      hA n x hx, hEin (θ n) x (hP n x hx)⟩, ?_⟩
    have hh := EinsteinSixHull.ordinary_radial_hulls_of_good_jet I (G' n)
      isOpen_ball h0 (fun x hx => (hreg _ (hP n x hx)).1)
      (fun x hx i j => (hA n x hx i j).differentiableAt)
      (fun i j => (hA n 0 h0 i j).contDiffAt) (hθ n).2.1
      hM hV hW hVW (hθ n).2.2
    simpa only [V, W, from_to_incidence] using hh
  · intro a i j
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hc := hlim.eventually (Metric.tendstoUniformlyOn_iff.mp (hconv a i j) ε hε)
    exact hc.mono fun n hn x hx => hn x (closedBall_subset_closedBall hRr hx)

end Higher





section SmoothHigher
open EinsteinPrescribedOneJet (HigherSpatial)
open EinsteinJetGeneralDimension (Axis)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)

set_option maxHeartbeats 4000000 in
/-- Transfer a fixed original orthonormal pair to the composed chart,
then construct the sequence on a ball inside that chart. -/
theorem higher_smooth_ordinary_approximation
    {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (I : Option (HigherSpatial κ) ≃ Axis k)
    (g : Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)))
    (p : Coords (Option (HigherSpatial κ))) (lam : ℝ)
    {q ψ : Coords (Option (HigherSpatial κ)) → Coords (Option (HigherSpatial κ))}
    (hq0 : q 0 = p) (hψp : ψ p = 0)
    (hqn : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x)
    (hψn : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ ψ x)
    (hl : ψ ∘ q =ᶠ[𝓝 0] id) (hr : q ∘ ψ =ᶠ[𝓝 p] id)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) p)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0)
    {v w : Coords (Option (HigherSpatial κ))}
    (hv : metricPairing g p v v = 1) (hw : metricPairing g p w w = 1)
    (hvw : metricPairing g p v w = 0)
    {W : Set (Coords (Option (HigherSpatial κ)))} (hW : W ∈ 𝓝 p) :
    ∃ a b : Coords (Option (HigherSpatial κ)) → Coords (Option (HigherSpatial κ)),
      let Q := q ∘ a
      let Ψ := b ∘ ψ
      NormalizedReference g p lam Q Ψ ∧
      fderiv ℝ Q 0 (fderiv ℝ Ψ p v) = v ∧ fderiv ℝ Q 0 (fderiv ℝ Ψ p w) = w ∧
      ∃ R > 0, closedBall 0 R ⊆ chartRegion Q Ψ W ∧
        ∃ G : ℕ → Coords (Option (HigherSpatial κ)) → Mat (Option (HigherSpatial κ)),
          (∀ n, G n 0 = 1 ∧
            (∀ x ∈ ball 0 R, (G n x).PosDef ∧
              (∀ i j, AnalyticAt ℝ (fun y => G n y i j) x) ∧ einsteinDefect (G n) lam x = 0) ∧
            HasOrdinaryNonclosedRadialHullsIn (G n) (ball 0 R)
              (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)) ∧
          ∀ (d : List (Option (HigherSpatial κ))) i j,
            TendstoUniformlyOn (fun n => jet axis d (fun x => G n x i j))
              (jet axis d (fun x => pullback g Q x i j)) atTop (closedBall 0 R) := by
  obtain ⟨a,b,hN,hU⟩ := exists_normalized_reference_on g p lam hq0 hψp
    hqn hψn hl hr hp hg he ha hW
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have h0 : (0 : Coords (Option (HigherSpatial κ))) ∈ chartRegion Q Ψ W :=
    mem_of_mem_nhds hU
  obtain ⟨_,_,_,hQs,hΨs⟩ := h0
  have hQ : DifferentiableAt ℝ Q 0 := hQs.differentiableAt (by decide)
  have hΨ : DifferentiableAt ℝ Ψ p := by
    have hQ0 : Q 0 = p := hN.center
    rw [hQ0] at hΨs
    exact hΨs.differentiableAt (by decide)
  have hv' := normalized_pair g hN.center hN.inverse_center hQ hΨ hN.right_inv hN.value v v
  have hw' := normalized_pair g hN.center hN.inverse_center hQ hΨ hN.right_inv hN.value w w
  have hvw' := normalized_pair g hN.center hN.inverse_center hQ hΨ hN.right_inv hN.value v w
  obtain ⟨R,hR,hRU,G,hG,hconv⟩ := higher_approximation_in_chart I (pullback g Q) lam
    hN.value (hN.regular.mono fun _ h => h.1)
    (fun i j => (hN.regular.self_of_nhds).2.1 i j) hN.first
    (hN.regular.mono fun _ h => h.2.2)
    (hv'.1.trans hv) (hw'.1.trans hw) (hvw'.1.trans hvw) hU
  exact ⟨a,b,hN,hv'.2.1,hw'.2.2,R,hR,hRU,G,hG,hconv⟩

end SmoothHigher



section FourSameFamily

open AnalyticGaussianChart (Physical MetricFamily)
open GaussianMetricPullback (Domain)
open EinsteinGaussianEvolution (Spatial atParameter atParameter_analytic atParameter_mem_ball_finite)
open EinsteinPrescribedOneJet (Jet Variation CompatibleJet curvatureOneJet
  curvatureOneJet_compatible variationCoordinates parameterDimension Parameters)
open EinsteinJetGeneralDimension (Axis Transverse)
open EinsteinJetIncidence (CyclicFrame Variation cyclicDet ResidualGood open_dense_einstein_jets)
open EinsteinFiveDensity (reindex reindexVariation)
open EinsteinSixDensity (Good)
open EinsteinSixHull (toIncidenceFrame fromIncidenceFrame)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)

private noncomputable def fourIndex : Physical ≃ Axis 0 :=
  Fintype.equivOfCardEq (by simp [Physical, Spatial, Axis, Transverse])

set_option maxHeartbeats 4000000 in
/-- One compatible first-jet family and one spatial ball work for every
fixed orthonormal pair; the sequence of good slices may depend on the pair. -/
theorem four_family_and_hulls_in_chart (g : Domain → Mat Physical) (lam : ℝ)
    (hI : g 0 = 1) (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hD : ∀ a i j, D a (fun x => g x i j) 0 = 0)
    (hE : ∀ᶠ x in 𝓝 0, einsteinDefect g lam x = 0)
    {U : Set Domain} (hU : U ∈ 𝓝 0) :
    ∃ r > 0, ∃ R > 0, R ≤ r/2 ∧ closedBall 0 R ⊆ U ∧
      ∃ G : MetricFamily parameterDimension,
      (∀ y ∈ ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (ball 0 r) ∧
      (∀ (J : Jet) (hJ : CompatibleJet lam J),
        let θ := variationCoordinates ⟨J - curvatureOneJet g,
          hJ.sub (curvatureOneJet_compatible lam hI hp ha hD hE)⟩
        θ ∈ ball 0 r → G (atParameter θ 0) = 1 ∧ curvatureOneJet (G ∘ atParameter θ) = J) ∧
      ∀ (v w : Coords Physical), v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 → v ⬝ᵥ w = 0 →
      ∃ θ : ℕ → Parameters, Tendsto θ atTop (𝓝 0) ∧
        (∀ n, θ n ∈ ball 0 r ∧ G (atParameter (θ n) 0) = 1 ∧
          HasOrdinaryNonclosedRadialHullsIn (G ∘ atParameter (θ n)) (ball 0 R) v w) ∧
        ∀ (d : List Physical) i j,
          TendstoUniformlyOn (fun n => jet axis d (fun x => G (atParameter (θ n) x) i j))
            (jet axis d (fun x => g x i j)) atTop (closedBall 0 R) := by
  obtain ⟨r,hr,G,hreg,hEin,hcentral,hJet⟩ :=
    EinsteinPrescribedOneJet.realize_prescribed_first_jets g lam hI hp ha hD hE
  obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp hU
  let R := min (r/2) (d/2)
  have hR : 0 < R := lt_min (half_pos hr) (half_pos hd)
  have hRr : R ≤ r/2 := min_le_left _ _
  have hRd : R < d := (min_le_right _ _).trans_lt (by linarith)
  have hRU : closedBall (0 : Domain) R ⊆ U := (closedBall_subset_ball hRd).trans hdU
  have hsmall : ball (0 : Domain) R ⊆ ball 0 r := ball_subset_ball (hRr.trans (by linarith))
  refine ⟨r,hr,R,hR,hRr,hRU,G,hreg,hEin,hcentral,?_,?_⟩
  · intro J hJ
    dsimp only
    intro hθ'
    let L : EinsteinPrescribedOneJet.Variation := ⟨J - curvatureOneJet g,
      hJ.sub (curvatureOneJet_compatible lam hI hp ha hD hE)⟩
    exact ⟨(hJet L hθ').1, EinsteinPrescribedOneJet.prescribed_target_eq
      (fun K hK => (hJet K hK).2) J L.2 hθ'⟩
  · intro v w hv hw hvw
    let V := toIncidenceFrame fourIndex v
    let W := toIncidenceFrame fourIndex w
    have hV : V ⬝ᵥ V = 1 := (dot_incidence fourIndex v v).trans hv
    have hW : W ⬝ᵥ W = 1 := (dot_incidence fourIndex w w).trans hw
    have hVW : V ⬝ᵥ W = 0 := (dot_incidence fourIndex v w).trans hvw
    let base := reindex fourIndex.symm (curvatureOneJet g)
    obtain ⟨M,hM,_,hd,_⟩ := open_dense_einstein_jets hV hW hVW base
    let A : Parameters ≃L[ℝ] EinsteinPrescribedOneJet.Variation := variationCoordinates.symm
    let B : Parameters ≃L[ℝ] EinsteinJetIncidence.Variation 0 := A.trans (reindexVariation fourIndex)
    have hDense : Dense {θ : Parameters | Good M V W (base + (B θ).val)} :=
      hd.preimage B.toHomeomorph.isOpenMap
    have hfreq := mem_closure_iff_frequently.mp (hDense (0 : Parameters))
    have hf : ∃ᶠ θ : Parameters in 𝓝 0, θ ∈ ball 0 r ∧
        G (atParameter θ 0) = 1 ∧ Good M V W (reindex fourIndex.symm (curvatureOneJet (G ∘ atParameter θ))) := by
      refine (hfreq.and_eventually (ball_mem_nhds 0 hr)).mono ?_
      rintro θ ⟨hgood,hθ⟩
      have hA : variationCoordinates (A θ) = θ := variationCoordinates.apply_symm_apply θ
      have hj := hJet (A θ) (by rwa [hA])
      rw [hA] at hj
      refine ⟨hθ,hj.1,?_⟩
      rw [hj.2]
      exact hgood
    obtain ⟨θ,hθ,hlim⟩ := mem_closure_iff_seq_limit.mp hf.mem_closure
    have hP (n : ℕ) (x : Domain) (hx : x ∈ ball 0 R) :=
      (atParameter_mem_ball_finite hr).mpr ⟨hsmall hx, (hθ n).1⟩
    have hA (n : ℕ) (x : Domain) (hx : x ∈ ball 0 R) (i j : Physical) :
        AnalyticAt ℝ (fun y => G (atParameter (θ n) y) i j) x :=
      ((hreg _ (hP n x hx)).2 i j).comp (atParameter_analytic (θ n) x)
    refine ⟨θ,hlim,?_,?_⟩
    · intro n
      have h0 : (0 : Domain) ∈ ball 0 R := mem_ball_self hR
      have hh := EinsteinSixHull.ordinary_radial_hulls_of_good_jet fourIndex
        (G ∘ atParameter (θ n)) isOpen_ball h0
        (fun x hx => (hreg _ (hP n x hx)).1)
        (fun x hx i j => (hA n x hx i j).differentiableAt)
        (fun i j => (hA n 0 h0 i j).contDiffAt) (hθ n).2.1 hM hV hW hVW (hθ n).2.2
      exact ⟨(hθ n).1,(hθ n).2.1,by simpa only [V,W,from_to_incidence] using hh⟩
    · intro a i j
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      have hc := hlim.eventually (Metric.tendstoUniformlyOn_iff.mp
        (EinsteinFiveDensity.uniform_spatial_jets hr (fun y hy => (hreg y hy).2) hcentral a i j) ε hε)
      exact hc.mono fun n hn x hx => hn x (closedBall_subset_closedBall hRr hx)

end FourSameFamily



section SmoothFour

open AnalyticGaussianChart (Physical MetricFamily)
open GaussianMetricPullback (Domain)
open EinsteinGaussianEvolution (atParameter)
open EinsteinPrescribedOneJet (Jet CompatibleJet curvatureOneJet
  curvatureOneJet_compatible variationCoordinates parameterDimension Parameters)
open EinsteinRadialHull (HasOrdinaryNonclosedRadialHullsIn)

/-- The four-dimensional family in the composed smooth chart, with one
spatial ball for all fixed orthonormal pairs. -/
theorem four_smooth_family_and_hulls
    (g : Domain → Mat Physical) (p : Domain) (lam : ℝ)
    {q ψ : Domain → Domain} (hq0 : q 0 = p) (hψp : ψ p = 0)
    (hqn : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x)
    (hψn : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ ψ x)
    (hl : ψ ∘ q =ᶠ[𝓝 0] id) (hr : q ∘ ψ =ᶠ[𝓝 p] id)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) p)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0)
    {W : Set Domain} (hW : W ∈ 𝓝 p) :
    ∃ a b : Domain → Domain,
      let Q := q ∘ a
      let Ψ := b ∘ ψ
      ∃ hN : NormalizedReference g p lam Q Ψ,
      ∃ r > 0, ∃ R > 0, R ≤ r/2 ∧ closedBall 0 R ⊆ chartRegion Q Ψ W ∧
        ∃ G : MetricFamily parameterDimension,
        (∀ y ∈ ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
        (∀ θ x, atParameter θ x ∈ ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
        EqOn (G ∘ atParameter 0) (pullback g Q) (ball 0 r) ∧
        (∀ (J : Jet) (hJ : CompatibleJet lam J),
          let θ := variationCoordinates ⟨J - curvatureOneJet (pullback g Q),
            hJ.sub (curvatureOneJet_compatible lam hN.value
              (hN.regular.mono fun _ h => h.1)
              (fun i j => hN.regular.self_of_nhds.2.1 i j) hN.first
              (hN.regular.mono fun _ h => h.2.2))⟩
          θ ∈ ball 0 r → G (atParameter θ 0) = 1 ∧ curvatureOneJet (G ∘ atParameter θ) = J) ∧
        ∀ v w : Domain, metricPairing g p v v = 1 → metricPairing g p w w = 1 →
          metricPairing g p v w = 0 →
          fderiv ℝ Q 0 (fderiv ℝ Ψ p v) = v ∧ fderiv ℝ Q 0 (fderiv ℝ Ψ p w) = w ∧
          ∃ θ : ℕ → Parameters, Tendsto θ atTop (𝓝 0) ∧
            (∀ n, θ n ∈ ball 0 r ∧ G (atParameter (θ n) 0) = 1 ∧
              HasOrdinaryNonclosedRadialHullsIn (G ∘ atParameter (θ n)) (ball 0 R)
                (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)) ∧
            ∀ (d : List Physical) i j,
              TendstoUniformlyOn (fun n => jet axis d (fun x => G (atParameter (θ n) x) i j))
                (jet axis d (fun x => pullback g Q x i j)) atTop (closedBall 0 R) := by
  obtain ⟨a,b,hN,hU⟩ := exists_normalized_reference_on g p lam hq0 hψp
    hqn hψn hl hr hp hg he ha hW
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have h0 : (0 : Domain) ∈ chartRegion Q Ψ W := mem_of_mem_nhds hU
  obtain ⟨_,_,_,hQs,hΨs⟩ := h0
  have hQ0 : Q 0 = p := hN.center
  have hQ : DifferentiableAt ℝ Q 0 := hQs.differentiableAt (by decide)
  have hΨ : DifferentiableAt ℝ Ψ p := by
    rw [hQ0] at hΨs
    exact hΨs.differentiableAt (by decide)
  obtain ⟨r,hr,R,hR,hRr,hRU,G,hreg,hEin,hcentral,hJet,hPairs⟩ :=
    four_family_and_hulls_in_chart (pullback g Q) lam
      hN.value (hN.regular.mono fun _ h => h.1)
      (fun i j => hN.regular.self_of_nhds.2.1 i j) hN.first
      (hN.regular.mono fun _ h => h.2.2) hU
  refine ⟨a,b,hN,r,hr,R,hR,hRr,hRU,G,hreg,hEin,hcentral,hJet,?_⟩
  intro v w hv hw hvw
  have hv' := normalized_pair g hN.center hN.inverse_center hQ hΨ hN.right_inv hN.value v v
  have hw' := normalized_pair g hN.center hN.inverse_center hQ hΨ hN.right_inv hN.value w w
  have hvw' := normalized_pair g hN.center hN.inverse_center hQ hΨ hN.right_inv hN.value v w
  exact ⟨hv'.2.1,hw'.2.2,hPairs (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w)
    (hv'.1.trans hv) (hw'.1.trans hw) (hvw'.1.trans hvw)⟩

end SmoothFour


/-- An Einstein slice in the composed chart is an Einstein metric in
the original coordinates as well. Pulling it back recovers that slice
as a germ at every point of the chosen region. -/
theorem metric_in_original_coordinates
    {A : Coords I → Mat I} {Q Ψ : Coords I → Coords I} {V W : Set (Coords I)}
    (ho : IsOpen V) (hV : V ⊆ chartRegion Q Ψ W)
    (hp : ∀ x ∈ V, (A x).PosDef)
    (ha : ∀ x ∈ V, ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (lam : ℝ) (he : ∀ x ∈ V, einsteinDefect A lam x = 0) :
    ∀ x ∈ V, (pullback A Ψ (Q x)).PosDef ∧
      einsteinDefect (pullback A Ψ) lam (Q x) = 0 ∧
      pullback (pullback A Ψ) Q =ᶠ[𝓝 x] A := by
  intro x hx
  obtain ⟨_,hl,hr,hQ,hΨ⟩ := hV hx
  have hxx : Ψ (Q x) = x := hl.self_of_nhds
  have hQ' : ContDiffAt ℝ 1 Q (Ψ (Q x)) := by rw [hxx]; exact hQ.of_le (by decide)
  have hG : ∀ i j, ContDiffAt ℝ 2 (fun y => A y i j) (Ψ (Q x)) := by
    rw [hxx]
    exact fun i j => (ha x hx i j).contDiffAt
  have hP : ∀ᶠ y in 𝓝 (Ψ (Q x)), (A y).PosDef := by
    rw [hxx]
    exact (show ∀ᶠ y in 𝓝 x, y ∈ V from ho.mem_nhds hx).mono fun y hy => hp y hy
  have hl' : Ψ ∘ Q =ᶠ[𝓝 (Ψ (Q x))] id := by rw [hxx]; exact hl
  have hD : (fderiv ℝ Q (Ψ (Q x))).comp (fderiv ℝ Ψ (Q x)) =
      ContinuousLinearMap.id ℝ (Coords I) := by
    have hh := (hQ'.differentiableAt (by decide)).hasFDerivAt.comp (Q x)
      (hΨ.differentiableAt (by decide)).hasFDerivAt
    have hid : fderiv ℝ (Q ∘ Ψ) (Q x) = ContinuousLinearMap.id ℝ (Coords I) := by
      simpa using (hr.fderiv (𝕜 := ℝ)).self_of_nhds
    exact hh.fderiv.symm.trans hid
  have hi : Function.Injective (fderiv ℝ Ψ (Q x)) := by
    intro u v huv
    simpa only [← ContinuousLinearMap.comp_apply, hD, ContinuousLinearMap.id_apply] using
      congrArg (fderiv ℝ Q (Ψ (Q x))) huv
  have hcov := einstein_defect_pullback_smooth lam (hΨ.of_le (by decide)) hQ' hr hl' hG hP
  have hzero : einsteinDefect A lam (Ψ (Q x)) = 0 := by rw [hxx]; exact he x hx
  refine ⟨pullback_posDef hP.self_of_nhds hi, ?_,
    pullback_inverse_smooth (hQ.of_le (by decide)) (hΨ.of_le (by decide)) hl⟩
  rw [hcov.self_of_nhds]
  ext i j
  simp [pullback, metricPairing_eq_dotProduct, hzero]

end KKM.EinsteinSmoothAssembly
