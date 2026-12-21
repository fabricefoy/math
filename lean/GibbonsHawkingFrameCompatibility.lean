import GibbonsHawkingFrameJet
import EinsteinSmoothPaper
import EinsteinImageJet
import EinsteinGermNormalization

open Filter Set
open scoped Topology Matrix ContDiff
namespace KKM.GibbonsHawkingFrameCompatibility
open KKM.CoordinateMetricJet KKM.CoordinateRicci KKM.CoordinateWeylJoin KKM.ShortGeodesicChart
open KKM.GaussianMetricPullback KKM.AnalyticDirectionalJets KKM.GaussLemma
open KKM.NonlinearRicciPullback (einsteinDefect einstein_defect_pullback)
open private pullback_posDef from SmoothEinsteinAssembly
open private quadraticChart quadraticChart_analytic quadraticChart_fderiv from EinsteinGermNormalization
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

theorem normalize_in_frame (g : X → Mat I) (p : X) (κ : ℝ)
    (L : X ≃L[ℝ] X) (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w)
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
      (∀ᶠ x in 𝓝 0, einsteinDefect (pullback g q) κ x = 0) ∧
      fderiv ℝ q 0 = L.toContinuousLinearMap := by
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
    EinsteinGaussianEvolution.posDef_near_one hI hsym (fun i j => (han i j).continuousAt), han, ?_, ?_, hD0⟩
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

/-- Transfer the normalized analytic coordinate jet back to the marked
    frame supplied by the chart differential. -/
theorem compatible_of_marked_chart (g : Coords (Option I) → Mat (Option I)) (p : Coords (Option I)) (lam : ℝ)
    {Q Ψ : Coords (Option I) → Coords (Option I)} {U W : Set (Coords (Option I))}
    (hN : KKM.EinsteinSmoothAssembly.NormalizedReference g p lam Q Ψ)
    (ho : IsOpen U) (h0 : (0 : Coords (Option I)) ∈ U)
    (hU : U ⊆ KKM.EinsteinSmoothAssembly.chartRegion Q Ψ W)
    (hV : IsOpen (Q '' U))
    (hp : ∀ x ∈ Q '' U, (g x).PosDef)
    (hg : ∀ x ∈ Q '' U, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (ha : ∀ x ∈ U, (pullback g Q x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => pullback g Q y i j) x) ∧
      einsteinDefect (pullback g Q) lam x = 0)
    (b : Option I → Coords (Option I)) (hb : ∀ i, b i = fderiv ℝ Q 0 (axis i)) :
    KKM.EinsteinPrescribedOneJet.CompatibleJetOn lam
      (KKM.EinsteinImageJet.jetAt g hV hp hg p b) := by
  have he := KKM.EinsteinImageJet.marked_jet_of_pullback g (pullback g Q)
    ho h0 hU hV hp hg (fun x hx => (ha x hx).1)
    (fun x hx i j => ((ha x hx).2.1 i j).contDiffAt) (fun _ _ => rfl) b hb
  have hc := KKM.EinsteinPrescribedOneJet.curvatureOneJetOn_compatible
    lam hN.value (hN.regular.mono fun _ h => h.1)
    (fun i j => hN.regular.self_of_nhds.2.1 i j) hN.first
    (hN.regular.mono fun _ h => h.2.2)
  rw [← he] at hc
  rwa [hN.center] at hc

open KKM.AnalyticCurvatureJets (pairing_pullback)

/-- Lift the prescribed orthonormal frame through an inverse chart germ. -/
theorem lift_frame (g : X → Mat I) {p : X} {q ψ : X → X}
    (hq0 : q 0 = p) (hψp : ψ p = 0)
    (hq : DifferentiableAt ℝ q 0) (hψ : DifferentiableAt ℝ ψ p)
    (hr : q ∘ ψ =ᶠ[𝓝 p] id) (L : X ≃L[ℝ] X)
    (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w) :
    ∃ K : X ≃L[ℝ] X, (∀ v, fderiv ℝ q 0 (K v) = L v) ∧
      ∀ v w, metricPairing (pullback g q) 0 (K v) (K w) = v ⬝ᵥ w := by
  have hd : (fderiv ℝ q 0).comp (fderiv ℝ ψ p) = ContinuousLinearMap.id ℝ X := by
    have h := ((show DifferentiableAt ℝ q (ψ p) by rwa [hψp]).hasFDerivAt.comp p
      hψ.hasFDerivAt).fderiv
    rw [hψp] at h
    exact h.symm.trans (by simpa only [fderiv_id] using (hr.fderiv (𝕜 := ℝ)).self_of_nhds)
  let T := (fderiv ℝ ψ p).comp L.toContinuousLinearMap
  have ht (v : X) : fderiv ℝ q 0 (T v) = L v := by
    exact congrArg (fun f : X →L[ℝ] X => f (L v)) hd
  have hi : Function.Injective T := by
    intro a b hab
    apply L.injective
    simpa only [ht] using congrArg (fderiv ℝ q 0) hab
  let K := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hk (v : X) : K v = T v := rfl
  refine ⟨K, fun v => by rw [hk, ht], ?_⟩
  intro v w
  rw [pairing_pullback, hq0, hk, hk, ht, ht, hL]

theorem normalize_smooth_in_frame (g : Coords I → Mat I) (p : Coords I) (lam : ℝ)
    (L : Coords I ≃L[ℝ] Coords I)
    (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w)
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
      (∀ k i j, D k (fun x => H x i j) 0 = 0) ∧
      fderiv ℝ Q 0 = L.toContinuousLinearMap := by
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
  have hcov := KKM.NonlinearRicciPullback.einstein_defect_pullback_smooth lam hq' (by simpa [hq0] using hψ') hl
    (by simpa [hq0] using hr) hG hP
  have heq : ∀ᶠ x in 𝓝 (0 : Coords I), einsteinDefect (pullback g q) lam x = 0 := by
    filter_upwards [hcov, hq.continuousAt.tendsto.eventually
      (show ∀ᶠ x in 𝓝 (q 0), einsteinDefect g lam x = 0 by simpa [hq0] using he)] with x hx hxe
    rw [hx]
    ext i j
    simp [pullback, metricPairing_eq_dotProduct, hxe]
  obtain ⟨K,hKq,hK⟩ := lift_frame g hq0 hψp (hq.differentiableAt (by decide))
    (hψ.differentiableAt (by decide)) hr L hL
  obtain ⟨a,b,ha0,hb0,haa,hba,hab,hba',hrec,hI,hpos,han,hD,hE,hDa⟩ :=
    normalize_in_frame (pullback g q) 0 lam K hK hpq ha heq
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
    exact KKM.EinsteinSmoothAssembly.pullback_comp_at g hy hx.differentiableAt
  have hH := hcomp.symm
  have hposH : ∀ᶠ x in 𝓝 (0 : Coords I), (pullback g Q x).PosDef ∧
      (∀ i j, AnalyticAt ℝ (fun y => pullback g Q y i j) x) ∧
      einsteinDefect (pullback g Q) lam x = 0 := by
    have han' : ∀ᶠ x in 𝓝 (0 : Coords I), ∀ i j,
        AnalyticAt ℝ (fun y => pullback (pullback g q) a y i j) x :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (han i j).eventually_analyticAt
    filter_upwards [hcomp, hcomp.eventually_nhds, hpos, han', hE, (KKM.NonlinearRicciPullback.einsteinDefect_congr lam hH)] with x hx hnx hp' ha' he' hd
    exact ⟨hx ▸ hp', fun i j => (ha' i j).congr (by
      exact hnx.mono fun y hy => congrFun (congrFun hy i) j), hd.trans he'⟩
  have hI' : pullback g Q 0 = 1 := hcomp.self_of_nhds.symm.trans hI
  have hD' (k i j : I) : D k (fun x => pullback g Q x i j) 0 = 0 := by
    rw [(D_congr k (hcomp.mono fun x hx => congrFun (congrFun hx.symm i) j)).self_of_nhds]
    exact hD k i j
  refine ⟨a,b,ha0,hb0,haa,hba,hQ0,hΨp,hQs,hΨs,hleft,hright,
    KKM.EinsteinSmoothAssembly.pullback_inverse_smooth (g := g) (q := Q) (ψ := Ψ) (x := p)
      (hΨs.of_le (by decide)) (by rw [hΨp]; exact hQs.of_le (by decide)) hright,
    hI',hposH,hD',?_⟩
  have hd : fderiv ℝ (q ∘ a) 0 = (fderiv ℝ q 0).comp K.toContinuousLinearMap := by
    rw [fderiv_comp 0 (by rw [ha0]; exact hq.differentiableAt (by decide))
      haa.differentiableAt, ha0, hDa]
  rw [hd]
  apply ContinuousLinearMap.ext
  intro v
  exact hKq v

set_option maxHeartbeats 4000000 in
/-- A smooth Einstein chart can be normalized with any prescribed
    orthonormal differential at its marked point. -/
theorem exists_reference_in_frame {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (g : Coords J → Mat J) (p : Coords J) (lam : ℝ)
    (L : Coords J ≃L[ℝ] Coords J)
    (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w)
    (hp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hg : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    {W : Set (Coords J)} (hW : W ∈ 𝓝 p) :
    ∃ Q Ψ : Coords J → Coords J,
      KKM.EinsteinSmoothAssembly.NormalizedReference g p lam Q Ψ ∧
      fderiv ℝ Q 0 = L.toContinuousLinearMap ∧
      KKM.EinsteinSmoothAssembly.chartRegion Q Ψ W ∈ 𝓝 0 := by
  obtain ⟨q,ψ,hq0,hψp,hqn,hψn,hl,hr,ha⟩ :=
    KKM.HarmonicEinsteinCoordinates.exists_analytic_einstein_chart g p lam hp hg he
  have h₂ (i j : J) : ContDiffAt ℝ 2 (fun x => g x i j) p :=
    (hg.self_of_nhds i j).of_le (by decide)
  obtain ⟨a,b,ha0,hb0,haa,hba,hQ0,hΨp,hQs,hΨs,hleft,hright,hrec,hI,hreg,hD,hder⟩ :=
    normalize_smooth_in_frame g p lam L hL hq0 hψp hqn.self_of_nhds hψn.self_of_nhds
      hl hr hp h₂ he ha
  let Q := q ∘ a
  let Ψ := b ∘ ψ
  have hQn : ∀ᶠ x in 𝓝 (0 : Coords J), ContDiffAt ℝ ∞ Q x := by
    have hq' : ∀ᶠ x in 𝓝 (a 0), ContDiffAt ℝ ∞ q x := by simpa [ha0] using hqn
    filter_upwards [haa.eventually_analyticAt, haa.continuousAt.tendsto.eventually hq'] with x hx hy
    exact hy.comp x hx.contDiffAt
  have hΨn : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Ψ x := by
    have hb' : ∀ᶠ x in 𝓝 (ψ p), AnalyticAt ℝ b x := by simpa [hψp] using hba.eventually_analyticAt
    filter_upwards [hψn, hψn.self_of_nhds.continuousAt.tendsto.eventually hb'] with x hx hy
    exact hy.contDiffAt.comp x hx
  have hleft' : ∀ᶠ x in 𝓝 (0 : Coords J), Ψ ∘ Q =ᶠ[𝓝 x] id := hleft.eventually_nhds
  have hright' : ∀ᶠ x in 𝓝 (0 : Coords J), Q ∘ Ψ =ᶠ[𝓝 (Q x)] id := by
    have hn : ∀ᶠ y in 𝓝 (Q 0), Q ∘ Ψ =ᶠ[𝓝 y] id := by
      have hQ0' : Q 0 = p := hQ0
      rw [hQ0']
      exact hright.eventually_nhds
    exact hQs.continuousAt.tendsto.eventually hn
  have hΨ' : ∀ᶠ x in 𝓝 (0 : Coords J), ContDiffAt ℝ ∞ Ψ (Q x) :=
    hQs.continuousAt.tendsto.eventually (by
      change ∀ᶠ y in 𝓝 (Q 0), ContDiffAt ℝ ∞ Ψ y
      rw [show Q 0 = p from hQ0]
      exact hΨn)
  have hW' : ∀ᶠ x in 𝓝 (0 : Coords J), Q x ∈ W :=
    hQs.continuousAt.tendsto.eventually (by
      change ∀ᶠ y in 𝓝 (Q 0), y ∈ W
      rw [show Q 0 = p from hQ0]
      exact hW)
  exact ⟨Q, Ψ, ⟨hQ0,hΨp,hleft,hright,hrec,hI,hreg,hD⟩, hder,
    hW'.and (hleft'.and (hright'.and (hQn.and hΨ')))⟩

set_option maxHeartbeats 4000000 in
/-- The actual curvature jet in a prescribed orthonormal frame belongs to
    the compatible affine slice for any smooth Einstein coordinate germ. -/
theorem smooth_frame_compatible {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (g : Coords (Option S) → Mat (Option S)) (p : Coords (Option S)) (lam : ℝ)
    (L : Coords (Option S) ≃L[ℝ] Coords (Option S))
    (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w)
    (V : Set (Coords (Option S))) (ho : IsOpen V) (hp : ∀ x ∈ V, (g x).PosDef)
    (hg : ∀ x ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hp₀ : p ∈ V) (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0) :
    KKM.EinsteinPrescribedOneJet.CompatibleJetOn lam
      (KKM.EinsteinImageJet.jetAt g ho hp hg p (fun i => L (axis i))) := by
  obtain ⟨Q,Ψ,hN,hD,hreg⟩ := exists_reference_in_frame g p lam L hL
    (Filter.Eventually.mono (ho.mem_nhds hp₀) fun x hx => hp x hx)
    (Filter.Eventually.mono (ho.mem_nhds hp₀) fun x hx => hg x hx) he (ho.mem_nhds hp₀)
  have hreg' : ∀ᶠ x in 𝓝 (0 : Coords (Option S)),
      x ∈ KKM.EinsteinSmoothAssembly.chartRegion Q Ψ V := hreg
  obtain ⟨U,hU,hoU,h0⟩ := eventually_nhds_iff.mp (hreg'.and hN.regular)
  have hsub : U ⊆ KKM.EinsteinSmoothAssembly.chartRegion Q Ψ V :=
    fun x hx => (hU x hx).1
  obtain ⟨e,_,heV,_,_,_,_⟩ := KKM.OriginalImageChart.restricted_chart hoU hsub
  have hoV : IsOpen (Q '' U) := heV ▸ e.open_target
  have hpV : ∀ x ∈ Q '' U, (g x).PosDef := by
    rintro x ⟨y,hy,rfl⟩
    exact hp _ (hsub hy).1
  have hgV : ∀ x ∈ Q '' U, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x := by
    rintro x ⟨y,hy,rfl⟩
    exact hg _ (hsub hy).1
  have hb (i : Option S) : L (axis i) = fderiv ℝ Q 0 (axis i) := by rw [hD]; rfl
  have hc := compatible_of_marked_chart g p lam hN hoU h0 hsub hoV hpV hgV
    (fun x hx => (hU x hx).2) (fun i => L (axis i)) hb
  exact hc

open KKM.EinsteinPrescribedOneJet (JetOn CompatibleJetOn variationCoordinatesOn)

/-- Coordinates of the actual marked jet relative to the chosen affine origin. -/
noncomputable def smoothFrameParameter {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (g : Coords (Option S) → Mat (Option S)) (p : Coords (Option S)) (lam : ℝ)
    (L : Coords (Option S) ≃L[ℝ] Coords (Option S))
    (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w)
    (V : Set (Coords (Option S))) (ho : IsOpen V) (hp : ∀ x ∈ V, (g x).PosDef)
    (hg : ∀ x ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hp₀ : p ∈ V) (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    (J₀ : JetOn S) (h₀ : CompatibleJetOn lam J₀) :=
  variationCoordinatesOn (ι := S)
    ⟨KKM.EinsteinImageJet.jetAt g ho hp hg p (fun i => L (axis i)) - J₀,
      (smooth_frame_compatible g p lam L hL V ho hp hg hp₀ he).sub h₀⟩

theorem smoothFrameParameter_reconstruct {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (g : Coords (Option S) → Mat (Option S)) (p : Coords (Option S)) (lam : ℝ)
    (L : Coords (Option S) ≃L[ℝ] Coords (Option S))
    (hL : ∀ v w, metricPairing g p (L v) (L w) = v ⬝ᵥ w)
    (V : Set (Coords (Option S))) (ho : IsOpen V) (hp : ∀ x ∈ V, (g x).PosDef)
    (hg : ∀ x ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hp₀ : p ∈ V) (he : ∀ᶠ x in 𝓝 p, einsteinDefect g lam x = 0)
    (J₀ : JetOn S) (h₀ : CompatibleJetOn lam J₀) :
    J₀ + ((variationCoordinatesOn (ι := S)).symm
      (smoothFrameParameter g p lam L hL V ho hp hg hp₀ he J₀ h₀)).val =
      KKM.EinsteinImageJet.jetAt g ho hp hg p (fun i => L (axis i)) := by
  simp only [smoothFrameParameter, ContinuousLinearEquiv.symm_apply_apply]
  exact add_sub_cancel _ _

set_option maxHeartbeats 4000000 in
/-- The local chart of an arbitrary manifold supplies the marked compatible
    jet and its affine parameter, in the prescribed frame. -/
theorem manifold_chart_parameter {M S : Type} [TopologicalSpace M]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (e : PartialHomeomorph M (Coords (Option S))) (p : M) (hp₀ : p ∈ e.source)
    (g : Coords (Option S) → Mat (Option S)) (lam : ℝ)
    (L : Coords (Option S) ≃L[ℝ] Coords (Option S))
    (hL : ∀ v w, metricPairing g (e p) (L v) (L w) = v ⬝ᵥ w)
    (hp : ∀ x ∈ e.target, (g x).PosDef)
    (hg : ∀ x ∈ e.target, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (he : ∀ᶠ x in 𝓝 (e p), einsteinDefect g lam x = 0)
    (J₀ : JetOn S) (h₀ : CompatibleJetOn lam J₀) :
    let j := KKM.EinsteinImageJet.jetAt g e.open_target hp hg (e p) (fun i => L (axis i))
    CompatibleJetOn lam j ∧
      ∃ θ, J₀ + ((variationCoordinatesOn (ι := S)).symm θ).val = j := by
  have hc := smooth_frame_compatible g (e p) lam L hL e.target e.open_target hp hg
    (e.map_source hp₀) he
  exact ⟨hc, smoothFrameParameter g (e p) lam L hL e.target e.open_target hp hg
    (e.map_source hp₀) he J₀ h₀,
    smoothFrameParameter_reconstruct g (e p) lam L hL e.target e.open_target hp hg
      (e.map_source hp₀) he J₀ h₀⟩

/-- Reindexing the hull-test jet gives the same marked curvature tensor
    used in the compatible affine slice. -/
theorem frameJet_reindex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (m : KKM.GaussLemma.MetricConnection E) (x : E)
    (C : E ≃ₗ[ℝ] Coords (KKM.EinsteinJetGeneralDimension.Axis k)) :
    KKM.EinsteinFiveDensity.reindex (KKM.EinsteinJetIncidence.tailIndex k)
      (KKM.GibbonsHawkingFrameJet.frameJet m x C) =
      KKM.EinsteinCurvatureJetTransport.frameConnectionJet m x
        (fun i => C.symm (axis (KKM.EinsteinJetIncidence.tailIndex k i))) := by
  simp only [KKM.GibbonsHawkingFrameJet.frameJet, KKM.EinsteinFiveDensity.reindex,
    KKM.EinsteinCurvatureJetTransport.frameConnectionJet, Equiv.symm_apply_apply]
  rfl

end KKM.GibbonsHawkingFrameCompatibility
#print axioms KKM.GibbonsHawkingFrameCompatibility.normalize_in_frame
#print axioms KKM.GibbonsHawkingFrameCompatibility.exists_reference_in_frame
#print axioms KKM.GibbonsHawkingFrameCompatibility.smooth_frame_compatible
#print axioms KKM.GibbonsHawkingFrameCompatibility.smoothFrameParameter_reconstruct

#print axioms KKM.GibbonsHawkingFrameCompatibility.manifold_chart_parameter

#print axioms KKM.GibbonsHawkingFrameCompatibility.frameJet_reindex
