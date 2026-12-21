import AffineMetricReduction
import ChartRegularity
import InverseNeighborhood
import GenericConnectionTransport

open Filter Set
open scoped Topology Matrix

namespace KKM.HarmonicFinalRegularity

open CoordinateMetricJet ShortGeodesicChart GaussianMetricPullback CoordinateRicci
open AnalyticDirectionalJets CoordinateWeylJoin HarmonicCoordinateChart
open AnalyticCurvatureJets
open AffineMetricReduction

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I
local notation "∞" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

private theorem metric_symbols_smooth (g : X → Mat I) {U : Set X} (hU : IsOpen U)
    (hp : ∀ x ∈ U, (g x).PosDef)
    (hg : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) :
    ContDiffOn ℝ ∞ (metricChristoffel g) U := by
  apply hU.contDiffOn_iff.mpr
  intro x hx
  apply metricChristoffel_contDiffAt_succ (hp x hx)
  intro i j
  simpa using hg x hx i j

omit [DecidableEq I] in
private theorem jacobian_equiv (Q : PartialHomeomorph X X)
    (hq : ContDiffOn ℝ 1 (Q : X → X) Q.source)
    (hi : ContDiffOn ℝ 1 (Q.symm : X → X) Q.target) {x : X} (hx : x ∈ Q.source) :
    ∃ J : X ≃L[ℝ] X, HasFDerivAt (Q : X → X) (J : X →L[ℝ] X) x := by
  have hq' := (hq.contDiffAt (Q.open_source.mem_nhds hx)).differentiableAt (by decide)
  have hi' := (hi.contDiffAt (Q.open_target.mem_nhds (Q.map_source hx))).differentiableAt (by decide)
  have hl := Q.eventually_left_inverse hx
  have hr := Q.eventually_right_inverse (Q.map_source hx)
  have h1 : Function.LeftInverse (fderiv ℝ (Q.symm : X → X) (Q x)) (fderiv ℝ (Q : X → X) x) := by
    have he := ((hi'.hasFDerivAt.comp x hq'.hasFDerivAt).congr_of_eventuallyEq (hl.mono fun _ h => h.symm)).unique
      (hasFDerivAt_id x)
    intro v
    exact congrArg (fun T : X →L[ℝ] X => T v) he
  have h2 : Function.RightInverse (fderiv ℝ (Q.symm : X → X) (Q x)) (fderiv ℝ (Q : X → X) x) := by
    have hq'' : HasFDerivAt (Q : X → X) (fderiv ℝ (Q : X → X) x) (Q.symm (Q x)) := by
      rw [Q.left_inv hx]
      exact hq'.hasFDerivAt
    have he := ((hq''.comp (Q x) hi'.hasFDerivAt).congr_of_eventuallyEq (hr.mono fun _ h => h.symm)).unique
      (hasFDerivAt_id (Q x))
    intro v
    exact congrArg (fun T : X →L[ℝ] X => T v) he
  exact ⟨ContinuousLinearEquiv.equivOfInverse _ _ h1 h2, hq'.hasFDerivAt⟩

set_option maxHeartbeats 3000000 in
/-- Bootstrap the given chart on its fixed source, then its same inverse on the target.
    The metric identity is required on the source, not just at the marked point. -/
theorem smooth_chart (g h : X → Mat I) (Q : PartialHomeomorph X X)
    (hq : ContDiffOn ℝ 3 (Q : X → X) Q.source)
    (hi : ContDiffOn ℝ 1 (Q.symm : X → X) Q.target)
    (gp : ∀ x ∈ Q.target, (g x).PosDef)
    (gs : ∀ x ∈ Q.target, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hp : ∀ x ∈ Q.source, (h x).PosDef)
    (ha : ∀ x ∈ Q.source, ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (he : ∀ x ∈ Q.source, h x = pullback g (Q : X → X) x) :
    ContDiffOn ℝ ∞ (Q : X → X) Q.source ∧
      ContDiffOn ℝ ∞ (Q.symm : X → X) Q.target := by
  let m := coordinateMetricConnection g Q.target Q.open_target gp
    (fun x hx i j => (gs x hx i j).differentiableAt (by simp))
  let n := coordinateMetricConnection h Q.source Q.open_source hp
    (fun x hx i j => (ha x hx i j).differentiableAt)
  have hm (x : X) (hx : x ∈ Q.source) : ∀ᶠ y in 𝓝 x, ∀ v w,
      n.g y v w = m.g (Q y) (fderiv ℝ (Q : X → X) y v) (fderiv ℝ (Q : X → X) y w) := by
    filter_upwards [Q.open_source.mem_nhds hx] with y hy v w
    change metricPairing h y v w = metricPairing g (Q y) _ _
    calc
      metricPairing h y v w = metricPairing (pullback g (Q : X → X)) y v w := by
        simp only [metricPairing_eq_dotProduct, he y hy]
      _ = _ := pairing_pullback _ _ _ _ _
  have hlaw (x : X) (hx : x ∈ Q.source) :
      fderiv ℝ (fderiv ℝ (Q : X → X)) x =
      postB (fderiv ℝ (Q : X → X) x) (metricChristoffel h x) -
        pullB (fderiv ℝ (Q : X → X) x) (metricChristoffel g (Q x)) := by
    obtain ⟨J, hJ⟩ := jacobian_equiv Q (hq.of_le (by decide)) hi hx
    have hq2 := (hq.contDiffAt (Q.open_source.mem_nhds hx)).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
    have hpos : ∀ v : X, v ≠ 0 → 0 < m.g (Q x) v v := by
      intro v hv
      change 0 < metricPairing g (Q x) v v
      simpa only [metricPairing_eq_dotProduct, star_trivial] using (gp _ (Q.map_source hx)).2 v hv
    ext a b i
    have ht := KKM.GenericConnectionTransport.connection_transport m n hx (Q.map_source hx)
      hq2 (by rw [hJ.fderiv]; exact J.surjective) hpos (hm x hx) a b
    have hd : d a (fun y => fderiv ℝ (Q : X → X) y b) x =
        fderiv ℝ (fderiv ℝ (Q : X → X)) x a b := by
      let A := ContinuousLinearMap.apply ℝ X b
      change fderiv ℝ (A ∘ fderiv ℝ (Q : X → X)) x a = _
      rw [(A.hasFDerivAt.comp x
        ((hq2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt).fderiv]
      rfl
    rw [hd] at ht
    have ht' := congrArg (fun v : X => v i) ht
    change _ = _ at ht'
    change fderiv ℝ (fderiv ℝ (Q : X → X)) x a b i =
      (fderiv ℝ (Q : X → X) x (metricChristoffel h x a b)) i -
        (metricChristoffel g (Q x) (fderiv ℝ (Q : X → X) x a)
          (fderiv ℝ (Q : X → X) x b)) i
    change (fderiv ℝ (fderiv ℝ (Q : X → X)) x a b) i +
      (metricChristoffel g (Q x) (fderiv ℝ (Q : X → X) x a)
        (fderiv ℝ (Q : X → X) x b)) i =
      (fderiv ℝ (Q : X → X) x (metricChristoffel h x a b)) i at ht'
    linarith
  have hs := connection_bootstrap Q.open_source
    (metric_symbols_smooth g Q.open_target gp gs)
    (metric_symbols_smooth h Q.open_source hp (fun x hx i j => (ha x hx i j).contDiffAt))
    (hq.of_le (by decide)) (fun x hx => Q.map_source hx) hlaw
  refine ⟨hs, Q.open_target.contDiffOn_iff.mpr ?_⟩
  intro y hy
  obtain ⟨J, hJ⟩ := jacobian_equiv Q (hq.of_le (by decide)) hi (Q.map_target hy)
  obtain ⟨W, hWo, hyW, _, hWs⟩ :=
    smooth_inverse_neighborhood Q hs (Q.map_target hy) J hJ
  exact hWs.contDiffAt (hWo.mem_nhds (by simpa only [Q.right_inv hy] using hyW))

set_option maxHeartbeats 3000000 in
/-- Compose the fixed harmonic chart with the affine frame. This supplies the
    smooth inverse germs and analytic pullback required by the Einstein assembly. -/
theorem original_chart_seam (g h : X → Mat I) (p : X) (L : X ≃L[ℝ] X)
    (Q : PartialHomeomorph X X) (h0 : (0 : X) ∈ Q.source) (hc : Q 0 = 0)
    (hq : ContDiffOn ℝ 3 (Q : X → X) Q.source)
    (hi : ContDiffOn ℝ 1 (Q.symm : X → X) Q.target)
    (gp : ∀ x ∈ Q.target, (g (frameMap p L x)).PosDef)
    (gs : ∀ x ∈ Q.target, ∀ i j,
      ContDiffAt ℝ ∞ (fun y => g y i j) (frameMap p L x))
    (hp : ∀ x ∈ Q.source, (h x).PosDef)
    (ha : ∀ x ∈ Q.source, ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (he : ∀ x ∈ Q.source, h x = pullback (pullback g (frameMap p L)) (Q : X → X) x) :
    ∃ q ψ : X → X, q 0 = p ∧ ψ p = 0 ∧
      ContDiffOn ℝ ∞ q Q.source ∧ ContDiffOn ℝ ∞ ψ (frameInv p L ⁻¹' Q.target) ∧
      ContDiffAt ℝ ∞ q 0 ∧ ContDiffAt ℝ ∞ ψ p ∧
      ψ ∘ q =ᶠ[𝓝 0] id ∧ q ∘ ψ =ᶠ[𝓝 p] id ∧
      ∀ i j, AnalyticAt ℝ (fun x => pullback g q x i j) 0 := by
  have gp' (x : X) (hx : x ∈ Q.target) : (pullback g (frameMap p L) x).PosDef :=
    frameMap_posDef g p L x (gp x hx)
  have gs' (x : X) (hx : x ∈ Q.target) (i j : I) :
      ContDiffAt ℝ ∞ (fun y => pullback g (frameMap p L) y i j) x :=
    frameMap_regular g p L ∞ x (gs x hx) i j
  obtain ⟨hs, ht⟩ := smooth_chart _ h Q hq hi gp' gs' hp ha he
  let q := frameMap p L ∘ (Q : X → X)
  let ψ := (Q.symm : X → X) ∘ frameInv p L
  have ht0 : (0 : X) ∈ Q.target := hc ▸ Q.map_source h0
  have hi0 : Q.symm 0 = 0 := by simpa only [hc] using Q.left_inv h0
  have hip : frameInv p L p = 0 := by simp [frameInv]
  have hp' : frameInv p L ⁻¹' Q.target ∈ 𝓝 p :=
    (frameInv_contDiff p L 1).continuous.continuousAt.tendsto.eventually
      (by simpa only [hip] using Q.open_target.mem_nhds ht0)
  have hqs : ContDiffOn ℝ ∞ q Q.source :=
    (frameMap_contDiff p L ∞).contDiffOn.comp hs (fun _ _ => Set.mem_univ _)
  have hps : ContDiffOn ℝ ∞ ψ (frameInv p L ⁻¹' Q.target) :=
    ht.comp (frameInv_contDiff p L ∞).contDiffOn (fun _ hx => hx)
  have hq0 : q 0 = p := by simp [q, hc, frameMap]
  have hψp : ψ p = 0 := by simp [ψ, hip, hi0]
  have hl : (Q.symm : X → X) ∘ (Q : X → X) =ᶠ[𝓝 0] id := Q.eventually_left_inverse h0
  have hr : (Q : X → X) ∘ (Q.symm : X → X) =ᶠ[𝓝 (Q 0)] id :=
    Q.eventually_right_inverse (Q.map_source h0)
  have hi' := harmonic_inverse_germs p L hl hr
  have ha' (i j : I) : AnalyticAt ℝ (fun x => pullback g q x i j) 0 := by
    apply (ha 0 h0 i j).congr
    filter_upwards [Q.open_source.mem_nhds h0] with x hx
    have hd := (hq.contDiffAt (Q.open_source.mem_nhds hx)).differentiableAt (by decide)
    change h x i j = pullback g (frameMap p L ∘ (Q : X → X)) x i j
    rw [he x hx, harmonic_pullback g p L _ x hd]
  exact ⟨q, ψ, hq0, hψp, hqs, hps,
    hqs.contDiffAt (Q.open_source.mem_nhds h0), hps.contDiffAt hp',
    hi'.1, by simpa only [hc, frameMap, map_zero, add_zero] using hi'.2, ha'⟩

end KKM.HarmonicFinalRegularity

#print axioms KKM.HarmonicFinalRegularity.smooth_chart
#print axioms KKM.HarmonicFinalRegularity.original_chart_seam
