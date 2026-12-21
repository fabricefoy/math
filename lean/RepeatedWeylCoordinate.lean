import SmoothRepeatedWeylFrame
import FrameRefinement
import CubicHullLocalTrap
import EinsteinPolarPaper

open Set Filter
open scoped Topology ContDiff InnerProductSpace Matrix BigOperators

namespace KKM.RepeatedWeylCoordinate

open GaussLemma CoordinateCurvature EinsteinRepeatedJacobi EinsteinWeylFrameDerivative
  ManifoldLength ShortGeodesicChart EinsteinRepeatedAmbientHull MaximizingHullContact
  EinsteinRepeatedWeylHull CubicHullCurvatureOverlap
open GibbonsHawkingFamily (chiralBlock)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isometric curvature intertwiner preserves the Einstein contraction
and every Weyl component in the transported frame. -/
theorem transport_einstein_frame (m n : MetricConnection E) (hdim : Module.finrank ℝ E = 4)
    (x y : E) (J : E ≃L[ℝ] E) (κ : ℝ) (e : I4 → E)
    (hn : n.domain ∈ 𝓝 x) (hng : ContDiffAt ℝ 2 n.g x)
    (hnΓ : DifferentiableAt ℝ n.Γ x) (he : EinsteinFrameAt m κ y e)
    (hm : ∀ a b, n.g x a b = m.g y (J a) (J b))
    (hR : ∀ a b c, riemann m.Γ y (J a) (J b) (J c) = J (riemann n.Γ x a b c)) :
    EinsteinFrameAt n κ x (fun j => J.symm (e j)) ∧
      metricWeylTensor n x (fun j => J.symm (e j)) = metricWeylTensor m y e := by
  let f : I4 → E := fun j => J.symm (e j)
  have hf (j : I4) : J (f j) = e j := J.apply_symm_apply _
  have ho (i j : I4) : n.g x (f i) (f j) = if i = j then 1 else 0 := by
    rw [hm,hf,hf,he.ortho]
  obtain ⟨B,hB,hcoeff⟩ := SmoothMetricFrames.exists_metric_basis (n.g x) hdim ho
  have hframe : WeylJacobiCompression.MetricFrame (n.g x) f := by
    refine ⟨fun j => by simp [ho], fun v => ?_⟩
    simpa only [hB,hcoeff] using Basis.sum_repr B v
  have hRic : WeylJacobiCompression.ricci n.Γ x f = κ • ContinuousLinearMap.id ℝ E := by
    ext v
    apply J.injective
    have hw := DFunLike.congr_fun he.einstein (J v)
    change J (∑ i, riemann n.Γ x v (f i) (f i)) = J (κ • v)
    change (∑ i, riemann m.Γ y (J v) (e i) (e i)) = κ • J v at hw
    rw [map_sum,map_smul,← hw]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hR, hf]
  refine ⟨⟨hn,hng,hnΓ,hframe,ho,hRic⟩,?_⟩
  funext a b c d
  change lowerWeyl (n.g x) n.Γ x f (f a) (f b) (f c) (f d) =
    lowerWeyl (m.g y) m.Γ y e (e a) (e b) (e c) (e d)
  rw [lower_einstein _ _ _ _ hframe κ hRic,lower_einstein _ _ _ _ he.frame κ he.einstein]
  simp only [hm,← hR,hf]

set_option maxHeartbeats 1600000 in
/-- The one-sided repeated-Weyl criterion at an arbitrary original chart
point. The result uses the original minimizing hull and retains the
compatible affine chart in which its initial velocities are orthonormal. -/
theorem ambient_hulls_at_point {ι M : Type} [TopologicalSpace M] [T2Space M]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (G : SmoothRiemannianAtlas ι E M) (i : ι) (p : M) (hp : p ∈ (G.chart i).source)
    (hdim : Module.finrank ℝ E = 4) (κ : ℝ) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 (G.chart i p), EinsteinFrameAt (G.toMetricAtlas.metric i) κ x (e x))
    (he : ∀ j, ContinuousAt (fun x => e x j) (G.chart i p))
    (hminus : ∀ᶠ x in 𝓝 (G.chart i p), ∀ j k,
      chiralBlock (metricWeylTensor (G.toMetricAtlas.metric i) x (e x)) (-1) (-1) j k = 0)
    (hspec : ∀ᶠ x in 𝓝 (G.chart i p),
      positiveWeylBlock (G.toMetricAtlas.metric i) e x ≠ 0 ∧
      ¬ EinsteinPolarClassification.SimpleSpectrum (positiveWeylBlock (G.toMetricAtlas.metric i) e x))
    (hcrit : fderiv ℝ (fun x =>
      Real.log (blockNorm (positiveWeylBlock (G.toMetricAtlas.metric i) e x)) / 3) (G.chart i p) ≠ 0) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement G.toMetricAtlas B)
      (q : PartialHomeomorph E E) (L : E ≃L[ℝ] E),
      let j := Sum.inr (α := ι) p
      B.chart j = (G.chart i).trans q.symm ∧ (∀ x, q x = L x + G.chart i p) ∧
      (0 : E) ∈ (B.chart j).target ∧ (B.chart j).symm 0 = p ∧
      (∀ a b, (G.toMetricAtlas.metric i).g (G.chart i p) (L a) (L b) = ⟪a,b⟫_ℝ) ∧
      ∃ (g : ShortExponential (christoffelAcceleration (B.metric j).Γ) (0 : E)) (u v : E),
        OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
          let H := hull G.toMetricAtlas ((B.chart j).symm '' corner g r u v)
          IsCompact (closure H) ∧ ¬ IsClosed H ∧
            ∃ z ∈ closure H, z ∉ H ∧
            ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
              ∀ D : AffineChord G.toMetricAtlas a b, D.Minimizing →
                ∀ t ∈ Ioo 0 (1 : ℝ), D.pos t ≠ z := by
  let A := G.toMetricAtlas
  let m := A.metric i
  let z := A.chart i p
  let j := Sum.inr (α := ι) p
  have htr (j k : ι) (x : E) (hx : x ∈ (A.chart j).target)
      (hy : (A.chart j).symm x ∈ (A.chart k).source) :
      ContDiffAt ℝ 3 (A.chart k ∘ (A.chart j).symm) x :=
    (G.transition j k x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΓm (x : E) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ ∞ m.Γ x :=
    CubicHullLocalTrap.smooth_atlas_connection G i x hx
  obtain ⟨B,R,hpB,hj0,hn0,hΓn,q,hBj,_,_,hqT,L,hL⟩ :=
    FrameRefinement.exists_normalized_refinement_affine A htr i p hp
      (fun x hx => hΓm x (A.domain i ▸ hx))
  let n := B.metric j
  let k := R.oldIndex i
  have hmk : B.metric k = m := R.metric_eq i
  have hck : B.chart k = A.chart i := R.chart_eq i
  have h0 : (0 : E) ∈ (B.chart j).target := hj0 ▸ (B.chart j).map_source hpB
  have hcenter : (B.chart j).symm 0 = p := hj0 ▸ (B.chart j).left_inv hpB
  have hnD (x : E) (hx : x ∈ (B.chart j).target) : n.domain ∈ 𝓝 x :=
    B.domain j ▸ (B.chart j).open_target.mem_nhds hx
  have hbase (x : E) (hx : x ∈ (B.chart j).target) : x ∈ q.source := by
    rw [hBj] at hx
    exact hx.1
  have hold (x : E) (hx : x ∈ (B.chart j).target) :
      (B.chart j).symm x ∈ (B.chart k).source := by
    rw [hBj,hck]
    change (A.chart i).symm (q x) ∈ (A.chart i).source
    exact (A.chart i).map_target (hqT (q.map_source (hbase x hx)))
  have htq (x : E) (hx : x ∈ (B.chart j).target) :
      (B.chart k ∘ (B.chart j).symm) x = q x := by
    rw [hck,hBj]
    change A.chart i ((A.chart i).symm (q x)) = q x
    exact (A.chart i).right_inv (hqT (q.map_source (hbase x hx)))
  have hql (x : E) : HasFDerivAt q L.toContinuousLinearMap x := by
    exact (L.toContinuousLinearMap.hasFDerivAt.add_const z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => hL y)
  have hDL (x : E) (hx : x ∈ (B.chart j).target) :
      fderiv ℝ (B.chart k ∘ (B.chart j).symm) x = L.toContinuousLinearMap := by
    rw [← (hql x).fderiv]
    have heq : (B.chart k ∘ (B.chart j).symm) =ᶠ[𝓝 x] (q : E → E) :=
      eventually_of_mem ((B.chart j).open_target.mem_nhds hx) htq
    exact heq.fderiv_eq
  have hmetric (x : E) (hx : x ∈ (B.chart j).target) (a b : E) :
      n.g x a b = m.g (q x) (L a) (L b) := by
    have h := B.overlap j k x hx (hold x hx) a b
    change (B.metric k).g ((B.chart k ∘ (B.chart j).symm) x)
      (fderiv ℝ (B.chart k ∘ (B.chart j).symm) x a)
      (fderiv ℝ (B.chart k ∘ (B.chart j).symm) x b) = n.g x a b at h
    rw [hmk,htq x hx,hDL x hx] at h
    exact h.symm
  have hcurv (x : E) (hx : x ∈ (B.chart j).target) (a b c : E) :
      riemann m.Γ (q x) (L a) (L b) (L c) = L (riemann n.Γ x a b c) := by
    have hₙ := (hΓn x (B.domain j ▸ hx)).differentiableAt (by simp)
    have hₘ : DifferentiableAt ℝ (B.metric k).Γ ((B.chart k ∘ (B.chart j).symm) x) := by
      rw [hmk,htq x hx]
      exact (hΓm _ (hqT (q.map_source (hbase x hx)))).differentiableAt (by simp)
    have ht : ContDiffAt ℝ 3 (B.chart k ∘ (B.chart j).symm) x := by
      have hh : ContDiffAt ℝ 3 q x := by
        simp only [show (q : E → E) = fun x => L x + z from funext hL]
        exact L.toContinuousLinearMap.contDiff.contDiffAt.add contDiffAt_const
      exact hh.congr_of_eventuallyEq (eventually_of_mem ((B.chart j).open_target.mem_nhds hx) htq)
    have hh := riemann_overlap B hx (hold x hx) ht hₙ hₘ a b c
    dsimp only at hh
    rw [hmk,htq x hx,hDL x hx] at hh
    exact hh
  have hq0 : q 0 = z := by rw [hL]; simp [z]
  have hqc (x : E) : ContDiffAt ℝ ∞ q x := by
    rw [show (q : E → E) = fun x => L x + z from funext hL]
    exact L.toContinuousLinearMap.contDiff.contDiffAt.add contDiffAt_const
  have hg (x : E) (hx : x ∈ (B.chart j).target) : ContDiffAt ℝ ∞ n.g x := by
    have hm0 : ContDiffAt ℝ ∞ (m.g ∘ q) x :=
      (G.g_smooth i (q x) (hqT (q.map_source (hbase x hx)))).comp x (hqc x)
    let T := ((ContinuousLinearMap.compL ℝ E E ℝ).flip L.toContinuousLinearMap)
    have hT : ContDiffAt ℝ ∞ (fun _ : E => T) x := contDiffAt_const
    have hL' : ContDiffAt ℝ ∞ (fun _ : E => L.toContinuousLinearMap) x := contDiffAt_const
    refine ((hT.clm_comp hm0).clm_comp hL').congr_of_eventuallyEq ?_
    filter_upwards [(B.chart j).open_target.mem_nhds hx] with y hy
    ext a b
    exact hmetric y hy a b
  let f (x : E) (j : I4) := L.symm (e (q x) j)
  have hf (j : I4) : ContinuousAt (fun x => f x j) (0 : E) :=
    L.symm.continuous.continuousAt.comp ((he j).comp_of_eq (hqc _).continuousAt hq0)
  have hqE : Tendsto q (𝓝 (0 : E)) (𝓝 z) := by
    rw [← hq0]
    exact (hqc 0).continuousAt.tendsto
  have htens : ∀ᶠ x in 𝓝 (0 : E), EinsteinFrameAt n κ x (f x) ∧
      metricWeylTensor n x (f x) = metricWeylTensor m (q x) (e (q x)) := by
    have hE' : ∀ᶠ x in 𝓝 (0 : E), EinsteinFrameAt m κ (q x) (e (q x)) :=
      hqE.eventually hE
    filter_upwards [(B.chart j).open_target.mem_nhds h0,hE'] with x hx he'
    exact transport_einstein_frame m n hdim x (q x) L κ (e (q x))
      (hnD x hx) ((hg x hx).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hΓn x (B.domain j ▸ hx)).differentiableAt (by simp)) he'
      (hmetric x hx) (hcurv x hx)
  have hmf : ∀ᶠ x in 𝓝 (0 : E), ∀ a b,
      chiralBlock (metricWeylTensor n x (f x)) (-1) (-1) a b = 0 := by
    filter_upwards [htens,hqE.eventually hminus] with x hx hm
    simpa only [hx.2] using hm
  have hrm : ∀ᶠ x in 𝓝 z, ∃ (u : I3 → ℝ) (d : ℝ), u ⬝ᵥ u = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m e x = repeatedBlock u (2*d/3) (-d/3) := by
    filter_upwards [hE,hspec] with x hx hs
    have hE' := EinsteinPolarMetric.actual_einstein m hx
    have hW : EinsteinPolarClassification.positiveBlock
        (EinsteinPolarMetric.frameRiemann m x (e x)) κ = positiveWeylBlock m e x := by
      rw [EinsteinPolarClassification.positiveBlock,EinsteinPolarMetric.actual_weyl m hx]
      rfl
    rw [← hW] at hs ⊢
    exact EinsteinPolarPaper.positive_repeated_block hE' hs.1 hs.2
  have hrf : ∀ᶠ x in 𝓝 (0 : E), ∃ (u : I3 → ℝ) (d : ℝ), u ⬝ᵥ u = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock n f x = repeatedBlock u (2*d/3) (-d/3) := by
    filter_upwards [htens,hqE.eventually hrm] with x hx hr
    simpa only [positiveWeylBlock,hx.2] using hr
  let F := fun x => Real.log (blockNorm (positiveWeylBlock m e x)) / 3
  have hFn : (fun x => Real.log (blockNorm (positiveWeylBlock n f x)) / 3) =ᶠ[𝓝 0] F ∘ q := by
    filter_upwards [htens] with x hx
    simp only [positiveWeylBlock,Function.comp_def,F,hx.2]
  have hFd : DifferentiableAt ℝ F z := Classical.not_not.mp
    (fun hbad => hcrit (fderiv_zero_of_not_differentiableAt hbad))
  have hD : fderiv ℝ (F ∘ q) 0 = (fderiv ℝ F z).comp L.toContinuousLinearMap := by
    have hh : HasFDerivAt F (fderiv ℝ F z) (q 0) := hq0 ▸ hFd.hasFDerivAt
    exact (hh.comp 0 (hql 0)).fderiv
  have hcrit' : fderiv ℝ (fun x => Real.log (blockNorm (positiveWeylBlock n f x)) / 3) 0 ≠ 0 := by
    rw [hFn.fderiv_eq,hD]
    intro hb
    apply hcrit
    ext w
    have hh := DFunLike.congr_fun hb (L.symm w)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
      ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] using hh
  have hnΓ' : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 3 n.Γ x :=
    eventually_of_mem ((B.chart j).open_target.mem_nhds h0)
      (fun x hx => (hΓn x (B.domain j ▸ hx)).of_le (WithTop.coe_le_coe.mpr le_top))
  have hnΓon : ContinuousOn n.Γ n.domain :=
    fun x hx => (hΓn x hx).continuousAt.continuousWithinAt
  obtain ⟨g,u,v,huv,hh⟩ := SmoothRepeatedWeylFrame.ambient_hulls_of_continuous_reference B j
    hdim κ f (eventually_of_mem ((B.chart j).open_target.mem_nhds h0) hg) hnΓ' hnΓon
    hn0 (htens.mono fun _ h => h.1) hf hmf hrf hcrit'
  refine ⟨B,R,q,L,hBj,hL,h0,hcenter,?_,g,u,v,huv,?_⟩
  · intro a b
    have heq := (hmetric 0 h0 a b).symm
    rw [hq0] at heq
    exact heq.trans (hn0 a b)
  filter_upwards [hh] with r hh'
  dsimp only at hh' ⊢
  let S := (B.chart j).symm '' corner g r u v
  have hH := R.hull_eq S
  obtain ⟨hc,ho,y,hy,hyn,hsep⟩ := hh'
  rw [hH]
  refine ⟨hc,ho,y,hy,hyn,?_⟩
  intro a ha b hb hab D hD t ht
  obtain ⟨C,hC,heq,_⟩ := (R.minimizing_iff D.pos D.length).mp ⟨D,hD,rfl,rfl⟩
  simpa only [heq] using hsep a ha b hb hab C hC t ht

#print axioms transport_einstein_frame
#print axioms ambient_hulls_at_point

end KKM.RepeatedWeylCoordinate
