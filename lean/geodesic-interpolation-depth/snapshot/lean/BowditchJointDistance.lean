import BowditchJointEndpoint
import BowditchLineVariation

/-! Joint smoothness of squared distance in the constructed atlas. -/

open Filter Metric Real Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.BowditchJointEndpoint

open CartanHadamardTrajectory CartanHadamardGlobalFlow CartanHadamardNormalAtlas
  ManifoldLength InterpolationRauch

noncomputable section

variable {ι E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
  (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hn : OriginalNonpositive A)
  (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

omit [FiniteDimensional ℝ E] [CompleteSpace X] [SimplyConnectedSpace X] in
private theorem gamma_one
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (j : ι) (x : E) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 1 (A.metric j).Γ x :=
  (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)

omit [FiniteDimensional ℝ E] [CompleteSpace X] [SimplyConnectedSpace X] in
private theorem gamma_two
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (j : ι) (x : E) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 2 (A.metric j).Γ x :=
  (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)

local notation "hΓ₁" => (gamma_one A hΓ)
local notation "hΓ₂" => (gamma_two A hΓ)

include hs hn in
/-- Raw velocities in any starting chart, using an orthonormal frame
only to apply the global normal chart construction. -/
theorem exists_exponentialChart_in (p : X) (i : ι) (hp : p ∈ (A.chart i).source) :
    ∃ (G : ExponentialChart A p) (e : E ≃L[ℝ] E),
      (∀ u v, (A.metric i).g (A.chart i p) (e u) (e v) = ⟪u,v⟫_ℝ) ∧
      ∀ u, G.chart.chart.symm u = exponential hd hΓ₁ p i hp (e u) := by
  let γ := fun u => geodesic hd hΓ₁ p i hp u
  have hgeo (u : E) := geodesic_spec hd hΓ₁ p i hp u
  let m := A.metric i
  let y := A.chart i p
  have hy : y ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
  obtain ⟨e,he⟩ := CurvedNormalChart.exists_metric_frame (m.g y) (m.symmetric y hy)
    (A.positive i y ((A.chart i).map_source hp))
  have hloc (u : E) : ∃ L, ∀ t ∈ Icc 0 1, LocalGeodesic A (γ u) t L :=
    ⟨_,fun t ht => (hgeo u).2.2 t ht.1⟩
  obtain ⟨hc,hreg⟩ := endpoint_regular_of_geodesicPaths A hp (fun u => (hgeo u).1)
    (fun u => (hgeo u).2.1) hΓ hs hn hloc
  let f := fun u => γ u 1
  let ζ := fun u => γ (e u)
  have hzero : ζ 0 1 = p := by
    change exponential hd hΓ₁ p i hp (e 0) = p
    rw [map_zero,exponential_zero]
  have hreg' (j : ι) (u : E) (hu : ζ u 1 ∈ (A.chart j).source) :
      ContDiffAt ℝ ∞ (A.chart j ∘ fun u => ζ u 1) u :=
    (hreg j (e u) hu).1.comp u e.contDiff.contDiffAt
  have hbound (j : ι) (u : E) (hu : ζ u 1 ∈ (A.chart j).source) (w : E) :
      ‖w‖ ≤ sqrt ((A.metric j).g (A.chart j (ζ u 1))
        (fderiv ℝ (A.chart j ∘ fun u => ζ u 1) u w)
        (fderiv ℝ (A.chart j ∘ fun u => ζ u 1) u w)) := by
    have H := (hreg j (e u) hu).2 (e w)
    have hD := ((((hreg j (e u) hu).1.differentiableAt (by simp)).hasFDerivAt.comp u
      e.toContinuousLinearMap.hasFDerivAt)).fderiv
    change fderiv ℝ (A.chart j ∘ f ∘ e) u =
      (fderiv ℝ (A.chart j ∘ f) (e u)).comp e.toContinuousLinearMap at hD
    rw [he,real_inner_self_eq_norm_sq,sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at H
    change ‖w‖ ≤ sqrt ((A.metric j).g (A.chart j (f (e u)))
      (fderiv ℝ (A.chart j ∘ f ∘ e) u w) (fderiv ℝ (A.chart j ∘ f ∘ e) u w))
    rw [hD]
    exact H
  have hscale (u : E) (t : ℝ) (ht : 0 ≤ t) : ζ (t • u) 1 = ζ u t := by
    change exponential hd hΓ₁ p i hp (e (t • u)) = geodesic hd hΓ₁ p i hp (e u) t
    rw [map_smul,exponential_smul _ _ _ _ _ _ ht]
  have hvel (u : E) : HasDerivWithinAt (fun t => A.chart i (ζ u t)) (e u) (Ici 0) 0 := by
    let x := γ (e u)
    have hx0 : x 0 = p := (hgeo (e u)).1
    have h₀ : x 0 ∈ (A.chart i).source := hx0.symm ▸ hp
    have hx := (hgeo (e u)).2.2 0 left_mem_Ici
    obtain ⟨z,hz⟩ := hx.in_chart i h₀
    have hD := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hz.self_of_nhds.2.2.1
    have heq : (fun t => A.chart i (x t)) =ᶠ[𝓝 (0:ℝ)] fun t => (z t).1 :=
      hz.mono fun _ ht => ht.2.1.symm
    have hD' := hD.congr_of_eventuallyEq heq
    have hw := congrArg Prod.snd (hgeo (e u)).2.1
    change deriv (fun t => A.chart i (x t)) 0 = e u at hw
    rw [hD'.deriv] at hw
    exact hw ▸ hD'.hasDerivWithinAt
  let G := exponentialChart_of_geodesicPaths A ζ hp e
    (fun j x hx => (hΓ j x hx).continuousAt) he hzero (hc.comp e.continuous)
    hreg' hbound (fun u t ht => ⟨_,(hgeo (e u)).2.2 t ht.le⟩) hscale hvel
  refine ⟨G,e,he,?_⟩
  intro u
  letI := locPathConnectedSpace_of_atlas A
  unfold G exponentialChart_of_geodesicPaths ExponentialChart.ofEndpoint
  exact congrFun (CartanHadamardAtlas.homeomorph_of_atlas_expansion_coe
    A (hc.comp e.continuous) 0 hreg' hbound) u

include hs hn hg in
/-- Every exponential from a tangent phase in an original chart has the
distance prescribed by its initial speed. -/
theorem initial_exponential_dist_sq (i : ι) (p : X) (hp : p ∈ (A.chart i).source) (v : E) :
    dist (exponential hd hΓ₁ p i hp v) p^2 = (A.metric i).g (A.chart i p) v v := by
  classical
  obtain ⟨G,e,he,hG⟩ := exists_exponentialChart_in A hs hΓ hn hd p i hp
  let H (q : X) := if h : p = q then h ▸ G else constructedExponentialChart A hs hΓ hn hd q
  have hHp : H p = G := dif_pos rfl
  let B := extend hs (fun q => (H q).chart)
  have hdata := normalAtlasData hs H hg hΓ₂ hd p
  let z := exponential hd hΓ₁ p i hp v
  have heq : (B.chart (Sum.inr p)).symm (e.symm v) = z := by
    change (H p).chart.chart.symm (e.symm v) = z
    rw [hHp,hG,e.apply_symm_apply]
  have hz := (B.chart (Sum.inr p)).right_inv (show e.symm v ∈ (B.chart (Sum.inr p)).target from
    hdata.target.symm ▸ mem_univ _)
  rw [heq] at hz
  have hRad := hdata.radialDistance z
  rw [hz,show (B.chart (Sum.inr p)).symm 0 = p from (H p).center,dist_comm p z] at hRad
  rw [← hRad,← real_inner_self_eq_norm_sq,← he,e.apply_symm_apply]

include hs hn hd hΓ in
/-- Invert the time-one endpoint map while retaining the starting coordinate. -/
theorem joint_endpoint_phase (i j : ι) {x y : E}
    (hx : x ∈ (A.chart i).target) (hy : y ∈ (A.chart j).target) :
    ∃ I : E × E → E × E, ContDiffAt ℝ ∞ I (x,y) ∧
      (∀ᶠ w in 𝓝 (x,y), (I w).1 = w.1 ∧
        ∀ hw : (I w).1 ∈ (A.chart i).target,
          exponential hd hΓ₁ ((A.chart i).symm (I w).1) i ((A.chart i).map_target hw)
            (I w).2 = (A.chart j).symm w.2) := by
  classical
  let p := (A.chart i).symm x
  let q := (A.chart j).symm y
  have hp : p ∈ (A.chart i).source := (A.chart i).map_target hx
  have hq : q ∈ (A.chart j).source := (A.chart j).map_target hy
  obtain ⟨G,e,_,hG⟩ := exists_exponentialChart_in A hs hΓ hn hd p i hp
  let v := e (G.chart.chart q)
  let z : E × E := (x,v)
  have hqG : q ∈ G.chart.chart.source := G.source.symm ▸ mem_univ _
  have hv : exponential hd hΓ₁ p i hp v = q :=
    (hG (G.chart.chart q)).symm.trans (G.chart.chart.left_inv hqG)
  let fall := geodesic hd hΓ₁ p i hp v
  let γ := initialChartPath A hd hΓ₁ i fall
  have hγ : γ z 1 = q := by simpa only [γ,initialChartPath,z,dif_pos hx] using hv
  have hj : γ z 1 ∈ (A.chart j).source := hγ.symm ▸ hq
  obtain ⟨hne,hjoint⟩ := joint_endpoint_smooth A hd hs hΓ (i := i) (j := j) (z := z) hx hj
  let f (w : E × E) := A.chart j (γ w 1)
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_fst.comp z hjoint
  let D := fderiv ℝ f z
  have hD : HasFDerivAt f D z := (hf.differentiableAt (by simp)).hasFDerivAt
  let A₀ := D.comp (ContinuousLinearMap.inl ℝ E E)
  let B₀ := D.comp (ContinuousLinearMap.inr ℝ E E)
  let γ₀ := fun w => geodesic hd hΓ₁ p i hp w
  have hgeo (w : E) := geodesic_spec hd hΓ₁ p i hp w
  obtain ⟨_,hreg⟩ := endpoint_regular_of_geodesicPaths A hp (fun u => (hgeo u).1)
    (fun u => (hgeo u).2.1) hΓ hs hn (fun u => ⟨_,fun t ht => (hgeo u).2.2 t ht.1⟩)
  have hf₀ : ∀ w, f (x,w) = A.chart j (γ₀ w 1) := by
    intro w
    simp [f,γ,initialChartPath,hx,γ₀,p]
  have Hvert : B₀ = fderiv ℝ (A.chart j ∘ (fun w => γ₀ w 1)) v := by
    have hpair : HasFDerivAt (fun w : E => (x,w)) (ContinuousLinearMap.inr ℝ E E) v := by
      convert (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v) using 1
    have hh := (hD.comp v hpair).fderiv
    change fderiv ℝ (fun w => f (x,w)) v = B₀ at hh
    rw [show (fun w => f (x,w)) = A.chart j ∘ (fun w => γ₀ w 1) from funext hf₀] at hh
    exact hh.symm
  have hk : LinearMap.ker B₀.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have hq' : exponential hd hΓ₁ p i hp v ∈ (A.chart j).source := hv.symm ▸ hq
    have hb := (hreg j v hq').2 w
    change B₀ w = 0 at hw
    rw [← Hvert,hw] at hb
    simp only [map_zero,ContinuousLinearMap.zero_apply,Real.sqrt_zero] at hb
    by_contra! hw'
    exact (not_lt_of_ge hb) (sqrt_pos.mpr (A.positive i _ ((A.chart i).map_source hp) _ hw'))
  let B := (LinearEquiv.ofBijective B₀.toLinearMap ⟨LinearMap.ker_eq_bot.mp hk,
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)⟩).toContinuousLinearEquiv
  let T (w : E × E) := (w.1,f w)
  let Dt := (ContinuousLinearEquiv.refl ℝ E).skewProd B A₀
  have HT : ContDiffAt ℝ ∞ T z := contDiffAt_fst.prodMk hf
  have hdT : HasFDerivAt T (Dt : E × E →L[ℝ] E × E) z := by
    have hdEq : (Dt : E × E →L[ℝ] E × E) = (ContinuousLinearMap.fst ℝ E E).prod D := by
      apply ContinuousLinearMap.ext
      intro w
      apply Prod.ext
      · rfl
      · have he : D w = D (w.1,0)+D (0,w.2) := by
          rw [← map_add]
          congr 1
          simp
        change B₀ w.2 + A₀ w.1 = D w
        rw [he,add_comm]
        rfl
    rw [hdEq]
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk hD
  let I := HT.toPartialHomeomorph T hdT (by simp)
  have hTz : T z = (x,y) := by
    change (x,A.chart j (γ z 1)) = (x,y)
    rw [hγ,show A.chart j q = y from (A.chart j).right_inv hy]
  have hi : ContDiffAt ℝ ∞ I.symm (x,y) := by
    rw [← hTz]
    exact HT.to_localInverse hdT (by simp)
  have hi₀ : I.symm (x,y) = z := by rw [← hTz]; exact HT.localInverse_apply_image hdT (by simp)
  have hiN : ∀ᶠ w in 𝓝 (x,y), T (I.symm w) = w := by
    have h := HT.image_mem_toPartialHomeomorph_target hdT (by simp)
    rw [hTz] at h
    filter_upwards [I.open_target.mem_nhds h] with w hw
    exact I.right_inv hw
  have hiT : ∀ᶠ w in 𝓝 (x,y), γ (I.symm w) 1 ∈ (A.chart j).source := by
    have ht : Tendsto I.symm (𝓝 (x,y)) (𝓝 z) := hi₀ ▸ hi.continuousAt
    exact ht.eventually hne
  refine ⟨I.symm,hi,?_⟩
  filter_upwards [hiN,hiT] with w h₁ h₂
  refine ⟨show (T (I.symm w)).1 = w.1 from congrArg Prod.fst h₁,fun hw => ?_⟩
  have hh : A.chart j (γ (I.symm w) 1) = w.2 := congrArg Prod.snd h₁
  have he : γ (I.symm w) 1 = (A.chart j).symm w.2 := by
    rw [← hh,(A.chart j).left_inv h₂]
  simpa only [γ,initialChartPath,dif_pos hw,exponential] using he

include hs hn hg hd hΓ in
/-- Squared distance in arbitrary starting and ending coordinate charts. -/
theorem joint_squared_distance_contDiffAt (i j : ι) {x y : E}
    (hx : x ∈ (A.chart i).target) (hy : y ∈ (A.chart j).target) :
    ContDiffAt ℝ 2 (fun z : E × E => dist ((A.chart i).symm z.1) ((A.chart j).symm z.2)^2) (x,y) := by
  obtain ⟨I,hi,hI⟩ := joint_endpoint_phase A hs hΓ hn hd i j hx hy
  have he : (I (x,y)).1 = x := hI.self_of_nhds.1
  have hEnergy : (fun w : E × E => dist ((A.chart i).symm w.1) ((A.chart j).symm w.2)^2)
      =ᶠ[𝓝 (x,y)] (fun w => (A.metric i).g (I w).1 (I w).2 (I w).2) := by
    filter_upwards [hI,continuous_fst.continuousAt ((A.chart i).open_target.mem_nhds hx)]
      with w hw ht
    have h₂ : (I w).1 ∈ (A.chart i).target := hw.1.symm ▸ ht
    have H := initial_exponential_dist_sq A hs hg hΓ hn hd i ((A.chart i).symm (I w).1)
      ((A.chart i).map_target h₂) (I w).2
    rw [hw.2 h₂,(A.chart i).right_inv h₂,hw.1,dist_comm] at H
    simpa only [hw.1] using H
  have hi₂ : ContDiffAt ℝ 2 I (x,y) := hi.of_le (WithTop.coe_le_coe.mpr le_top)
  have hIt : (I (x,y)).1 ∈ (A.chart i).target := he.symm ▸ hx
  have hg₂ := (hg i _ hIt).comp (x,y) (contDiffAt_fst.comp _ hi₂)
  have hv₂ := contDiffAt_snd.comp (x,y) hi₂
  exact ((hg₂.clm_apply hv₂).clm_apply hv₂).congr_of_eventuallyEq hEnergy

end
end KKM.BowditchJointEndpoint
