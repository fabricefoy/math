import CartanHadamardSmoothDependence
import CartanHadamardNormalAtlas
import CartanHadamardGlobalFlow
import MetricOrthonormalFrame

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.CartanHadamardNormalAtlas

open ManifoldLength GaussLemma CartanHadamardTrajectory
open CartanHadamardSmoothDependence JacobiChartChange

noncomputable section

variable {X E ι : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [SimplyConnectedSpace X]

/-- Turn the actual time-one endpoints of the geodesics into an atlas chart.
The radial connection identity and metric normalization follow from the
time scaling and the initial velocities of the geodesics. -/
def exponentialChart_of_geodesicPaths (A : MetricAtlas ι E X) {p : X}
    (γ : E → ℝ → X) {i₀ : ι} (hp : p ∈ (A.chart i₀).source) (e : E ≃L[ℝ] E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContinuousAt (A.metric i).Γ x)
    (he : ∀ v w, (A.metric i₀).g (A.chart i₀ p) (e v) (e w) = ⟪v,w⟫_ℝ)
    (hzero : γ 0 1 = p)
    (hc : Continuous (fun v => γ v 1))
    (hf : ∀ i v, γ v 1 ∈ (A.chart i).source →
      ContDiffAt ℝ ∞ (A.chart i ∘ (fun w => γ w 1)) v)
    (hexp : ∀ i v, γ v 1 ∈ (A.chart i).source → ∀ w,
      ‖w‖ ≤ Real.sqrt ((A.metric i).g (A.chart i (γ v 1))
        (fderiv ℝ (A.chart i ∘ (fun u => γ u 1)) v w)
        (fderiv ℝ (A.chart i ∘ (fun u => γ u 1)) v w)))
    (hlocal : ∀ v t, 0 < t → ∃ L, LocalGeodesic A (γ v) t L)
    (hscale : ∀ (v : E) (t : ℝ), 0 ≤ t → γ (t • v) 1 = γ v t)
    (hvel : ∀ v, HasDerivWithinAt (fun t => (A.chart i₀) (γ v t)) (e v) (Ici 0) 0) :
    ExponentialChart A p := by
  let f : E → X := fun v => γ v 1
  have hf₀ : f 0 = p := hzero
  have hp₀ : f 0 ∈ (A.chart i₀).source := hf₀.symm ▸ hp
  have hdiff := (hf i₀ 0 hp₀).differentiableAt (by simp)
  refine ExponentialChart.ofEndpoint A (exp := f) hc hzero hf hexp ?_ ?_
  · intro i hi v w
    let q := A.chart i₀ ∘ f
    have hD (u : E) : fderiv ℝ q 0 u = e u := by
      apply endpoint_differential_at_center hdiff u (e u)
      have heq (s : ℝ) (hs : s ∈ Ici 0) : (A.chart i₀) (γ u s) = q (s • u) :=
        congrArg (A.chart i₀) (hscale u s hs).symm
      exact (hvel u).congr (fun s hs => (heq s hs).symm) (heq 0 left_mem_Ici).symm
    have hpair := endpoint_pairing_invariant A (f := f) (x := 0) hc.continuousAt hp₀
      (hf₀.symm ▸ hi) hdiff v w
    change (A.metric i).g (A.chart i (f 0)) (fderiv ℝ (A.chart i ∘ f) 0 v)
      (fderiv ℝ (A.chart i ∘ f) 0 w) = ⟪v,w⟫_ℝ
    rw [← hpair, hD v, hD w, hf₀]
    exact he v w
  · intro i
    let U := f ⁻¹' (A.chart i).source
    let q : E → E := A.chart i ∘ f
    have hU : IsOpen U := (A.chart i).open_source.preimage hc
    have hq (x : E) (hx : x ∈ U) : ContDiffAt ℝ 3 q x :=
      (hf i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
    have hΓ' (x : E) (hx : x ∈ U) : ContinuousAt (A.metric i).Γ (q x) :=
      hΓ i _ ((A.chart i).map_source hx)
    apply ray_identity_of_positive (A.metric i) q hU hq hΓ'
    intro t v ht htv
    obtain ⟨L, hl⟩ := hlocal v t ht
    have hi : γ v t ∈ (A.chart i).source := hscale v t ht.le ▸ htv
    obtain ⟨z,hz⟩ := hl.in_chart i hi
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hz
    let V := ball t δ ∩ Ioi 0
    have htV : t ∈ V := ⟨mem_ball_self hδ,ht⟩
    have hpos (s : ℝ) (hsv : s ∈ V) : (z s).1 = q (s • v) := by
      change (z s).1 = (A.chart i) (γ (s • v) 1)
      rw [hscale v s hsv.2.le]
      exact (hs hsv.1).2.1
    have hin (s : ℝ) (hsv : s ∈ V) : s • v ∈ U := by
      change γ (s • v) 1 ∈ (A.chart i).source
      rw [hscale v s hsv.2.le]
      exact (hs hsv.1).1
    exact ray_identity_of_phase (A.metric i) q v (isOpen_ball.inter isOpen_Ioi) htV z
      (fun s hsv => (hq _ (hin s hsv)).of_le (by decide))
      hpos (fun _ hsv => (hs hsv.1).2.2.1)

#print axioms exponentialChart_of_geodesicPaths

omit [SimplyConnectedSpace X] in
/-- Smooth dependence and the Jacobi lower bound for a family of geodesics
parametrized by the initial velocity in the starting chart. -/
theorem endpoint_regular_of_geodesicPaths (A : MetricAtlas ι E X)
    {γ : E → ℝ → X} {p : X} {i₀ : ι}
    (hp : p ∈ (A.chart i₀).source) (hzero : ∀ u, γ u 0 = p)
    (hinit : ∀ u, chartPhase A i₀ (γ u) 0 = (A.chart i₀ p,u))
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hs : SmoothTransitions A)
    (hn : ∀ i x, x ∈ (A.chart i).target → ∀ u w : E, (A.metric i).g x
      (CovariantJacobi.curvature (A.metric i).Γ x u w) w ≤ 0)
    (hloc : ∀ u, ∃ L, ∀ t ∈ Icc 0 1, LocalGeodesic A (γ u) t L) :
    let f := fun u => γ u 1
    Continuous f ∧ ∀ i v, f v ∈ (A.chart i).source →
      ContDiffAt ℝ ∞ (A.chart i ∘ f) v ∧ ∀ w : E,
        Real.sqrt ((A.metric i₀).g (A.chart i₀ p) w w) ≤
          Real.sqrt ((A.metric i).g (A.chart i (f v))
            (fderiv ℝ (A.chart i ∘ f) v w) (fderiv ℝ (A.chart i ∘ f) v w)) := by
  let f := fun u => γ u 1
  have atPoint (v : E) : ContinuousAt f v ∧ ∀ i, f v ∈ (A.chart i).source →
      ContDiffAt ℝ ∞ (A.chart i ∘ f) v ∧ ∀ w : E,
        Real.sqrt ((A.metric i₀).g (A.chart i₀ p) w w) ≤
          Real.sqrt ((A.metric i).g (A.chart i (f v))
            (fderiv ℝ (A.chart i ∘ f) v w) (fderiv ℝ (A.chart i ∘ f) v w)) := by
    obtain ⟨n,time,hm,h0,h1,Q,hQ₀,hjoin,hmatch,hsmooth⟩ :=
      variation_chain (v := v) hp hzero hinit hΓ hs hn hloc
    let B := Q (Fin.last n)
    let b := time (n+1)
    let j := B.index
    have hb : b ∈ Icc (time n) (time (n+1)) := ⟨hm.monotone (Nat.le_succ _),le_rfl⟩
    have hj : f v ∈ (A.chart j).source := by
      have hh := ((hmatch (Fin.last n)).self_of_nhds b hb).1
      simpa only [b,h1] using hh
    have hq (i) (hi : f v ∈ (A.chart i).source) : ContDiffAt ℝ ∞ (A.chart i ∘ f) v :=
      contDiffAt_fst.comp v (hsmooth i hi).2
    have hc' : ContinuousAt ((A.chart j).symm ∘ (A.chart j ∘ f)) v :=
      ((A.chart j).continuousAt_symm ((A.chart j).map_source hj)).comp
        (f := A.chart j ∘ f) (hq j hj).continuousAt
    have hc : ContinuousAt f v :=
      hc'.congr_of_eventuallyEq ((hsmooth j hj).1.mono fun u hu => ((A.chart j).left_inv hu).symm)
    refine ⟨hc,fun i hi => ⟨hq i hi,?_⟩⟩
    have hfirst : (fun u => (Q 0).path u (time 0)) =ᶠ[𝓝 v] fun u => (A.chart i₀ p,u) := by
      filter_upwards [hmatch 0] with u hu
      have ht : time 0 ∈ Icc (time (0 : Fin (n+1)).val) (time ((0 : Fin (n+1)).val+1)) :=
        ⟨le_rfl,hm.monotone (Nat.zero_le _)⟩
      rw [(hu _ ht).2, hQ₀, h0, hinit]
    obtain ⟨hder,hbound⟩ := ChartVariation.chart_chain_endpoint_lower hm h0 n Q hjoin hfirst
    have hEq : (A.chart j ∘ f) =ᶠ[𝓝 v] fun u => (B.path u b).1 := by
      filter_upwards [hmatch (Fin.last n)] with u hu
      have h := congrArg Prod.fst (hu b hb).2
      simpa only [b,h1] using h.symm
    have hd := (hder.congr_of_eventuallyEq hEq).fderiv
    intro w
    have hpInv := endpoint_pairing_invariant A hc hj hi ((hq j hj).differentiableAt (by simp)) w w
    have hval : A.chart j (f v) = (B.path v b).1 := hEq.self_of_nhds
    rw [← hpInv, hd, hval]
    simpa only [hQ₀,h1,one_mul,b,B,j] using hbound w
  exact ⟨continuous_iff_continuousAt.mpr fun v => (atPoint v).1,
    fun i v hi => (atPoint v).2 i hi⟩

#print axioms endpoint_regular_of_geodesicPaths

open CartanHadamardGlobalFlow

/-- A global normal chart constructed from metric completeness, smooth
coordinate data, and nonpositive sectional curvature. -/
def constructedExponentialChart [CompleteSpace X] (A : MetricAtlas ι E X)
    (hs : SmoothTransitions A)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y) (p : X) : ExponentialChart A p := by
  let i := (A.covers p).choose
  have hp : p ∈ (A.chart i).source := (A.covers p).choose_spec
  let hΓ₁ (j x) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 1 (A.metric j).Γ x :=
    (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let γ := fun u => geodesic hdist hΓ₁ p i hp u
  have hg (u : E) := geodesic_spec hdist hΓ₁ p i hp u
  let m := A.metric i
  let y := A.chart i p
  have hy : y ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
  let frame := CurvedNormalChart.exists_metric_frame (m.g y) (m.symmetric y hy)
    (A.positive i y ((A.chart i).map_source hp))
  let e := frame.choose
  have he := frame.choose_spec
  have hloc (u : E) : ∃ L, ∀ t ∈ Icc 0 1, LocalGeodesic A (γ u) t L :=
    ⟨_,fun t ht => (hg u).2.2 t ht.1⟩
  obtain ⟨hc,hreg⟩ := endpoint_regular_of_geodesicPaths A hp (fun u => (hg u).1)
    (fun u => (hg u).2.1) hΓ hs hsec hloc
  let f := fun u => γ u 1
  let ζ := fun u => γ (e u)
  refine exponentialChart_of_geodesicPaths A ζ hp e
    (fun j x hx => (hΓ j x hx).continuousAt) he ?_ (hc.comp e.continuous) ?_ ?_ ?_ ?_ ?_
  · change exponential hdist hΓ₁ p i hp (e 0) = p
    rw [map_zero]
    exact exponential_zero hdist hΓ₁ p i hp
  · intro j u hu
    exact (hreg j (e u) hu).1.comp u e.contDiff.contDiffAt
  · intro j u hu w
    have h := (hreg j (e u) hu).2 (e w)
    have hD := ((((hreg j (e u) hu).1.differentiableAt (by simp)).hasFDerivAt.comp u
      e.toContinuousLinearMap.hasFDerivAt)).fderiv
    change fderiv ℝ (A.chart j ∘ f ∘ e) u =
      (fderiv ℝ (A.chart j ∘ f) (e u)).comp e.toContinuousLinearMap at hD
    rw [he, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    change ‖w‖ ≤ Real.sqrt ((A.metric j).g (A.chart j (f (e u)))
      (fderiv ℝ (A.chart j ∘ f ∘ e) u w) (fderiv ℝ (A.chart j ∘ f ∘ e) u w))
    rw [hD]
    exact h
  · exact fun u t ht => ⟨_,(hg (e u)).2.2 t ht.le⟩
  · intro u t ht
    change exponential hdist hΓ₁ p i hp (e (t • u)) = geodesic hdist hΓ₁ p i hp (e u) t
    rw [map_smul]
    exact exponential_smul hdist hΓ₁ p i hp (e u) ht
  · intro u
    let x := γ (e u)
    have hx0 : x 0 = p := (hg (e u)).1
    have h₀ : x 0 ∈ (A.chart i).source := hx0.symm ▸ hp
    have hx := (hg (e u)).2.2 0 left_mem_Ici
    obtain ⟨z,hz⟩ := hx.in_chart i h₀
    have hD := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hz.self_of_nhds.2.2.1
    have heq : (fun t => (A.chart i) (x t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (z t).1 :=
      hz.mono fun _ ht => ht.2.1.symm
    have hD' := hD.congr_of_eventuallyEq heq
    have hw := congrArg Prod.snd (hg (e u)).2.1
    change deriv (fun t => (A.chart i) (x t)) 0 = e u at hw
    rw [hD'.deriv] at hw
    exact hw ▸ hD'.hasDerivWithinAt

#print axioms constructedExponentialChart

open HullStageDescent InterpolationTreeClipping

variable [CompleteSpace X] [CompleteSpace E] (A : MetricAtlas ι E X)
  (hs : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hsec : OriginalNonpositive A)
  (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)

/-- The minimizing interpolation constructed on the complete simply
connected metric atlas. -/
def constructedInterpolation :=
  interpolationFromExponentialCharts hs (constructedExponentialChart A hs hΓ hsec hdist) hg
    (fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hdist hsec

/-- The interpolation at each affine fraction is the unique point with
the corresponding endpoint distances in the original length metric. -/
theorem constructedInterpolation_eq_iff_dist (x y z : X) (t : I) :
    (constructedInterpolation A hs hg hΓ hsec hdist).interp x y t = z ↔
      dist z x = (t : ℝ) * dist x y ∧ dist z y = (1-(t : ℝ)) * dist x y := by
  let G := constructedExponentialChart A hs hΓ hsec hdist
  let B := extend hs (fun b => (G b).chart)
  have hΓ₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let hi := normalAtlasData hs G hg hΓ₂ hdist
  let hcenter := fun p => (G p).center
  let hN := normalAtlas_nonpositive hs G hg hΓ₂ hsec
  constructor
  · rintro rfl
    exact global_normal_atlas_endpoint_speed B Sum.inr hi hcenter hN x y t
  · rintro ⟨hx,hy⟩
    exact global_normal_atlas_interp_eq_of_endpoint_distances B Sum.inr hi hcenter hN x y z t hx hy

theorem hausdorff_curvature_depth_of_complete_atlas {S : Set X} {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hloc : OriginalSectionalBoundsOn (A := A)
      (closedHullNeighborhood (constructedInterpolation A hs hg hΓ hsec hdist) S D) K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let g := constructedInterpolation A hs hg hΓ hsec hdist
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_depth_from_exponentialCharts hs (constructedExponentialChart A hs hΓ hsec hdist) hg
    (fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hdist hsec hK hD hne hloc hdiam k hk

theorem hausdorff_power_stability_three_of_complete_atlas {S : Set X} {K D ε q : ℝ}
    (hdim : Module.finrank ℝ E = 3) (hS : IsCompact S) (hne : S.Nonempty)
    (hD : 0 < D) (hdiam : Metric.diam S ≤ D) (hK : 0 < K)
    (hloc : OriginalSectionalBoundsOn (A := A)
      (closedHullNeighborhood (constructedInterpolation A hs hg hΓ hsec hdist) S D) K)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ S, ∀ y ∈ S,
      Metric.infDist ((constructedInterpolation A hs hg hΓ hsec hdist).interp x y
        FiniteSampling.half) S ≤ ε*(dist x y)^q) :
    let g := constructedInterpolation A hs hg hΓ hsec hdist
    hausdorffDist S (closure (hull g.interp S)) ≤
      368*InterpolationPowerStability.stabilityGapScale q K D ε :=
  hausdorff_stability_from_exponentialCharts hs (constructedExponentialChart A hs hΓ hsec hdist) hg
    (fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hdist hsec
    hdim hS hne hD hdiam hK hloc hq hq₂ hε hεD hdef

#print axioms constructedInterpolation_eq_iff_dist
#print axioms hausdorff_curvature_depth_of_complete_atlas
#print axioms hausdorff_power_stability_three_of_complete_atlas

end
end KKM.CartanHadamardNormalAtlas
