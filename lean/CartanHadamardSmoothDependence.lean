import CartanHadamardTrajectory
import CartanHadamardBridge

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.CartanHadamardSmoothDependence

open CartanHadamardTrajectory CartanHadamardGeodesicFlow ShortGeodesicChart
  ManifoldLength GaussLemma JacobiChartChange

variable {ι E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- A subdivision of the unit interval with strictly positive step lengths
and each closed step contained in an element of the open cover. -/
theorem strict_partition_of_open_cover {ι : Type*} {U : ι → Set ℝ}
    (ho : ∀ i, IsOpen (U i)) (hcover : Icc 0 1 ⊆ ⋃ i, U i) {i₀ : ι} (h₀ : 0 ∈ U i₀) :
    ∃ (n : ℕ) (time : ℕ → ℝ), StrictMono time ∧ time 0 = 0 ∧ time (n+1) = 1 ∧
      (Icc (time 0) (time 1) ⊆ U i₀) ∧ ∀ k ≤ n, ∃ i, Icc (time k) (time (k+1)) ⊆ U i := by
  obtain ⟨r₁,hr₁,hs⟩ := lebesgue_number_lemma_of_metric isCompact_Icc ho hcover
  obtain ⟨r₀,hr₀,hs₀⟩ := Metric.mem_nhds_iff.mp ((ho i₀).mem_nhds h₀)
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / r)
  let N : ℝ := n+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hsmall : 1 / N < r := by
    apply (div_lt_iff₀ hN).mpr
    have h := (div_lt_iff₀ hr).mp hn
    dsimp [N]
    nlinarith only [h,hr]
  let time (k : ℕ) : ℝ := k / N
  have htime₀ : time 0 = 0 := by simp [time]
  have hstep (k : ℕ) : time (k+1) - time k = 1 / N := by
    simp only [time, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]
  have hball (k : ℕ) : Icc (time k) (time (k+1)) ⊆ ball (time k) r := by
    intro t ht
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (sub_le_sub_right ht.2 (time k)).trans_lt (hstep k ▸ hsmall)
  refine ⟨n,time,fun a b hab => div_lt_div_of_pos_right (by exact_mod_cast hab) hN, htime₀, ?_, ?_, ?_⟩
  · change ((n+1 : ℕ) : ℝ) / N = 1
    rw [Nat.cast_add, Nat.cast_one, div_self hN.ne']
  · have hr' : ball (time 0) r ⊆ U i₀ := by
      rw [htime₀]
      exact (ball_subset_ball (min_le_left _ _)).trans hs₀
    exact (hball 0).trans hr'
  · intro k hk
    have hk' : time k ∈ Icc 0 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).mpr ?_⟩
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
      dsimp [N]
      linarith
    obtain ⟨i,hi⟩ := hs (time k) hk'
    exact ⟨i, (hball k).trans ((ball_subset_ball (min_le_right _ _)).trans hi)⟩

/-- Smoothness of a phase change between two smooth coordinate systems. -/
theorem phaseChange_contDiffAt {q : E → E} {z : E × E}
    (hq : ContDiffAt ℝ ∞ q z.1) : ContDiffAt ℝ ∞ (phaseChange q) z := by
  have hp : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z := contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
  exact (hq.comp z hp).prodMk (((hq.fderiv_right (m := ∞) (by simp)).comp z hp).clm_apply hv)

theorem smooth_phase_change {A : MetricAtlas ι E X}
    (hs : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ ∞ (A.chart j ∘ (A.chart i).symm) x)
    {γ : E → ℝ → X} {v : E} {t : ℝ} {i j : ι}
    (hloc : ∀ u, ∃ L, LocalGeodesic A (γ u) t L)
    (hmem : ∀ᶠ u in 𝓝 v, γ u t ∈ (A.chart i).source)
    (hsm : ContDiffAt ℝ ∞ (fun u => chartPhase A i (γ u) t) v)
    (hj : γ v t ∈ (A.chart j).source) :
    (∀ᶠ u in 𝓝 v, γ u t ∈ (A.chart j).source) ∧
      ContDiffAt ℝ ∞ (fun u => chartPhase A j (γ u) t) v := by
  let f := fun u => chartPhase A i (γ u) t
  let C := A.chart i
  let q : E → E := A.chart j ∘ C.symm
  have hi := hmem.self_of_nhds
  have hp : (f v).1 ∈ C.target := C.map_source hi
  have hf₀ : ContinuousAt (fun u => (f u).1) v :=
    continuous_fst.continuousAt.comp (f := f) hsm.continuousAt
  have hf : ContinuousAt (fun u => C.symm (f u).1) v :=
    (C.continuousAt_symm hp).comp (f := fun u => (f u).1) hf₀
  have hc : ContinuousAt (fun u => γ u t) v :=
    hf.congr_of_eventuallyEq (hmem.mono fun u hu => (C.left_inv hu).symm)
  have hjmem := hc.eventually ((A.chart j).open_source.mem_nhds hj)
  refine ⟨hjmem, ?_⟩
  have hq : ContDiffAt ℝ ∞ q (f v).1 := hs i j _ hp ((C.left_inv hi).symm ▸ hj)
  have hEq : (fun u => chartPhase A j (γ u) t) =ᶠ[𝓝 v] phaseChange q ∘ f := by
    filter_upwards [hmem,hjmem] with u hi' hj'
    obtain ⟨L,hL⟩ := hloc u
    exact hL.chartPhase_change i j hi' hj'
  exact ((phaseChange_contDiffAt hq).comp v hsm).congr_of_eventuallyEq hEq

structure LocalFlowPatch (m : MetricConnection E) where
  time : ℝ
  time_pos : 0 < time
  starts : Set (E × E)
  starts_open : IsOpen starts
  trap : Set (E × E)
  trap_compact : IsCompact trap
  trap_convex : Convex ℝ trap
  trap_domain : trap ⊆ Prod.fst ⁻¹' m.domain
  flow : E × E → ℝ → E × E
  init : ∀ z ∈ starts, flow z 0 = z
  stays : ∀ z ∈ starts, ∀ t ∈ Icc 0 time, flow z t ∈ trap
  ode : ∀ z ∈ starts, ∀ t ∈ Icc 0 time,
    HasDerivWithinAt (flow z) (spray (christoffelAcceleration m.Γ) (flow z t)) (Icc 0 time) t
  smooth : ∀ t ∈ Icc 0 time, ContDiffOn ℝ ∞ (fun z => flow z t) starts

theorem LocalFlowPatch.exists_at [FiniteDimensional ℝ E]
    (m : MetricConnection E) (ho : IsOpen m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x)
    {z : E × E} (hz : z.1 ∈ m.domain) : ∃ F : LocalFlowPatch m, z ∈ F.starts := by
  obtain ⟨T,hT,U,S,hU,hz',hS,hSc,hSd,F,hinit,hstay,hode,hsm⟩ :=
    exists_trapped_geodesic_flow m ho hz hΓ
  exact ⟨⟨T,hT,U,hU,S,hS,hSc,hSd,F,hinit,hstay,hode,hsm⟩,hz'⟩

/-- A chart solution with the same starting phase as a manifold geodesic
represents it throughout the short flow interval. -/
theorem matches_chart_flow {A : MetricAtlas ι E X} {x : ℝ → X} {a b L : ℝ} (hab : a < b)
    (hloc : ∀ t ∈ Icc a b, LocalGeodesic A x t L)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (i : ι) (hi : x a ∈ (A.chart i).source) {z : ℝ → E × E}
    (ha : z a = chartPhase A i x a)
    (hdom : ∀ t ∈ Icc a b, (z t).1 ∈ (A.chart i).target)
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt z
      (spray (christoffelAcceleration (A.metric i).Γ) (z t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, x t ∈ (A.chart i).source ∧ chartPhase A i x t = z t := by
  let c := A.chart i
  let m := A.metric i
  let V := spray (christoffelAcceleration m.Γ)
  let f := chartPhase A i x
  let y (s : ℝ) := c.symm (z s).1
  have ha₁ : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hf := (hloc a ha₁).phase_near i hi
  have hV : ContDiffAt ℝ 1 V (z a) := by
    have h₁ := (hΓ i _ (hdom a ha₁)).comp (z a)
      (contDiffAt_fst : ContDiffAt ℝ 1 (Prod.fst : E × E → E) (z a))
    have h₂ : ContDiffAt ℝ 1 (Prod.snd : E × E → E) (z a) := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  obtain ⟨K,W,hW,hLip⟩ := hV.exists_lipschitzOnWith
  have hfcont : ContinuousAt f a := (hf.self_of_nhds).2.1.continuousAt
  have haf : z a = f a := ha
  have hfn : ∀ᶠ s in 𝓝 a, f s ∈ W := hfcont.eventually (by rw [← haf]; exact hW)
  have hzn : ∀ᶠ s in 𝓝[Icc a b] a, z s ∈ W :=
    (hode a ha₁).continuousWithinAt.eventually hW
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hf.and hfn).filter_mono nhdsWithin_le_nhds).and hzn)
  let d := min b (a+δ/2)
  have had : a < d := lt_min hab (by linarith only [hδ])
  have hdb : d ≤ b := min_le_left _ _
  have hnear' (s : ℝ) (hs : s ∈ Icc a d) :
      (x s ∈ c.source ∧ HasDerivAt f (V (f s)) s ∧
        m.g (f s).1 (f s).2 (f s).2 ≤ L^2) ∧ f s ∈ W ∧ z s ∈ W := by
    have hball : s ∈ ball a δ := by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hb' := min_le_right b (a+δ/2)
      linarith only [hs.2,hb',hδ]
    have h := hnear ⟨hball,⟨hs.1,hs.2.trans hdb⟩⟩
    exact ⟨h.1.1,h.1.2,h.2⟩
  have heq : EqOn f z (Icc a d) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => W) (fun _ _ => hLip)
    · exact fun s hs => (hnear' s hs).1.2.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hnear' s (Ico_subset_Icc_self hs)).1.2.1.hasDerivWithinAt
    · exact fun s hs => (hnear' s (Ico_subset_Icc_self hs)).2.1
    · exact fun s hs => (hode s ⟨hs.1,hs.2.trans hdb⟩).continuousWithinAt.mono (Icc_subset_Icc_right hdb)
    · intro s hs
      have hsb : s ∈ Ico a b := ⟨hs.1,hs.2.trans_le hdb⟩
      exact (hode s (Ico_subset_Icc_self hsb)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hsb)
    · exact fun s hs => (hnear' s (Ico_subset_Icc_self hs)).2.2
    · exact ha.symm
  have hpos : EqOn x y (Icc a d) := by
    intro s hs
    have hh := congrArg Prod.fst (heq hs)
    change c (x s) = (z s).1 at hh
    change x s = c.symm (z s).1
    rw [← hh, c.left_inv (hnear' s hs).1.1]
  have hdom' (s : ℝ) (hs : s ∈ Icc a b) : (z s).1 ∈ m.domain := A.domain i ▸ hdom s hs
  let L' := Real.sqrt (max 0 (m.g (z a).1 (z a).2 (z a).2))
  have hy (s : ℝ) (hs : s ∈ Ioo a b) : LocalGeodesic A y s L' := by
    refine ⟨i,z,?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    have hu' := Ioo_subset_Icc_self hu
    have hn : Icc a b ∈ 𝓝 u := mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self
    refine ⟨hdom u hu',rfl,(hode u hu').hasDerivAt hn,?_⟩
    rw [spray_speed_sq m hdom' hode ha₁ hu', Real.sq_sqrt (le_max_left _ _)]
    exact le_max_right _ _
  let t₀ := (a+d)/2
  have ht₀ : t₀ ∈ Ioo a d := ⟨by dsimp [t₀]; linarith,by dsimp [t₀]; linarith⟩
  have he : x =ᶠ[𝓝 t₀] y :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ Ioo a d from isOpen_Ioo.mem_nhds ht₀).mono fun _ hs =>
      hpos (Ioo_subset_Icc_self hs)
  have hpos' := eqOn_of_phaseMatch hΓ (convex_Ioo a b).isPreconnected
    (fun s hs => hloc s (Ioo_subset_Icc_self hs)) hy
    (show t₀ ∈ Ioo a b from ⟨ht₀.1,ht₀.2.trans_le hdb⟩) (phaseMatch_of_eventuallyEq he)
  have hxC : ContinuousOn x (Icc a b) := fun s hs => (hloc s hs).continuousAt.continuousWithinAt
  have hzC : ContinuousOn z (Icc a b) := fun s hs => (hode s hs).continuousWithinAt
  have hyC : ContinuousOn y (Icc a b) := c.continuousOn_symm.comp
    (continuous_fst.continuousOn.comp hzC (mapsTo_univ _ _)) hdom
  have hpos'' : EqOn x y (Icc a b) := by
    have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
    exact hpos'.of_subset_closure hxC hyC Ioo_subset_Icc_self hcl.ge
  intro t ht
  have hc : x t ∈ c.source := hpos'' ht ▸ c.map_target (hdom t ht)
  have he' : EqOn (fun s => c (x s)) (fun s => (z s).1) (Icc a b) := by
    intro s hs
    change c (x s) = (z s).1
    rw [hpos'' hs]
    exact c.right_inv (hdom s hs)
  have hzD := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
  have hxD := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
    ((hloc t ht).phase_at i hc).1
  have hu := uniqueDiffOn_Icc hab t ht
  have hzv : HasDerivWithinAt (fun s => c (x s)) (z t).2 (Icc a b) t := hzD.congr he' (he' ht)
  have hxv : HasDerivWithinAt (fun s => c (x s)) (f t).2 (Icc a b) t := hxD.hasDerivWithinAt
  refine ⟨hc, Prod.ext (he' ht) ?_⟩
  exact (hxv.derivWithin hu).symm.trans (hzv.derivWithin hu)

open ContinuousLinearMap CovariantJacobi in
/-- Differentiate a short chart flow whose initial phase is a smooth
function of the original velocity parameter, using the original time. -/
theorem variation_of_short_flow [FiniteDimensional ℝ E]
    {A : MetricAtlas ι E X} (i : ι) {a b T : ℝ} (hab : a ≤ b) (hT : b-a ≤ T)
    {α : E → E × E} {v : E} {D : E →L[ℝ] E × E} (hα : HasFDerivAt α D v)
    (flow : E × E → ℝ → E × E) {S U : Set (E × E)} (hS : IsCompact S)
    (hconv : Convex ℝ S) (hU : IsOpen U) (hαU : α v ∈ U)
    (hsub : S ⊆ Prod.fst ⁻¹' (A.chart i).target)
    (hΓ : ∀ x ∈ (A.chart i).target, ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hin : ∀ z ∈ U, ∀ t ∈ Icc 0 T, flow z t ∈ S)
    (hinit : ∀ z ∈ U, flow z 0 = z)
    (hODE : ∀ z ∈ U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (flow z)
      (spray (christoffelAcceleration (A.metric i).Γ) (flow z t)) (Icc 0 T) t)
    (hn : ∀ x ∈ (A.chart i).target, ∀ v w : E, (A.metric i).g x
      (curvature (A.metric i).Γ x v w) w ≤ 0) :
    ∃ P : ChartVariation A v a b, P.index = i ∧ P.path = fun u t => flow (α u) (t-a) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let V := spray (christoffelAcceleration (A.metric i).Γ)
  have hV (z : E × E) (hz : z ∈ S) : ContDiffAt ℝ ∞ V z := by
    have h₁ := (hΓ z.1 (hsub hz)).comp z (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z)
    have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  obtain ⟨_, J, _, hJ⟩ := KKM.VariationalFlow.compact_variation (sub_nonneg.mpr hab |>.trans hT)
    hS hconv hU (subset_rfl : S ⊆ S) hV hin hinit hODE
  let τ (t : ℝ) := t-a
  have hτ : MapsTo τ (Icc a b) (Icc 0 T) := fun t ht =>
    ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 _).trans hT⟩
  have hdτ (t : ℝ) : HasDerivWithinAt τ 1 (Icc a b) t :=
    ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
  let L := (ContinuousLinearMap.compL ℝ E (E × E) (E × E)).flip D
  let P : ChartVariation A v a b := {
    index := i
    path := fun u t => flow (α u) (τ t)
    derivative := fun t => (J (α v) (τ t)).comp D
    in_chart := fun t ht => hsub (hin _ hαU _ (hτ ht))
    connection_diff := fun t ht => (hΓ _ (hsub (hin _ hαU _ (hτ ht)))).differentiableAt (by simp)
    follows := fun t ht => by
      simpa only [one_smul] using (hODE _ hαU (τ t) (hτ ht)).scomp t (hdτ t) hτ
    derivative_at := fun t ht => ((hJ _ hαU).2 (τ t) (hτ ht)).2.1.comp v hα
    variational := fun t ht => by
      have hJt := ((hJ _ hαU).2 (τ t) (hτ ht)).1.scomp t (hdτ t) hτ
      have hL := L.hasFDerivAt.comp_hasDerivWithinAt t hJt
      simpa only [one_smul, L, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_assoc] using hL
    nonpositive := fun t ht w => hn _ (hsub (hin _ hαU _ (hτ ht))) _ w
  }
  exact ⟨P,rfl,rfl⟩

/-- The short flow used for one step of the reference trajectory. -/
structure ReferencePatch (A : MetricAtlas ι E X) (x : ℝ → X) where
  index : ι
  flow : LocalFlowPatch (A.metric index)
  window : Set ℝ
  isOpen : IsOpen window
  source : ∀ t ∈ window, x t ∈ (A.chart index).source
  starts : ∀ t ∈ window, chartPhase A index x t ∈ flow.starts
  short : ∀ s ∈ window, ∀ t ∈ window, t-s ≤ flow.time

theorem ReferencePatch.exists_at [FiniteDimensional ℝ E]
    {A : MetricAtlas ι E X} {x : ℝ → X} {t L : ℝ} (h : LocalGeodesic A x t L)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ p)
    (i : ι) (hi : x t ∈ (A.chart i).source) :
    ∃ P : ReferencePatch A x, P.index = i ∧ t ∈ P.window := by
  let m := A.metric i
  let f := chartPhase A i x
  have hfd : (f t).1 ∈ m.domain := A.domain i ▸ (A.chart i).map_source hi
  have hop : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  obtain ⟨F,hF⟩ := LocalFlowPatch.exists_at m hop
    (fun p hp => hΓ i p (A.domain i ▸ hp)) hfd
  have hC := (h.phase_at i hi).1.continuousAt
  have hf₀ : ∀ᶠ s in 𝓝 t, f s ∈ F.starts := hC.eventually (F.starts_open.mem_nhds hF)
  have hx₀ : ∀ᶠ s in 𝓝 t, x s ∈ (A.chart i).source :=
    h.continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf₀.and hx₀)
  let R := min r (F.time/3)
  have hR : 0 < R := lt_min hr (div_pos F.time_pos (by norm_num))
  let W := ball t R
  have hW : W ⊆ ball t r := ball_subset_ball (min_le_left _ _)
  refine ⟨⟨i,F,W,isOpen_ball,fun s hs' => (hs (hW hs')).2,fun s hs' => (hs (hW hs')).1,?_⟩,
    rfl,mem_ball_self hR⟩
  intro s hsw u huw
  have hd := dist_triangle u t s
  have hsu : dist t s < R := by rw [dist_comm]; exact hsw
  have hus : dist u t < R := huw
  have hR' : R ≤ F.time/3 := min_le_right _ _
  rw [Real.dist_eq] at hd
  have hdu : u-s ≤ |u-s| := le_abs_self _
  linarith only [hd,hdu,hsu,hus,hR',F.time_pos]

/-- Propagate smooth dependence and record the differentiated solution
on a single step of the subdivision. -/
theorem propagate [FiniteDimensional ℝ E]
    {A : MetricAtlas ι E X} {γ : E → ℝ → X} {v : E} {a b : ℝ} (hab : a < b)
    (P : ReferencePatch A (γ v)) (hwindow : Icc a b ⊆ P.window)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ p)
    (hn : ∀ i x, x ∈ (A.chart i).target → ∀ u w : E, (A.metric i).g x
      (CovariantJacobi.curvature (A.metric i).Γ x u w) w ≤ 0)
    (hloc : ∀ u, ∃ L, ∀ t ∈ Icc a b, LocalGeodesic A (γ u) t L)
    (hmem : ∀ᶠ u in 𝓝 v, γ u a ∈ (A.chart P.index).source)
    (hsm : ContDiffAt ℝ ∞ (fun u => chartPhase A P.index (γ u) a) v) :
    (∀ᶠ u in 𝓝 v, γ u b ∈ (A.chart P.index).source) ∧
    ContDiffAt ℝ ∞ (fun u => chartPhase A P.index (γ u) b) v ∧
    ∃ Q : ChartVariation A v a b, Q.index = P.index ∧
      ∀ᶠ u in 𝓝 v, ∀ t ∈ Icc a b, γ u t ∈ (A.chart P.index).source ∧
        Q.path u t = chartPhase A P.index (γ u) t := by
  let i := P.index
  let F := P.flow
  let α := fun u => chartPhase A i (γ u) a
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hz : α v ∈ F.starts := P.starts a (hwindow ha)
  have hT : b-a ≤ F.time := P.short a (hwindow ha) b (hwindow hb)
  have htime (t : ℝ) (ht : t ∈ Icc a b) : t-a ∈ Icc 0 F.time :=
    ⟨sub_nonneg.mpr ht.1,(sub_le_sub_right ht.2 _).trans hT⟩
  have hsub : F.trap ⊆ Prod.fst ⁻¹' (A.chart i).target := by
    intro z hz'
    exact A.domain i ▸ F.trap_domain hz'
  have hnear : ∀ᶠ u in 𝓝 v, ∀ t ∈ Icc a b, γ u t ∈ (A.chart i).source ∧
      F.flow (α u) (t-a) = chartPhase A i (γ u) t := by
    filter_upwards [hmem, hsm.continuousAt.eventually (F.starts_open.mem_nhds hz)] with u hi hu
    obtain ⟨L,hl⟩ := hloc u
    let τ := fun t : ℝ => t-a
    have hd (t : ℝ) : HasDerivWithinAt τ 1 (Icc a b) t := ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
    have he := matches_chart_flow hab hl (fun j p hp => (hΓ j p hp).of_le (WithTop.coe_le_coe.mpr le_top))
      i hi (z := fun t => F.flow (α u) (τ t)) (by simpa [τ, α] using F.init _ hu)
      (fun t ht => hsub (F.stays _ hu _ (htime t ht)))
      (fun t ht => by
        simpa only [one_smul] using (F.ode _ hu (τ t) (htime t ht)).scomp t (hd t) htime)
    exact fun t ht => ⟨(he t ht).1,(he t ht).2.symm⟩
  have hbsm : ContDiffAt ℝ ∞ (fun u => F.flow (α u) (b-a)) v :=
    ((F.smooth (b-a) (htime b hb)).contDiffAt (F.starts_open.mem_nhds hz)).comp v hsm
  refine ⟨hnear.mono (fun _ hu => (hu b hb).1),
    hbsm.congr_of_eventuallyEq (hnear.mono fun _ hu => (hu b hb).2.symm), ?_⟩
  obtain ⟨Q,hQi,hQ⟩ := variation_of_short_flow i hab.le hT
    (hsm.differentiableAt (by simp)).hasFDerivAt F.flow F.trap_compact F.trap_convex F.starts_open hz
    hsub (hΓ i) F.stays F.init F.ode (hn i)
  exact ⟨Q,hQi,by simpa only [hQ] using hnear⟩

/-- Subdivide a reference geodesic into short chart flows and differentiate
their compositions with respect to the initial velocity. -/
theorem variation_chain [FiniteDimensional ℝ E]
    {A : MetricAtlas ι E X} {γ : E → ℝ → X} {v : E} {p : X} {i₀ : ι}
    (hp : p ∈ (A.chart i₀).source) (hzero : ∀ u, γ u 0 = p)
    (hinit : ∀ u, chartPhase A i₀ (γ u) 0 = (A.chart i₀ p,u))
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hs : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ ∞ (A.chart j ∘ (A.chart i).symm) x)
    (hn : ∀ i x, x ∈ (A.chart i).target → ∀ u w : E, (A.metric i).g x
      (CovariantJacobi.curvature (A.metric i).Γ x u w) w ≤ 0)
    (hloc : ∀ u, ∃ L, ∀ t ∈ Icc 0 1, LocalGeodesic A (γ u) t L) :
    ∃ (n : ℕ) (time : ℕ → ℝ), StrictMono time ∧ time 0 = 0 ∧ time (n+1) = 1 ∧
      ∃ Q : (k : Fin (n+1)) → ChartVariation A v (time k.val) (time (k.val+1)),
      (Q 0).index = i₀ ∧ (∀ k : Fin n, (Q k.castSucc).Matches (Q k.succ)) ∧
      (∀ k : Fin (n+1), ∀ᶠ u in 𝓝 v, ∀ t ∈ Icc (time k.val) (time (k.val+1)),
        γ u t ∈ (A.chart (Q k).index).source ∧
          (Q k).path u t = chartPhase A (Q k).index (γ u) t) ∧
      (∀ j, γ v 1 ∈ (A.chart j).source → (∀ᶠ u in 𝓝 v, γ u 1 ∈ (A.chart j).source) ∧
        ContDiffAt ℝ ∞ (fun u => chartPhase A j (γ u) 1) v) := by
  classical
  obtain ⟨L,href⟩ := hloc v
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ F : ReferencePatch A (γ v), F.window := by
    intro t ht
    obtain ⟨i,hi⟩ := A.covers (γ v t)
    obtain ⟨F,_,hF⟩ := ReferencePatch.exists_at (href t ht) hΓ i hi
    exact mem_iUnion.mpr ⟨F,hF⟩
  obtain ⟨F₀,hF₀,hF₀zero⟩ := ReferencePatch.exists_at (href 0 ⟨le_rfl,zero_le_one⟩) hΓ i₀
    (by rwa [hzero])
  obtain ⟨n,time,hmono,hzeroT,hone,hw₀,hw⟩ :=
    strict_partition_of_open_cover (fun F => F.isOpen) hcover hF₀zero
  let F (k : Fin (n+1)) : ReferencePatch A (γ v) :=
    if k = 0 then F₀ else (hw k.val (Nat.le_of_lt_succ k.isLt)).choose
  have hFzero : (F 0).index = i₀ := by simp [F,hF₀]
  have hF (k : Fin (n+1)) : Icc (time k.val) (time (k.val+1)) ⊆ (F k).window := by
    by_cases hk : k = 0
    · subst k
      simpa [F] using hw₀
    · simpa only [F, if_neg hk] using (hw k.val (Nat.le_of_lt_succ k.isLt)).choose_spec
  have htime (k : ℕ) (hk : k ≤ n+1) : time k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_,?_⟩
    · rw [← hzeroT]
      exact hmono.monotone (Nat.zero_le _)
    · rw [← hone]
      exact hmono.monotone hk
  have hlocal (k : Fin (n+1)) (u : E) :
      ∃ L, ∀ t ∈ Icc (time k.val) (time (k.val+1)), LocalGeodesic A (γ u) t L := by
    obtain ⟨L,hL⟩ := hloc u
    refine ⟨L, fun t ht => hL t ?_⟩
    exact ⟨(htime k.val (Nat.le_of_lt k.isLt)).1.trans ht.1,
      ht.2.trans (htime (k.val+1) (Nat.succ_le_of_lt k.isLt)).2⟩
  have hnode (k : ℕ) (hk : k ≤ n+1) :
      ∀ j, γ v (time k) ∈ (A.chart j).source →
      (∀ᶠ u in 𝓝 v, γ u (time k) ∈ (A.chart j).source) ∧
        ContDiffAt ℝ ∞ (fun u => chartPhase A j (γ u) (time k)) v := by
    induction k with
    | zero =>
      rw [hzeroT]
      intro j hj
      have hmem : ∀ᶠ u in 𝓝 v, γ u 0 ∈ (A.chart i₀).source :=
        Eventually.of_forall fun u => (hzero u).symm ▸ hp
      have hsm : ContDiffAt ℝ ∞ (fun u => chartPhase A i₀ (γ u) 0) v := by
        simp only [hinit]
        exact contDiffAt_const.prodMk contDiffAt_id
      exact smooth_phase_change hs (fun u => by
        obtain ⟨L,hL⟩ := hloc u
        exact ⟨L,hL _ ⟨le_rfl,zero_le_one⟩⟩) hmem hsm hj
    | succ k ih =>
      let k' : Fin (n+1) := ⟨k, Nat.lt_of_succ_le hk⟩
      have ha : time k ∈ (F k').window := hF k' ⟨le_rfl,(hmono.monotone (Nat.le_succ _))⟩
      obtain ⟨hm,hsm⟩ := ih (Nat.le_of_succ_le hk) (F k').index ((F k').source _ ha)
      obtain ⟨hb,hbs,_⟩ := propagate (hmono (Nat.lt_succ_self k)) (F k') (hF k') hΓ hn
        (hlocal k') hm hsm
      intro j hj
      exact smooth_phase_change hs (fun u => by
        obtain ⟨L,hL⟩ := hloc u
        exact ⟨L,hL _ (htime _ hk)⟩) hb hbs hj
  have hsteps (k : Fin (n+1)) :
      ∃ Q : ChartVariation A v (time k.val) (time (k.val+1)), Q.index = (F k).index ∧
      ∀ᶠ u in 𝓝 v, ∀ t ∈ Icc (time k.val) (time (k.val+1)),
        γ u t ∈ (A.chart Q.index).source ∧ Q.path u t = chartPhase A Q.index (γ u) t := by
    have ha : time k.val ∈ (F k).window := hF k ⟨le_rfl,(hmono.monotone (Nat.le_succ _))⟩
    obtain ⟨hm,hsm⟩ := hnode k.val (Nat.le_of_lt k.isLt) (F k).index ((F k).source _ ha)
    obtain ⟨_,_,Q,hQ,he⟩ := propagate (hmono (Nat.lt_succ_self k.val)) (F k) (hF k) hΓ hn
      (hlocal k) hm hsm
    exact ⟨Q,hQ,by simpa only [hQ] using he⟩
  choose Q hQ hfit using hsteps
  refine ⟨n,time,hmono,hzeroT,hone,Q,(hQ 0).trans hFzero,?_,hfit,?_⟩
  · intro k
    let i := (Q k.castSucc).index
    let j := (Q k.succ).index
    let t := time (k.val+1)
    have hi : t ∈ Icc (time k.castSucc.val) (time (k.castSucc.val+1)) :=
      ⟨hmono.monotone (Nat.le_succ _),le_rfl⟩
    have hj : t ∈ Icc (time k.succ.val) (time (k.succ.val+1)) :=
      ⟨le_rfl,hmono.monotone (Nat.le_succ _)⟩
    have he := ((hfit k.castSucc).self_of_nhds t hi)
    have he' := ((hfit k.succ).self_of_nhds t hj)
    have hp' : (A.chart i).symm ((Q k.castSucc).path v t).1 = γ v t := by
      rw [he.2]
      exact (A.chart i).left_inv he.1
    have hj' : (A.chart i).symm ((Q k.castSucc).path v t).1 ∈ (A.chart j).source :=
      hp'.symm ▸ he'.1
    refine ⟨hj', (hs i j _ ((Q k.castSucc).in_chart t hi) hj').of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
    filter_upwards [hfit k.castSucc,hfit k.succ] with u hu hu'
    have hl : t ∈ Icc (0 : ℝ) 1 := htime _ (Nat.succ_le_succ (Nat.le_of_lt k.isLt))
    obtain ⟨L,hL⟩ := hloc u
    change (Q k.succ).path u t =
      phaseChange (A.chart j ∘ (A.chart i).symm) ((Q k.castSucc).path u t)
    rw [(hu' t hj).2, (hu t hi).2]
    exact (hL t hl).chartPhase_change i j (hu t hi).1 (hu' t hj).1
  · simpa only [hone] using hnode (n+1) le_rfl

end KKM.CartanHadamardSmoothDependence
