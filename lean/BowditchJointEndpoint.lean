import CartanHadamardGlobalEstimates

/-! Smooth dependence of endpoint phase on the full initial phase. -/

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.BowditchJointEndpoint

open CartanHadamardTrajectory CartanHadamardGeodesicFlow CartanHadamardGlobalFlow
  CartanHadamardSmoothDependence CartanHadamardNormalAtlas ShortGeodesicChart
  ManifoldLength GaussLemma JacobiChartChange

variable {ι E X P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem smooth_family_phase_change {A : MetricAtlas ι E X}
    (hs : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ ∞ (A.chart j ∘ (A.chart i).symm) x)
    {γ : P → ℝ → X} {v : P} {t : ℝ} {i j : ι}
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

private theorem propagate_family_smooth [FiniteDimensional ℝ E]
    {A : MetricAtlas ι E X} {γ : P → ℝ → X} {v : P} {a b : ℝ} (hab : a < b)
    (P : ReferencePatch A (γ v)) (hwindow : Icc a b ⊆ P.window)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ p)
    (hloc : ∀ u, ∃ L, ∀ t ∈ Icc a b, LocalGeodesic A (γ u) t L)
    (hmem : ∀ᶠ u in 𝓝 v, γ u a ∈ (A.chart P.index).source)
    (hsm : ContDiffAt ℝ ∞ (fun u => chartPhase A P.index (γ u) a) v) :
    (∀ᶠ u in 𝓝 v, γ u b ∈ (A.chart P.index).source) ∧
    ContDiffAt ℝ ∞ (fun u => chartPhase A P.index (γ u) b) v := by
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
  exact ⟨hnear.mono (fun _ hu => (hu b hb).1),
    hbsm.congr_of_eventuallyEq (hnear.mono fun _ hu => (hu b hb).2.symm)⟩

theorem endpoint_phase_smooth_of_family [FiniteDimensional ℝ E]
    {A : MetricAtlas ι E X} {γ : P → ℝ → X} {v : P} {i₀ : ι}
    (hstart : ∀ᶠ u in 𝓝 v, γ u 0 ∈ (A.chart i₀).source)
    (hinit : ContDiffAt ℝ ∞ (fun u => chartPhase A i₀ (γ u) 0) v)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hs : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ ∞ (A.chart j ∘ (A.chart i).symm) x)
    (hloc : ∀ u, ∃ L, ∀ t ∈ Icc 0 1, LocalGeodesic A (γ u) t L) :
    ∀ j, γ v 1 ∈ (A.chart j).source →
      (∀ᶠ u in 𝓝 v, γ u 1 ∈ (A.chart j).source) ∧
      ContDiffAt ℝ ∞ (fun u => chartPhase A j (γ u) 1) v := by
  classical
  obtain ⟨L,href⟩ := hloc v
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ F : ReferencePatch A (γ v), F.window := by
    intro t ht
    obtain ⟨i,hi⟩ := A.covers (γ v t)
    obtain ⟨F,_,hF⟩ := ReferencePatch.exists_at (href t ht) hΓ i hi
    exact mem_iUnion.mpr ⟨F,hF⟩
  obtain ⟨F₀,hF₀,hF₀zero⟩ := ReferencePatch.exists_at (href 0 ⟨le_rfl,zero_le_one⟩) hΓ i₀
    hstart.self_of_nhds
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
  have hlocal (k : Fin (n+1)) (u : P) :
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
      exact smooth_family_phase_change hs (fun u => by
        obtain ⟨L,hL⟩ := hloc u
        exact ⟨L,hL _ ⟨le_rfl,zero_le_one⟩⟩) hstart hinit hj
    | succ k ih =>
      let k' : Fin (n+1) := ⟨k, Nat.lt_of_succ_le hk⟩
      have ha : time k ∈ (F k').window := hF k' ⟨le_rfl,(hmono.monotone (Nat.le_succ _))⟩
      obtain ⟨hm,hsm⟩ := ih (Nat.le_of_succ_le hk) (F k').index ((F k').source _ ha)
      obtain ⟨hb,hbs⟩ := propagate_family_smooth (hmono (Nat.lt_succ_self k)) (F k') (hF k') hΓ
        (hlocal k') hm hsm
      intro j hj
      exact smooth_family_phase_change hs (fun u => by
        obtain ⟨L,hL⟩ := hloc u
        exact ⟨L,hL _ (htime _ hk)⟩) hb hbs hj
  simpa only [hone] using hnode (n+1) le_rfl


/-- A forward path with starting point and velocity taken from one chart.
The value off the chart domain is irrelevant to local derivatives. -/
noncomputable def initialChartPath [FiniteDimensional ℝ E] [CompleteSpace X]
    (A : MetricAtlas ι E X)
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ x)
    (i : ι) (fallback : ℝ → X) (z : E × E) : ℝ → X := by
  classical
  exact if hz : z.1 ∈ (A.chart i).target then
    geodesic hd hΓ ((A.chart i).symm z.1) i ((A.chart i).map_target hz) z.2
  else fallback

/-- The time-one map is smooth jointly in the initial base point and
velocity, in any endpoint chart. -/
theorem joint_endpoint_smooth [FiniteDimensional ℝ E] [CompleteSpace X]
    (A : MetricAtlas ι E X)
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hs : SmoothTransitions A)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    {i j : ι} {z : E × E} (hz : z.1 ∈ (A.chart i).target) :
    let hΓ₁ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 1 (A.metric i).Γ x :=
      (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
    let fall := geodesic hd hΓ₁ ((A.chart i).symm z.1) i ((A.chart i).map_target hz) z.2
    let γ := initialChartPath A hd hΓ₁ i fall
    γ z 1 ∈ (A.chart j).source →
      (∀ᶠ w in 𝓝 z, γ w 1 ∈ (A.chart j).source) ∧
        ContDiffAt ℝ ∞ (fun w => chartPhase A j (γ w) 1) z := by
  let hΓ₁ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 1 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let fall := geodesic hd hΓ₁ ((A.chart i).symm z.1) i ((A.chart i).map_target hz) z.2
  let γ := initialChartPath A hd hΓ₁ i fall
  let U : Set (E × E) := Prod.fst ⁻¹' (A.chart i).target
  have hU : U ∈ 𝓝 z := ((A.chart i).open_target.preimage continuous_fst).mem_nhds hz
  have hstart : ∀ᶠ w in 𝓝 z, γ w 0 ∈ (A.chart i).source := by
    filter_upwards [hU] with w hw
    have hw' : w.1 ∈ (A.chart i).target := hw
    simp only [γ,initialChartPath,dif_pos hw']
    rw [(geodesic_spec hd hΓ₁ _ _ ((A.chart i).map_target hw') _).1]
    exact (A.chart i).map_target hw'
  have hinit : ContDiffAt ℝ ∞ (fun w => chartPhase A i (γ w) 0) z := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hU] with w hw
    have hw' : w.1 ∈ (A.chart i).target := hw
    simp only [γ,initialChartPath,dif_pos hw',id_eq]
    rw [(geodesic_spec hd hΓ₁ _ _ ((A.chart i).map_target hw') _).2.1,(A.chart i).right_inv hw']
  have hloc (w : E × E) : ∃ L, ∀ t ∈ Icc (0:ℝ) 1, LocalGeodesic A (γ w) t L := by
    by_cases hw : w.1 ∈ (A.chart i).target
    · simp only [γ,initialChartPath,dif_pos hw]
      exact ⟨_,fun t ht => (geodesic_spec hd hΓ₁ _ _ ((A.chart i).map_target hw) _).2.2 t ht.1⟩
    · simp only [γ,initialChartPath,dif_neg hw]
      exact ⟨_,fun t ht => (geodesic_spec hd hΓ₁ _ _ ((A.chart i).map_target hz) _).2.2 t ht.1⟩
  change γ z 1 ∈ (A.chart j).source → _
  intro hj
  exact endpoint_phase_smooth_of_family hstart hinit hΓ hs hloc j hj

end KKM.BowditchJointEndpoint
