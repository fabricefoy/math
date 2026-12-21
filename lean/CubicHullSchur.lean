import CubicHullRigidity
import CubicHullCurvatureOverlap

/-! Schur's argument at a normal center, and its globalization for
the metric atlas of the ambient hull theorem. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.CubicHullSchur

open CoordinateCurvature CubicHullCurvatureOverlap CubicHullRigidity GaussLemma
open ManifoldLength ShortGeodesicChart CubicHullHeightLimit

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem riemann_contDiffAt_one {Γ : CovariantJacobi.Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ 2 Γ x) (a b c : E) :
    ContDiffAt ℝ 1 (fun y => riemann Γ y a b c) x := by
  have hΓ₁ : ContDiffAt ℝ 1 Γ x := hΓ.of_le (by norm_num)
  have hD := ContDiffAt.fderiv_right (f := (Γ : E → (E →L[ℝ] E →L[ℝ] E)))
    (m := 1) hΓ (by norm_num)
  have ha : ContDiffAt ℝ 1 (fun _ : E => a) x := contDiffAt_const
  have hb : ContDiffAt ℝ 1 (fun _ : E => b) x := contDiffAt_const
  have hc : ContDiffAt ℝ 1 (fun _ : E => c) x := contDiffAt_const
  exact (((((hD.clm_apply ha).clm_apply hb).clm_apply hc).sub
    (((hD.clm_apply hb).clm_apply ha).clm_apply hc)).add
    ((hΓ₁.clm_apply ha).clm_apply ((hΓ₁.clm_apply hb).clm_apply hc))).sub
    ((hΓ₁.clm_apply hb).clm_apply ((hΓ₁.clm_apply ha).clm_apply hc))

/-- Schur's differential conclusion in dimension at least three. A
pointwise space-form coefficient automatically has zero derivative at
a normal center. The coefficient is recovered from a fixed plane before
differentiating, so its differentiability is a conclusion. -/
theorem hasFDerivAt_zero_of_space_form (m : MetricConnection E) {x : E}
    (hdim : 2 < Module.finrank ℝ E) (hx : x ∈ m.domain)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (hzero : m.Γ x = 0)
    (hinner : ∀ a b, m.g x a b = ⟪a,b⟫_ℝ)
    (κ : E → ℝ) (hspace : ∀ᶠ y in 𝓝 x, ∀ a b c,
      riemann m.Γ y a b c = κ y • (m.g y b c • a - m.g y a c • b)) :
    HasFDerivAt κ (0 : E →L[ℝ] ℝ) x := by
  have hmetric : HasFDerivAt m.g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x := by
    have he : m.dg x = 0 := by
      ext a b c
      rw [m.compatible x hx a b c,hzero]
      simp
    rw [← he]
    exact m.deriv x hx
  obtain ⟨a,ha,_,_⟩ := common_perpendicular hdim (0 : E) 0
  obtain ⟨b,hb,hab,_⟩ := common_perpendicular hdim a a
  let den := fun y => m.g y b b * ‖a‖^2
  let num := fun y => ⟪riemann m.Γ y a b b,a⟫_ℝ
  have hden : den x ≠ 0 := by
    simpa only [den,hinner,real_inner_self_eq_norm_sq] using
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  have hdd : DifferentiableAt ℝ den x :=
    ((hmetric.differentiableAt.clm_apply (differentiableAt_const b)).clm_apply
      (differentiableAt_const b)).mul (differentiableAt_const _)
  have hnd : DifferentiableAt ℝ num x :=
    ((riemann_contDiffAt_one hΓ a b b).differentiableAt (by norm_num)).inner ℝ (differentiableAt_const a)
  have hK : DifferentiableAt ℝ κ x := by
    have hh : DifferentiableAt ℝ (fun y => num y / den y) x := by
      simpa only [div_eq_mul_inv] using hnd.mul (hdd.inv hden)
    apply hh.congr_of_eventuallyEq
    filter_upwards [hspace,hdd.continuousAt.eventually_ne hden] with y hy hne
    apply (eq_div_iff hne).mpr
    simp only [num,den,hy a b b,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
      real_inner_comm a b,hab,mul_zero,sub_zero]
  have hD (a b c e : E) : d a (fun y => riemann m.Γ y b c e) x =
      d a κ x • (⟪c,e⟫_ℝ • b - ⟪b,e⟫_ℝ • c) := by
    have hg (v w : E) : HasFDerivAt (fun y => m.g y v w) (0 : E →L[ℝ] ℝ) x := by
      convert (hmetric.clm_apply (hasFDerivAt_const (c := v) (x := x))).clm_apply
        (hasFDerivAt_const (c := w) (x := x)) using 1
      ext z
      simp
    let W := fun y => m.g y c e • b - m.g y b e • c
    have hW : HasFDerivAt W (0 : E →L[ℝ] E) x := by
      convert ((hg c e).smul_const b).sub ((hg b e).smul_const c) using 1
      ext z
      simp
    have hh := (hK.hasFDerivAt.smul hW).congr_of_eventuallyEq
      (hspace.mono fun y hy => hy b c e)
    have he := congrArg (fun L : E →L[ℝ] E => L a) hh.fderiv
    simpa only [d,W,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.smulRight_apply,smul_zero,zero_add,hinner] using he
  have hκ : fderiv ℝ κ x = 0 := by
    ext a
    obtain ⟨b,hb,hab,_⟩ := common_perpendicular hdim a a
    obtain ⟨c,hc,hac,hbc⟩ := common_perpendicular hdim a b
    have h := differential_bianchi_at_normal hΓ hzero a b c c
    rw [hD,hD,hD] at h
    have he := congrArg (fun v => ⟪v,b⟫_ℝ) h
    simp only [inner_add_left,inner_zero_left,real_inner_smul_left,inner_sub_left,
      real_inner_self_eq_norm_sq,hab,hac,hbc,zero_mul,mul_zero,sub_zero,zero_sub,sub_self] at he
    have hh : (d a κ x) * (‖c‖^2 * ‖b‖^2) = 0 := by
      simpa only [real_inner_comm c b,hbc,mul_zero,sub_zero,add_zero] using he
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hb)))
  exact hκ ▸ hK.hasFDerivAt

section Atlas

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [CompleteSpace E] [ProperSpace E]

/-- A normal coordinate chart in the atlas centered at the marked point. -/
structure NormalAt (A : MetricAtlas ι E M) (i : ι) (p : M) : Prop where
  source : p ∈ (A.chart i).source
  center : A.chart i p = 0
  zero_connection : (A.metric i).Γ 0 = 0
  radial : ∀ᶠ x in 𝓝 (0 : E), (A.metric i).Γ x x x = 0
  inner_at_center : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ

omit [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M] [CompleteSpace E] [ProperSpace E] in
private theorem NormalAt.zero_mem_target {A : MetricAtlas ι E M} {i : ι} {p : M}
    (h : NormalAt A i p) : (0 : E) ∈ (A.chart i).target :=
  h.center ▸ (A.chart i).map_source h.source

omit [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M] [CompleteSpace E] [ProperSpace E] in
private theorem NormalAt.symm_zero {A : MetricAtlas ι E M} {i : ι} {p : M}
    (h : NormalAt A i p) : (A.chart i).symm (0 : E) = p := by
  rw [← h.center,(A.chart i).left_inv h.source]

omit [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M] [CompleteSpace E] [ProperSpace E] in
private theorem diff_transition_injective (A : MetricAtlas ι E M) {i j : ι} {x : E}
    (hx : x ∈ (A.chart i).target) (hy : (A.chart i).symm x ∈ (A.chart j).source) :
    Function.Injective (fderiv ℝ (A.chart j ∘ (A.chart i).symm) x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  by_contra hne
  have he := A.overlap i j x hx hy u u
  change fderiv ℝ (A.chart j ∘ (A.chart i).symm) x u = 0 at hu
  simp only [hu,map_zero,ContinuousLinearMap.zero_apply] at he
  exact (A.positive i x hx u hne).ne' he.symm

omit [PreconnectedSpace M] in
/-- The space-form coefficient is locally constant without a connectedness assumption. -/
theorem locally_constant_curvature_of_local_distinct_closed_triples (A : MetricAtlas ι E M)
    (hdim : 2 < Module.finrank ℝ E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hnormal : ∀ p : M, ∃ i, NormalAt A i p)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U, b ≠ p → c ≠ p → c ≠ b →
      IsClosed (EinsteinRepeatedAmbientHull.hull A ({p,b,c} : Set M))) :
    ∃ κ : M → ℝ, IsLocallyConstant κ ∧ ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        κ ((A.chart i).symm x) • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  classical
  have hpoint (p : M) : ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target →
      (A.chart i).symm x = p → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
    obtain ⟨j,hj⟩ := hnormal p
    have h0 := hj.zero_mem_target
    obtain ⟨g⟩ := exists_christoffel_shortExponential ((hΓ j 0 h0).of_le (by decide))
    obtain ⟨U,hU,hCU⟩ := hclosed p
    have hb (b : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, (A.chart j).symm (r • b) ∈ U := by
      have hf : Continuous (fun r : ℝ => r • b) := by fun_prop
      have hcont := ((A.chart j).continuousOn_symm 0 h0).continuousAt
        ((A.chart j).open_target.mem_nhds h0)
      have ht : Tendsto (fun r : ℝ => r • b) (𝓝[>] 0) (𝓝 (0 : E)) := by
        simpa only [zero_smul] using (hf.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hh := hcont.tendsto.comp ht
      rw [hj.symm_zero] at hh
      exact hh.eventually hU
    have htarget (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, r • v ∈ (A.chart j).target := by
      have hf : Continuous (fun r : ℝ => r • v) := by fun_prop
      have ht := hf.continuousAt (x := (0 : ℝ))
        ((A.chart j).open_target.mem_nhds (show (0 : ℝ) • v ∈ (A.chart j).target by
          simpa only [zero_smul] using h0))
      exact eventually_nhdsWithin_of_eventually_nhds ht
    have hCh (a b : E) (ha : a ≠ 0) (hsep : ∀ k : ℝ, b ≠ k • a) :
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          IsClosed (EinsteinRepeatedAmbientHull.hull A ((A.chart j).symm '' radialGenerators r a b)) := by
      filter_upwards [hb a, hb b, htarget a, htarget b, self_mem_nhdsWithin] with r hUa hUb hTa hTb hr
      have hr0 : r ≠ 0 := (show 0 < r from hr).ne'
      have hnz (v : E) (hv : v ≠ 0) (hvT : r • v ∈ (A.chart j).target) :
          (A.chart j).symm (r • v) ≠ p := by
        intro he
        have he' := congrArg (A.chart j) he
        rw [(A.chart j).right_inv hvT, hj.center] at he'
        exact hv (by simpa only [smul_zero] using
          smul_right_injective E hr0 (show r • v = r • (0 : E) by simpa using he'))
      have hba : (A.chart j).symm (r • b) ≠ (A.chart j).symm (r • a) := by
        intro he
        have he' := congrArg (A.chart j) he
        rw [(A.chart j).right_inv hTb, (A.chart j).right_inv hTa] at he'
        exact hsep 1 (by simp [smul_right_injective E hr0 he'])
      have hb0 : b ≠ 0 := by simpa only [zero_smul] using hsep 0
      simpa only [radialGenerators,image_insert_eq,image_singleton,hj.symm_zero] using
        hCU ((A.chart j).symm (r • a)) hUa ((A.chart j).symm (r • b)) hUb
          (hnz a ha hTa) (hnz b hb0 hTb) hba
    obtain ⟨k,hk⟩ := space_form_at_center_of_closed_independent_hulls A j hdim g
      (hΓ j 0 h0) hj.zero_connection hj.radial h0 hj.inner_at_center (hg j 0 h0) hCh
    refine ⟨k,?_⟩
    intro i x hx hxp a b c
    have hy : (A.chart i).symm x ∈ (A.chart j).source := hxp.symm ▸ hj.source
    let q := A.chart j ∘ (A.chart i).symm
    let J := fderiv ℝ q x
    have hq0 : q x = 0 := by change A.chart j ((A.chart i).symm x) = 0; rw [hxp,hj.center]
    have hqT : q x ∈ (A.chart j).target := (A.chart j).map_source hy
    have hcurv := riemann_overlap A hx hy (htrans i j x hx hy)
      ((hΓ i x hx).differentiableAt (by decide)) ((hΓ j (q x) hqT).differentiableAt (by decide)) a b c
    have he (v w : E) : ⟪J v,J w⟫_ℝ = (A.metric i).g x v w := by
      have hh := A.overlap i j x hx hy v w
      change (A.metric j).g (q x) (J v) (J w) = _ at hh
      rwa [hq0,hj.inner_at_center] at hh
    apply diff_transition_injective A hx hy
    change J (riemann (A.metric i).Γ x a b c) = _
    change riemann (A.metric j).Γ (q x) (J a) (J b) (J c) =
        J (riemann (A.metric i).Γ x a b c) at hcurv
    rw [← hcurv,hq0,hk,he,he,map_smul,map_sub,map_smul,map_smul]
  choose κ hκ using hpoint
  have hmodel (i : ι) {x : E} (hx : x ∈ (A.chart i).target) :
      ∀ a b c : E, riemann (A.metric i).Γ x a b c =
        κ ((A.chart i).symm x) • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) :=
    hκ ((A.chart i).symm x) i x hx rfl
  have hdiff (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      HasFDerivAt (κ ∘ (A.chart i).symm) (0 : E →L[ℝ] ℝ) x := by
    obtain ⟨j,hj⟩ := hnormal ((A.chart i).symm x)
    have h0 := hj.zero_mem_target
    have hm0 : (0 : E) ∈ (A.metric j).domain := A.domain j ▸ h0
    have hS : ∀ᶠ y in 𝓝 (0 : E), ∀ a b c, riemann (A.metric j).Γ y a b c =
        (κ ∘ (A.chart j).symm) y • ((A.metric j).g y b c • a - (A.metric j).g y a c • b) :=
      eventually_of_mem ((A.chart j).open_target.mem_nhds h0) fun _ hy => hmodel j hy
    have hder := hasFDerivAt_zero_of_space_form (A.metric j) hdim hm0 (hΓ j 0 h0)
      hj.zero_connection hj.inner_at_center (κ ∘ (A.chart j).symm) hS
    let q := A.chart j ∘ (A.chart i).symm
    have hq0 : q x = 0 := hj.center
    have hq := ((A.smooth i j x hx hj.source).differentiableAt (by decide)).hasFDerivAt
    have h' := (hq0.symm ▸ hder : HasFDerivAt (κ ∘ (A.chart j).symm) (0 : E →L[ℝ] ℝ) (q x)).comp x hq
    have he : (κ ∘ (A.chart i).symm) =ᶠ[𝓝 x] (κ ∘ (A.chart j).symm) ∘ q := by
      have hi := (A.chart i).open_target.mem_nhds hx
      have hj' : ∀ᶠ y in 𝓝 x, (A.chart i).symm y ∈ (A.chart j).source :=
        ((A.chart i).continuousOn_symm x hx).continuousAt hi |>.eventually
          ((A.chart j).open_source.mem_nhds hj.source)
      filter_upwards [hj'] with y hy
      simp only [q,Function.comp_apply,(A.chart j).left_inv hy]
    simpa only [ContinuousLinearMap.zero_comp] using h'.congr_of_eventuallyEq he
  have hloc : IsLocallyConstant κ := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro k
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨i,hi⟩ := A.covers p
    let T := (A.chart i).target
    have hT : IsOpen T := (A.chart i).open_target
    have hW : IsOpen (T ∩ (κ ∘ (A.chart i).symm) ⁻¹' {k}) :=
      hT.isOpen_inter_preimage_of_fderiv_eq_zero
        (fun x hx => (hdiff i x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hdiff i x hx).fderiv) _
    have hpW : A.chart i p ∈ T ∩ (κ ∘ (A.chart i).symm) ⁻¹' {k} := by
      refine ⟨(A.chart i).map_source hi,?_⟩
      simpa only [mem_preimage,Function.comp_apply,(A.chart i).left_inv hi] using hp
    have hpre := ((A.chart i).continuousOn p hi).continuousAt
      ((A.chart i).open_source.mem_nhds hi) |>.eventually (hW.mem_nhds hpW)
    filter_upwards [hpre,(A.chart i).open_source.mem_nhds hi] with y hy hyi
    have h := hy.2
    simpa only [mem_preimage,Function.comp_apply,(A.chart i).left_inv hyi] using h
  exact ⟨κ, hloc, fun i x hx => hmodel i hx⟩

/-- Closedness of sufficiently small distinct three-point hulls containing each
marked point forces one sectional curvature constant across the atlas. -/
theorem constant_curvature_of_local_distinct_closed_triples (A : MetricAtlas ι E M)
    (hdim : 2 < Module.finrank ℝ E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hnormal : ∀ p : M, ∃ i, NormalAt A i p)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U, b ≠ p → c ≠ p → c ≠ b →
      IsClosed (EinsteinRepeatedAmbientHull.hull A ({p,b,c} : Set M))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  obtain ⟨κ, hκ, hmodel⟩ :=
    locally_constant_curvature_of_local_distinct_closed_triples A hdim hΓ hg htrans hnormal hclosed
  obtain ⟨k, hk⟩ := hκ.exists_eq_const
  exact ⟨k, fun i x hx a b c => by
    simpa only [hk, Function.const_apply] using hmodel i x hx a b c⟩

/-- Closedness of sufficiently small three-point hulls containing each
marked point forces one sectional curvature constant across the atlas. -/
theorem constant_curvature_of_local_closed_triples (A : MetricAtlas ι E M)
    (hdim : 2 < Module.finrank ℝ E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hnormal : ∀ p : M, ∃ i, NormalAt A i p)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      IsClosed (EinsteinRepeatedAmbientHull.hull A ({p,b,c} : Set M))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) :=
  constant_curvature_of_local_distinct_closed_triples A hdim hΓ hg htrans hnormal (by
    intro p
    obtain ⟨U, hU, hclosedU⟩ := hclosed p
    exact ⟨U, hU, fun b hb c hc _ _ _ => hclosedU b hb c hc⟩)

/-- Rigidity under local compactness of all small three-point hulls. -/
theorem constant_curvature_of_local_compact_triples (A : MetricAtlas ι E M)
    (hdim : 2 < Module.finrank ℝ E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hnormal : ∀ p : M, ∃ i, NormalAt A i p)
    (hcompact : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      IsCompact (EinsteinRepeatedAmbientHull.hull A ({a,b,c} : Set M))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  apply constant_curvature_of_local_closed_triples A hdim hΓ hg htrans hnormal
  intro p
  obtain ⟨U,hU,hC⟩ := hcompact p
  exact ⟨U,hU,fun b hb c hc => (hC p (mem_of_mem_nhds hU) b hb c hc).isClosed⟩

end Atlas

#print axioms KKM.CubicHullSchur.hasFDerivAt_zero_of_space_form
#print axioms KKM.CubicHullSchur.constant_curvature_of_local_compact_triples

end
end KKM.CubicHullSchur
