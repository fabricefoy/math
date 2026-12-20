import RadialJacobiIsometry

/-! Passing from equal radial pullbacks to a local metric isometry. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace KKM.RadialJacobiIsometry

open GaussLemma ShortGeodesicChart VariationalFlow

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The actual radial exponential is a local chart, with differentiable
forward and inverse maps on sufficiently small open domains. -/
theorem exists_radial_homeomorph {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p,0)) :
    ∃ e : PartialHomeomorph E E, 0 ∈ e.source ∧ e 0 = p ∧
      (e : E → E) = (fun v => g.endpoint (p,v)) ∧
      (∀ v ∈ e.source, ContDiffAt ℝ 1 (e : E → E) v) ∧
      ∀ x ∈ e.target, ContDiffAt ℝ 1 (e.symm : E → E) x := by
  obtain ⟨U,hU,hp,_,_,D,hD,hDc⟩ := shortExponential_differentiable g hV
  let j (v : E) := (p,v)
  let e₀ (v : E) := g.endpoint (p,v)
  let V := j ⁻¹' U
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hV₀ : IsOpen V := hU.preimage hj
  have hz : (0 : E) ∈ V := hp
  let inj : E →L[ℝ] (E × E) := (0 : E →L[ℝ] E).prod (id ℝ E)
  let W (v : E) := (fst ℝ E E).comp ((D (p,v) 1).comp inj)
  have hW (v : E) (hv : v ∈ V) : HasFDerivAt e₀ (W v) v := by
    have hd : HasFDerivAt j inj v := (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
    exact (fst ℝ E E).hasFDerivAt.comp v (((hD _ hv).2 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).2.comp v hd)
  have hw : ContinuousOn W V :=
    continuousOn_const.clm_comp ((hDc 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) |>.comp hj.continuousOn
      (fun _ hv => hv)).clm_comp continuousOn_const)
  have hreg : ContDiffOn ℝ 1 e₀ V := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hV₀).mpr ⟨?_,by simp,?_⟩
    · exact fun v hv => (hW v hv).differentiableAt.differentiableWithinAt
    · exact contDiffOn_zero.mpr (hw.congr fun v hv => (hW v hv).fderiv)
  have h0 := hreg.contDiffAt (hV₀.mem_nhds hz)
  let L := ContinuousLinearEquiv.refl ℝ E
  have hd₀ : HasFDerivAt e₀ (L : E →L[ℝ] E) 0 := g.endpoint_velocity_deriv.hasFDerivAt
  let e := h0.toPartialHomeomorph e₀ hd₀ le_rfl
  have hsource : (0 : E) ∈ e.source :=
    h0.mem_toPartialHomeomorph_source hd₀ le_rfl
  have hi : ContDiffAt ℝ 1 (e.symm : E → E) (e₀ 0) := h0.to_localInverse hd₀ le_rfl
  obtain ⟨S,hS,hSo,hSc⟩ := _root_.eventually_nhds_iff.mp (hi.eventually (by norm_num))
  let e' := (e.symm.restr S).symm.restr V
  have ht : e₀ 0 ∈ e.target := e.map_source hsource
  refine ⟨e',?_,g.endpoint_at_rest,rfl,?_,?_⟩
  · rw [PartialHomeomorph.restr_source' _ V hV₀]
    change 0 ∈ (e.symm.restr S).target ∧ 0 ∈ V
    refine ⟨?_,hz⟩
    have hx : e₀ 0 ∈ (e.symm.restr S).source := by
      rw [e.symm.restr_source' S hSo]
      exact ⟨ht,hSc⟩
    have hm := (e.symm.restr S).map_source hx
    change e.symm (e 0) ∈ _ at hm
    rwa [e.left_inv hsource] at hm
  · intro v hv
    change v ∈ ((e.symm.restr S).symm.restr V).source at hv
    rw [PartialHomeomorph.restr_source' _ V hV₀] at hv
    exact hreg.contDiffAt (hV₀.mem_nhds hv.2)
  · intro x hx
    have hm : x ∈ (e.symm.restr S).source := by
      change x ∈ (((e.symm.restr S).symm.restr V).toPartialEquiv).target at hx
      rw [PartialHomeomorph.restr_toPartialEquiv,PartialEquiv.restr_target] at hx
      exact hx.1
    rw [e.symm.restr_source' S hSo] at hm
    exact hS x hm.2

/-- A coordinate local diffeomorphism preserving the metric up to a
constant multiplier. Both directions are continuously differentiable. -/
structure LocalMetricIsometry (m : MetricConnection E) (n : MetricConnection F) (scale : ℝ) where
  chart : PartialHomeomorph E F
  source_domain : chart.source ⊆ m.domain
  target_domain : chart.target ⊆ n.domain
  smooth : ∀ x ∈ chart.source, ContDiffAt ℝ 1 (chart : E → F) x
  inverse_smooth : ∀ y ∈ chart.target, ContDiffAt ℝ 1 (chart.symm : F → E) y
  metric : ∀ x ∈ chart.source, ∀ a b,
    m.g x a b = scale * n.g (chart x)
      (fderiv ℝ (chart : E → F) x a) (fderiv ℝ (chart : E → F) x b)

/-- Equality of radial pullbacks yields a local metric isometry
given by the two radial exponential charts. -/
theorem local_isometry_of_radial_equality (m : MetricConnection E) (n : MetricConnection F)
    (p : E) (q : F)
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (k : ShortExponential (christoffelAcceleration n.Γ) q)
    (hm : ContDiffAt ℝ 2 m.Γ p) (hn : ContDiffAt ℝ 2 n.Γ q)
    (hdm : m.domain ∈ 𝓝 p) (hdn : n.domain ∈ 𝓝 q)
    (T : E ≃L[ℝ] F) (scale : ℝ)
    (hR : ∀ᶠ v in 𝓝 (0 : E), ∀ a b,
      let e := fun v => g.endpoint (p,v)
      let f := fun v => k.endpoint (q,v)
      m.g (e v) (fderiv ℝ e v a) (fderiv ℝ e v b) =
        scale * n.g (f (T v)) (fderiv ℝ f (T v) (T a)) (fderiv ℝ f (T v) (T b))) :
    ∃ L : LocalMetricIsometry m n scale, p ∈ L.chart.source ∧ L.chart p = q := by
  obtain ⟨e,he₀,hep,he,heD,heI⟩ := exists_radial_homeomorph g (christoffel_spray_contDiffAt hm)
  obtain ⟨f,hf₀,hfq,hf,hfD,hfI⟩ := exists_radial_homeomorph k (christoffel_spray_contDiffAt hn)
  let t := T.toHomeomorph.toPartialHomeomorph
  let G := e.symm.trans (t.trans f)
  have hp : p ∈ e.target := hep ▸ e.map_source he₀
  have hlog : e.symm p = 0 := hep ▸ e.left_inv he₀
  have hG : p ∈ G.source := by
    change p ∈ e.target ∧ (e.symm p ∈ (univ : Set E) ∧ T (e.symm p) ∈ f.source)
    simp [hp,hlog,hf₀]
  have hGq : G p = q := by
    change f (T (e.symm p)) = q
    simpa only [hlog,map_zero] using hfq
  have hlogT : Tendsto e.symm (𝓝 p) (𝓝 0) := hlog ▸ (heI _ hp).continuousAt.tendsto
  have hmapT : Tendsto G (𝓝 p) (𝓝 q) := by
    have h := (G.continuousOn_toFun _ hG).continuousAt (G.open_source.mem_nhds hG)
    exact hGq ▸ h.tendsto
  obtain ⟨S,hS,hSo,hs⟩ := _root_.eventually_nhds_iff.mp
    ((hlogT.eventually hR).and
      ((show ∀ᶠ x in 𝓝 p, x ∈ m.domain from hdm).and
        (hmapT.eventually (show ∀ᶠ y in 𝓝 q, y ∈ n.domain from hdn))))
  let C := G.restr S
  have hc (x : E) (hx : x ∈ C.source) : x ∈ G.source ∧ x ∈ S := by
    simpa only [C,PartialHomeomorph.restr_source' _ S hSo] using hx
  have hgdom (x : E) (hx : x ∈ G.source) :
      x ∈ e.target ∧ T (e.symm x) ∈ f.source := ⟨hx.1,hx.2.2⟩
  refine ⟨⟨C,fun x hx => (hS x (hc x hx).2).2.1,?_,?_,?_,?_⟩,
    by rw [PartialHomeomorph.restr_source' _ S hSo]; exact ⟨hG,hs⟩,hGq⟩
  · intro y hy
    have hy' := C.map_target hy
    have h := (hS _ (hc _ hy').2).2.2
    change C (C.symm y) ∈ n.domain at h
    rwa [C.right_inv hy] at h
  · intro x hx
    obtain ⟨he',hf'⟩ := hgdom x (hc x hx).1
    change ContDiffAt ℝ 1 (f ∘ T ∘ e.symm) x
    exact (hfD _ hf').comp x (T.contDiff.contDiffAt.comp x (heI _ he'))
  · intro y hy
    let x := C.symm y
    obtain ⟨he',hf'⟩ := hgdom x (hc x (C.map_target hy)).1
    have hright : f (T (e.symm x)) = y := C.right_inv hy
    have hyf : y ∈ f.target := hright ▸ f.map_source hf'
    have heq : T.symm (f.symm y) = e.symm x := by
      rw [← hright,f.left_inv hf',T.symm_apply_apply]
    have hv : T.symm (f.symm y) ∈ e.source := by rw [heq]; exact e.map_target he'
    change ContDiffAt ℝ 1 (e ∘ T.symm ∘ f.symm) y
    exact (heD _ hv).comp y (T.symm.contDiff.contDiffAt.comp y (hfI _ hyf))
  · intro x hx a b
    obtain ⟨he',hf'⟩ := hgdom x (hc x hx).1
    let v := e.symm x
    let D := fderiv ℝ (e.symm : E → E) x
    have hd := (heI _ he').differentiableAt (by norm_num)
    have hDx : (fderiv ℝ (e : E → E) v).comp D = id ℝ E := by
      have hh := ((heD v (e.map_target he')).differentiableAt (by norm_num)).hasFDerivAt.comp x
        hd.hasFDerivAt
      have heq : e ∘ e.symm =ᶠ[𝓝 x] _root_.id :=
        Filter.eventually_of_mem (e.open_target.mem_nhds he') fun y hy => e.right_inv hy
      exact (hh.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
    have hDa (a : E) : fderiv ℝ (e : E → E) v (D a) = a :=
      congrArg (fun L : E →L[ℝ] E => L a) hDx
    have hC : fderiv ℝ (C : E → F) x =
        (fderiv ℝ (f : F → F) (T v)).comp (T.toContinuousLinearMap.comp D) :=
      (((hfD _ hf').differentiableAt (by norm_num)).hasFDerivAt.comp x
        (T.hasFDerivAt.comp x hd.hasFDerivAt)).fderiv
    have hh := (hS x (hc x hx).2).1 (D a) (D b)
    dsimp only at hh
    rw [← he,← hf] at hh
    have hev : e v = g.endpoint (p,v) := congrFun he v
    have hfv : f (T v) = k.endpoint (q,T v) := congrFun hf (T v)
    rw [← hev,← hfv] at hh
    rw [hDa,hDa,show e v = x from e.right_inv he'] at hh
    rw [hC]
    exact hh

end KKM.RadialJacobiIsometry
