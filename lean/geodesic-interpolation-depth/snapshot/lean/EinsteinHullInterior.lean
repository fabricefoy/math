import EinsteinRankOneDescent

/-! The interior of the closure is attained by finite interpolations.
The argument works in a short geodesic chart with no curvature sign condition. -/

open Filter Metric Set
open scoped Topology BigOperators

namespace KKM.EinsteinHullInterior

open ShortGeodesicChart ShortHullContact ShortSegmentMinimization HullInterpolation
  ShortHullTrapping CovariantJacobi VariationalFlow EinsteinRankOneDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open private KKM.EinsteinRankOneDescent.PairAffine KKM.EinsteinRankOneDescent.eventually_pair_affine
  KKM.EinsteinRankOneDescent.affine_reverse KKM.EinsteinRankOneDescent.glue_from_first
  KKM.EinsteinRankOneDescent.pairs_near_of_coordinateBall from EinsteinRankOneDescent

private theorem opposite_log_segment {A : E × E → E} {p : E} (g : ShortExponential A p)
    {x a b : E} (hax : KKM.EinsteinRankOneDescent.PairAffine g a x)
    (hxa : KKM.EinsteinRankOneDescent.PairAffine g x a) (hxb : (x,b) ∈ g.segmentDomain)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hlog : pairLog g x b = (-c) • pairLog g x a) :
    ∃ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t = x := by
  let z := g.endpointChart.symm (a,x)
  let w := g.endpointChart.symm (x,b)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hpos : (g.path z 1).1 = (g.path w 0).1 :=
    (g.segment_one hax.1).trans (g.segment_zero hxb).symm
  have hr : (g.path z 1).2 = -pairLog g x a := by
    have hh := congrArg Prod.snd (KKM.EinsteinRankOneDescent.affine_reverse g hxa h1)
    simpa only [z, AffineSubchord.affinePhase, mul_one, zero_sub, add_neg_cancel,
      neg_one_smul, g.initial _ hxa.1.1.2, pairLog] using hh
  have hv : (g.path w 0).2 = c • (g.path z 1).2 := by
    rw [g.initial w hxb.1.2,hr]
    simpa only [neg_smul,smul_neg] using hlog
  have hc₂ : |1+c| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨θ,hθ,v,hvchart,hva,hvb,hpre,_⟩ :=
    KKM.EinsteinRankOneDescent.glue_from_first g hax.1.1.2 hxb.1.2 hc hpos hv
      (hax.2.2 _ hc₂).1 (hax.2.2 _ hc₂).2
  change v.1 = g.segment (a,x) 0 at hva
  change (g.path v 1).1 = g.segment (x,b) 1 at hvb
  rw [g.segment_zero hax.1] at hva
  rw [g.segment_one hxb] at hvb
  have he : g.endpointChart v = (a,b) := Prod.ext hva hvb
  have hinv := g.endpointChart.left_inv hvchart
  rw [he] at hinv
  refine ⟨θ,hθ,?_⟩
  have hm := congrArg Prod.fst (hpre h1)
  change g.segment (a,x) 1 = _ at hm
  rw [g.segment_one hax.1] at hm
  simpa only [ShortExponential.segment,hinv,AffineSubchord.affinePhase,sub_zero,zero_add,mul_one] using hm.symm

omit [CompleteSpace E] in
private theorem endpoint_strict_at_rest {A : E × E → E} {p x : E}
    (g : ShortExponential A p) (hx : (x,0) ∈ g.source)
    (hC : ContDiffAt ℝ 1 g.endpoint (x,0))
    (hv : HasFDerivAt (fun v => g.endpoint (x,v)) (ContinuousLinearMap.id ℝ E) 0) :
    HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x,0) := by
  let D := fderiv ℝ g.endpoint (x,0)
  have hD : HasStrictFDerivAt g.endpoint D (x,0) := hC.hasStrictFDerivAt le_rfl
  let A₁ := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)
  let A₂ := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  have hd₁ : HasFDerivAt (fun y : E => (y,(0 : E))) A₁ x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
  have hd₂ : HasFDerivAt (fun y : E => (x,y)) A₂ 0 :=
    (hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0)
  have hfirst : D.comp A₁ = ContinuousLinearMap.id ℝ E := by
    have h := hD.hasFDerivAt.comp x hd₁
    apply h.unique
    refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
    have hn : ∀ᶠ y in 𝓝 x, (y,(0 : E)) ∈ g.source :=
      hd₁.continuousAt.eventually (g.source_open.mem_nhds hx)
    exact hn.mono fun y hy => (congrArg Prod.fst (g.stationary y hy 1 (by simp)))
  have hsecond : D.comp A₂ = ContinuousLinearMap.id ℝ E :=
    (hD.hasFDerivAt.comp 0 hd₂).unique hv
  have he₁ (u : E) : D (u,0) = u := congrFun (congrArg DFunLike.coe hfirst) u
  have he₂ (v : E) : D (0,v) = v := congrFun (congrArg DFunLike.coe hsecond) v
  have he : D = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change D (u,v) = u+v
    rw [show (u,v) = (u,0)+(0,v) by simp, map_add,he₁,he₂]
  exact he ▸ hD

private theorem radialStep_strict_at {A : E × E → E} {p x y : E}
    (g : ShortExponential A p) (hxx : (x,x) ∈ g.segmentDomain)
    (hEnd : HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x,0))
    (hInv : ContDiffAt ℝ 1 g.endpointChart.symm (x,y)) :
    radialStep g y (x,0) = x ∧ HasStrictFDerivAt (radialStep g y)
      (ContinuousLinearMap.fst ℝ E ℝ +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (pairLog g x y)) (x,0) := by
  let v := pairLog g x y
  have ha : HasStrictFDerivAt (fun z : E × ℝ => (z.1,y))
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (0 : E × ℝ →L[ℝ] E)) (x,0) :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasStrictFDerivAt.prodMk (hasStrictFDerivAt_const y _)
  have hb := (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt.comp (x,(0 : ℝ))
    ((hInv.hasStrictFDerivAt le_rfl).comp (x,(0 : ℝ)) ha)
  have hs := (ContinuousLinearMap.snd ℝ E ℝ).hasStrictFDerivAt.smul hb
  have hs' : HasStrictFDerivAt (fun z : E × ℝ => z.2 • (g.endpointChart.symm (z.1,y)).2)
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight v) (x,0) := by simpa [v,pairLog] using hs
  have harg := (ContinuousLinearMap.fst ℝ E ℝ).hasStrictFDerivAt.prodMk hs'
  have hE : HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x,(0 : ℝ) • v) := by
    simpa only [zero_smul] using hEnd
  refine ⟨?_,hE.comp (x,(0 : ℝ)) harg⟩
  simp only [radialStep,zero_smul,ShortExponential.endpoint,g.stationary x hxx.2.2 1 (by simp)]

open Module

private theorem span_logs_of_dense_interior [FiniteDimensional ℝ E]
    {A : E × E → E} {p x : E} (g : ShortExponential A p) {H : Set E}
    (hx : x ∈ interior (closure H))
    (hd : ∀ y ∈ closure H, (x,y) ∈ g.segmentDomain) :
    Submodule.span ℝ (pairLog g x '' H) = ⊤ := by
  let L := Submodule.span ℝ (pairLog g x '' H)
  have hlogs (y : E) (hy : y ∈ closure H) : pairLog g x y ∈ L := by
    have hc := (pairLog_continuousAt g (hd y hy).1.1).comp₂
      (show ContinuousAt (fun _ : E => x) y from continuousAt_const) continuousAt_id
    exact closure_minimal Submodule.subset_span L.closed_of_finiteDimensional
      (mem_closure_image hc hy)
  have hxx := hd x (interior_subset hx)
  have hE₀ : g.endpoint (x,0) = x := congrArg Prod.fst (g.stationary x hxx.2.2 1 (by simp))
  have hN : ∀ᶠ v : E in 𝓝 0, g.endpoint (x,v) ∈ interior (closure H) := by
    have hc := (continuousAt_endpoint_slice g hxx.2.1).tendsto
    rw [hE₀] at hc
    exact hc.eventually (isOpen_interior.mem_nhds hx)
  have hs : ∀ᶠ v : E in 𝓝 0, (x,v) ∈ g.endpointChart.source :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (g.endpointChart.open_source.mem_nhds hxx.2.1)
  have hL : ∀ᶠ v : E in 𝓝 0, v ∈ L := (hN.and hs).mono fun v hv => by
    rw [← log_endpoint g hv.2]
    exact hlogs _ (interior_subset hv.1)
  exact L.eq_top_of_nonempty_interior' ⟨0,mem_interior_iff_mem_nhds.mpr hL⟩

private noncomputable def iterateAt {A : E × E → E} {p : E} {n : ℕ}
    (g : ShortExponential A p) (x : E) (y : Fin n → E) (t : Fin n → ℝ) : List (Fin n) → E
  | [] => x
  | i :: is => radialStep g (y i) (iterateAt g x y t is, t i)

set_option maxHeartbeats 900000 in
/-- Density at an interior point supplies a basis of logarithms of
actual points of H. Positive-time interpolation along this basis opens
a subset of H. -/
private theorem interior_nonempty_of_dense_interior [FiniteDimensional ℝ E]
    {A : E × E → E} {p x : E} (g : ShortExponential A p) {H : Set E}
    (hx : x ∈ H) (hx' : x ∈ interior (closure H))
    (hd : ∀ y ∈ closure H, (x,y) ∈ g.segmentDomain)
    (hEnd : HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x,0))
    (hInv : ∀ y ∈ H, ContDiffAt ℝ 1 g.endpointChart.symm (x,y))
    (hrad : ∀ y ∈ H, ∀ᶠ ab in 𝓝 (x,y), ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, radialStep g ab.2 (ab.1,t) = g.segment ab t)
    (hseg : ∀ ab ∈ g.segmentDomain, ab.1 ∈ H → ab.2 ∈ H →
      ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ H) :
    (interior H).Nonempty := by
  classical
  let n := finrank ℝ E
  have htop : ⊤ ≤ Submodule.span ℝ (pairLog g x '' H) := by
    rw [span_logs_of_dense_interior g hx' hd]
  let b₀ := Basis.ofSpan htop
  letI := FiniteDimensional.fintypeBasisIndex b₀
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b : Basis (Fin n) ℝ E := b₀.reindex e
  have hb (i : Fin n) : b i ∈ pairLog g x '' H :=
    Basis.ofSpan_subset htop ⟨e.symm i,(Basis.reindex_apply b₀ e i).symm⟩
  choose y hy he using hb
  let proj (i : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hD (l : List (Fin n)) :
      iterateAt g x y 0 l = x ∧
      HasStrictFDerivAt (fun t => iterateAt g x y t l)
        ((l.map fun i => (proj i).smulRight (b i)).sum) 0 ∧
      ∀ᶠ t : Fin n → ℝ in 𝓝 0, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → iterateAt g x y t l ∈ H := by
    induction l with
    | nil => exact ⟨rfl,hasStrictFDerivAt_const x 0,.of_forall fun _ _ => hx⟩
    | cons i l ih =>
      obtain ⟨h₀,hd',hm⟩ := ih
      obtain ⟨hbase,hds⟩ := radialStep_strict_at g (hd x (subset_closure hx)) hEnd (hInv _ (hy i))
      have harg := hd'.prodMk (proj i).hasStrictFDerivAt
      have heq : (iterateAt g x y 0 l,proj i 0) = (x,0) := by rw [h₀,map_zero]
      rw [← heq,he i] at hds
      have hh := hds.comp 0 harg
      refine ⟨by simpa only [iterateAt,h₀,Pi.zero_apply] using hbase,?_,?_⟩
      · convert hh using 1
        apply ContinuousLinearMap.ext
        intro t
        simp [proj,add_comm]
      · have hc : Tendsto (fun t => (iterateAt g x y t l,y i)) (𝓝 0) (𝓝 (x,y i)) := by
          simpa only [h₀] using hd'.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x := y i))
        filter_upwards [hm,hc.eventually (hrad (y i) (hy i))] with t ht htRad hpos
        have htime := Ioo_subset_Icc_self (hpos i)
        rw [iterateAt,htRad.2 _ htime]
        exact hseg _ htRad.1 (ht hpos) (hy i) _ htime
  have hh := hD (List.finRange n)
  have hsum : (((List.finRange n).map fun i => (proj i).smulRight (b i)).sum) =
      (b.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E) := by
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply,proj]
    exact (b.equivFun_symm_apply t).symm
  exact HullContactGeometry.interior_nonempty_of_local_positive_interpolation
    (hsum ▸ hh.2.1) hh.2.2

set_option maxHeartbeats 650000 in
private theorem mem_of_interior_closure {A : E × E → E} {p x : E}
    (g : ShortExponential A p) {H : Set E}
    (hx : x ∈ interior (closure H)) (hInt : (interior H).Nonempty)
    (hpair : ∀ a ∈ closure H, ∀ b ∈ closure H, KKM.EinsteinRankOneDescent.PairAffine g a b)
    (hseg : ∀ ab ∈ g.segmentDomain, ab.1 ∈ H → ab.2 ∈ H →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ H) : x ∈ H := by
  have hxQ := interior_subset hx
  obtain ⟨y,hy⟩ := hInt
  let u := pairLog g x y
  let ex (v : E) := g.endpoint (x,v)
  let D : Set E := (fun v : E => (x,v)) ⁻¹' g.endpointChart.source
  let J := D ∩ ex ⁻¹' interior H
  have hDo : IsOpen D := g.endpointChart.open_source.preimage (continuous_const.prodMk continuous_id)
  have hJ : IsOpen J :=
    (show ContinuousOn ex D from fun v hv =>
      (continuousAt_endpoint_slice g hv).continuousWithinAt).isOpen_inter_preimage hDo isOpen_interior
  have hxy := (hpair x hxQ y (subset_closure (interior_subset hy))).1
  have huS : (x,u) ∈ g.endpointChart.source := by
    have hh := g.endpointChart.map_target hxy.1.1
    have he : (x,u) = g.endpointChart.symm (x,y) :=
      Prod.ext (g.inverse_initial_position hxy.1.1).symm rfl
    exact he.symm ▸ hh
  have hu : u ∈ J := ⟨huS,by
    change g.endpoint (x,u) ∈ interior H
    rwa [endpoint_log g hxy.1.1]⟩
  have hxx := (hpair x hxQ x hxQ).1
  have hex₀ : ex 0 = x := congrArg Prod.fst (g.stationary x hxx.2.2 1 (by simp))
  have hc : ContinuousAt (fun c : ℝ => (-c) • u) 0 :=
    (continuous_neg.smul continuous_const).continuousAt
  have hOpp : ∀ᶠ c : ℝ in 𝓝 0, (-c) • u ∈ D ∧ ex ((-c) • u) ∈ interior (closure H) := by
    have hz : (-(0 : ℝ)) • u = 0 := by simp
    have he := (continuousAt_endpoint_slice g hxx.2.1).comp_of_eq hc hz
    have he' : ∀ᶠ c : ℝ in 𝓝 0, ex ((-c) • u) ∈ interior (closure H) := by
      have hh := he.tendsto
      change Tendsto (fun c : ℝ => ex ((-c) • u)) (𝓝 0) (𝓝 (ex ((-(0 : ℝ)) • u))) at hh
      rw [hz,hex₀] at hh
      exact hh.eventually (isOpen_interior.mem_nhds hx)
    have hs := hc.tendsto
    rw [hz] at hs
    exact (hs.eventually (hDo.mem_nhds hxx.2.1)).and he'
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp hOpp
  let c := min (ε/2) 1
  have hc₀ : 0 < c := lt_min (half_pos hε) zero_lt_one
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hcb : c ∈ ball (0 : ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hc₀]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨hvs,hq⟩ := hsmall hcb
  let W := D ∩ (fun v : E => (-(c⁻¹)) • v) ⁻¹' J
  have hW : IsOpen W := hDo.inter (hJ.preimage (continuous_const_smul _))
  have hvW : (-c) • u ∈ W := by
    refine ⟨hvs,?_⟩
    change (-(c⁻¹)) • ((-c) • u) ∈ J
    rwa [smul_smul,neg_mul_neg,inv_mul_cancel₀ hc₀.ne',one_smul]
  have ho : IsOpen (ex '' W) := isOpen_endpoint_slice g hW (fun v hv => hv.1)
  obtain ⟨b,⟨v,hv,rfl⟩,hb⟩ := mem_closure_iff.mp (interior_subset hq)
    (ex '' W) ho ⟨_,hvW,rfl⟩
  let a := ex ((-(c⁻¹)) • v)
  have ha : a ∈ H := interior_subset hv.2.2
  have hlog : pairLog g x (ex v) = (-c) • pairLog g x a := by
    rw [log_endpoint g hv.1,log_endpoint g hv.2.1,smul_smul,neg_mul_neg,mul_inv_cancel₀ hc₀.ne',one_smul]
  obtain ⟨t,ht,he⟩ := opposite_log_segment g (hpair a (subset_closure ha) x hxQ)
    (hpair x hxQ a (subset_closure ha)) (hpair x hxQ (ex v) (subset_closure hb)).1
    hc₀ hc₁ hlog
  exact he ▸ hseg (a,ex v) (hpair a (subset_closure ha) (ex v) (subset_closure hb)).1
    ha hb t (Ioo_subset_Icc_self ht)

set_option maxHeartbeats 1250000 in
/-- In a common short-geodesic trapping neighborhood the ordinary
finite-stage hull contains the interior of its closure. No curvature or
rank condition is needed. -/
theorem exists_trap_interior_subset_hull [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) :
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ S ⊆ coordinateBall e p r,
      interior (closure (shortHull g S)) ⊆ shortHull g S := by
  have hV := christoffel_spray_contDiffAt hΓ
  have hquad (x v : E) (k : ℝ) :
      christoffelAcceleration Γ (x,k • v) = k ^ 2 • christoffelAcceleration Γ (x,v) := by
    simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two]
  obtain ⟨U,hU,hUp,hdiag,_⟩ := exists_contact_neighborhood g hV hquad
  have hNear : ∀ᶠ ab : E × E in 𝓝 (p,p), ab.1 ∈ U ∧ ab.2 ∈ U :=
    (continuous_fst.continuousAt (x := (p,p)).eventually (hU.mem_nhds hUp)).and
      (continuous_snd.continuousAt (x := (p,p)).eventually (hU.mem_nhds hUp))
  have hEnd : ∀ᶠ ab : E × E in 𝓝 (p,p), ContDiffAt ℝ 1 g.endpointPair (ab.1,0) := by
    have h := (continuous_fst.prodMk continuous_const :
      Continuous (fun ab : E × E => (ab.1,(0 : E)))).continuousAt (x := (p,p))
    exact h.eventually ((endpointPair_contDiffAt g hV).eventually (by norm_num))
  obtain ⟨W,hW,hWo,hWp⟩ := _root_.eventually_nhds_iff.mp
    (hNear.and ((KKM.EinsteinRankOneDescent.eventually_pair_affine g hΓ).and
      ((eventually_radialStep_eq_segment g hV hquad).and
        (((endpointInverse_contDiffAt g hV).eventually (by norm_num)).and hEnd))))
  obtain ⟨δ,hδ,hpair⟩ := KKM.EinsteinRankOneDescent.pairs_near_of_coordinateBall e (hWo.mem_nhds hWp)
  obtain ⟨ρ,hρ,htrap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro r hr S hS x hx
  let H := shortHull g S
  let Q := closure H
  obtain ⟨hbound,_,_⟩ := compact_closed_shortHull e g hS (htrap r (hr.trans (min_le_right _ _)))
  have hsmall : Q ⊆ coordinateBall e p δ :=
    fun q hq => (hbound hq).trans (hr.trans (min_le_left _ _))
  have hw (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) : (a,b) ∈ W :=
    hpair a (hsmall ha) b (hsmall hb)
  have haff (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) :
      KKM.EinsteinRankOneDescent.PairAffine g a b := (hW _ (hw a ha b hb)).2.1
  obtain ⟨a,haI,haH⟩ := mem_closure_iff.mp (interior_subset hx) (interior Q) isOpen_interior hx
  have haQ := subset_closure haH
  have haData := hW _ (hw a haQ a haQ)
  have hdiff : ContDiffAt ℝ 1 g.endpoint (a,0) := contDiffAt_snd.comp _ haData.2.2.2.2
  have hstrict := endpoint_strict_at_rest g (haff a haQ a haQ).1.2.2 hdiff
    (hdiag a haData.1.1).1
  have hInt := interior_nonempty_of_dense_interior g haH haI
    (fun y hy => (haff a haQ y hy).1) hstrict
    (fun y hy => (hW _ (hw a haQ y (subset_closure hy))).2.2.2.1)
    (fun y hy => (show ∀ᶠ ab in 𝓝 (a,y), ab ∈ W from
      hWo.mem_nhds (hw a haQ y (subset_closure hy))).mono fun ab hab => (hW _ hab).2.2.1) (shortHull_segmentClosed g S)
  exact mem_of_interior_closure g hx hInt haff (shortHull_segmentClosed g S)

open EinsteinFourJetIncidence (Good)
open EinsteinFourJetSection (Parameters parametrization)
open CoordinateMetricJet EinsteinRadialHull
open EinsteinCubicVariation (metricThirdPart)

local notation "ι4" => EinsteinStationarySecondJet.I
local notation "V4" => EinsteinFourJetIncidence.V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1250000 in
/-- In a uniform trapping neighborhood of a good compatible Einstein
four-jet, the ordinary hull is the interior of its closure together
with the original minimizing generator segments. -/
theorem exists_trap_hull_eq_interior_union_generator_segments
    (κ : ℝ) (j : Parameters) (hGood : Good (parametrization κ j))
    (G : V4 → Matrix ι4 ι4 ℝ) {O : Set V4} (hO : IsOpen O) (h₀ : (0 : V4) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (parametrization κ j).1 = metricSecondPart G 0)
    (hC : (parametrization κ j).2.1 = metricThirdPart G)
    (hB : (parametrization κ j).2.2.val = metricFourthPart G 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    let hreg := fun x hx i k => (hg x hx i k).differentiableAt (by decide)
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ S ⊆ coordinateBall ec (0 : V4) r,
      let H := shortHull g S
      let Q := closure H
      IsCompact Q ∧ H = interior Q ∪ generatorSegments g S ∧
      ∀ a ∈ Q, ∀ b ∈ Q, AmbientMinimizer hO hp hreg g a b := by
  dsimp only
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel G) (0 : V4) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hp _ h₀)
      (fun i k => (hg _ h₀ i k).of_le (by decide))
  obtain ⟨rI,hrI,hInt⟩ := exists_trap_interior_subset_hull (ec (ι := ι4)) g hΓ
  obtain ⟨rB,hrB,hBoundary⟩ :=
    exists_trap_boundary_eq_generator_segments κ j hGood G hO h₀ hp hg hI hD hA hC hB g
  refine ⟨min rI rB,lt_min hrI hrB,?_⟩
  intro r hr S hS
  let H := shortHull g S
  let Q := closure H
  have hInterior := hInt r (hr.trans (min_le_left _ _)) S hS
  obtain ⟨hCompact,hFront,hMin⟩ := hBoundary r (hr.trans (min_le_right _ _)) S hS
  have hGenerator : generatorSegments g S ⊆ H := by
    rintro x ⟨a,ha,b,hb,t,ht,he⟩
    have haH := subset_shortHull g S ha
    have hbH := subset_shortHull g S hb
    obtain ⟨_,hd,_,_,_⟩ := hMin a (subset_closure haH) b (subset_closure hbH)
    exact he ▸ shortHull_segmentClosed g S (a,b) hd haH hbH t ht
  refine ⟨hCompact,Subset.antisymm ?_ (union_subset hInterior hGenerator),hMin⟩
  intro x hx
  by_cases hi : x ∈ interior Q
  · exact Or.inl hi
  · have hf : x ∈ frontier Q :=
      ⟨subset_closure (subset_closure hx),hi⟩
    have hm : x ∈ H ∩ frontier Q := ⟨hx,hf⟩
    rw [hFront] at hm
    exact Or.inr hm.1

end KKM.EinsteinHullInterior

#print axioms KKM.EinsteinHullInterior.exists_trap_interior_subset_hull
#print axioms KKM.EinsteinHullInterior.exists_trap_hull_eq_interior_union_generator_segments
