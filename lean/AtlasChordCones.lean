import FullChordCones
import CubicHullAffinePaper

/-! Cones of one-sided velocities and parallel transport in overlapping affine charts. -/

open Set Filter
open scoped Topology ContDiff

namespace KKM.AtlasChordCones

open TangentChord

section Local

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

private theorem maps_tangentCone {Q R : Set E} {x : E} {f : E → E} {D : E →L[ℝ] E}
    (hd : HasFDerivAt f D x) (hmap : ∀ᶠ u in 𝓝 x, u ∈ Q → f u ∈ R) :
    MapsTo D (tangentCone Q x) (tangentCone R (f x)) := by
  apply closure_minimal _ (isClosed_closure.preimage D.continuous)
  rintro w ⟨α,h₀,hα,hQ⟩
  apply subset_closure
  refine ⟨f ∘ α,congrArg f h₀,hd.comp_hasDerivAt_of_eq 0 hα h₀.symm,?_⟩
  have ht : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    h₀ ▸ hα.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hQ,ht.eventually hmap] with t ht ht'
  exact ht' ht

/-- The coordinates of the part of a set lying in a chart. -/
def chartSet (c : PartialHomeomorph M E) (Q : Set M) : Set E := c '' (Q ∩ c.source)

omit [NormedSpace ℝ E] in
private theorem transition_maps_chartSet (c d : PartialHomeomorph M E) (Q : Set M)
    {p : M} (hc : p ∈ c.source) (hd : p ∈ d.source) :
    ∀ᶠ u in 𝓝 (c p), u ∈ chartSet c Q → d (c.symm u) ∈ chartSet d Q := by
  let q := c.symm.trans d
  have hp : c p ∈ q.source := ⟨c.map_source hc,by change c.symm (c p) ∈ d.source; rwa [c.left_inv hc]⟩
  filter_upwards [q.open_source.mem_nhds hp] with u hu
  rintro ⟨v,⟨hv,hvc⟩,rfl⟩
  exact ⟨c.symm (c v),⟨by rwa [c.left_inv hvc],hu.2⟩,rfl⟩

/-- The derivative of a smooth chart change carries the actual closed
arc cone onto the arc cone in the other chart. -/
theorem tangentCone_chart_overlap (c d : PartialHomeomorph M E) (Q : Set M)
    {p : M} (hc : p ∈ c.source) (hd : p ∈ d.source)
    (hf : DifferentiableAt ℝ (d ∘ c.symm) (c p))
    (hr : DifferentiableAt ℝ (c ∘ d.symm) (d p)) (v : E) :
    v ∈ tangentCone (chartSet c Q) (c p) ↔
      fderiv ℝ (d ∘ c.symm) (c p) v ∈ tangentCone (chartSet d Q) (d p) := by
  let q := c.symm.trans d
  have hq : q (c p) = d p := congrArg d (c.left_inv hc)
  have hq' : q.symm (d p) = c p := congrArg c (d.left_inv hd)
  have hp : c p ∈ q.source :=
    ⟨c.map_source hc,by change c.symm (c p) ∈ d.source; rwa [c.left_inv hc]⟩
  have h₁ := maps_tangentCone hf.hasFDerivAt (transition_maps_chartSet c d Q hc hd)
  have h₂ := maps_tangentCone hr.hasFDerivAt (transition_maps_chartSet d c Q hd hc)
  change MapsTo (fderiv ℝ (d ∘ c.symm) (c p)) (tangentCone (chartSet c Q) (c p))
    (tangentCone (chartSet d Q) (q (c p))) at h₁
  change MapsTo (fderiv ℝ (c ∘ d.symm) (d p)) (tangentCone (chartSet d Q) (d p))
    (tangentCone (chartSet c Q) (q.symm (d p))) at h₂
  rw [hq] at h₁
  rw [hq'] at h₂
  have hleft : q.symm ∘ q =ᶠ[𝓝 (c p)] id :=
    eventually_of_mem (q.open_source.mem_nhds hp) fun y hy => q.left_inv hy
  have hc' : HasFDerivAt (q : E → E) (fderiv ℝ (d ∘ c.symm) (c p)) (c p) :=
    hf.hasFDerivAt
  have hd' : HasFDerivAt (q.symm : E → E) (fderiv ℝ (c ∘ d.symm) (d p)) (q (c p)) :=
    hq.symm ▸ hr.hasFDerivAt
  have he := (((hd'.comp (c p) hc').congr_of_eventuallyEq hleft.symm).unique
    (hasFDerivAt_id (c p)))
  refine ⟨fun hv => h₁ hv,fun hv => ?_⟩
  have hh := h₂ hv
  have hv' := congrArg (fun L : E →L[ℝ] E => L v) he
  change fderiv ℝ (c ∘ d.symm) (d p) (fderiv ℝ (d ∘ c.symm) (c p) v) = v at hv'
  rwa [hv'] at hh

open CubicHullAffinePaper ShortGeodesicChart CovariantJacobi ParallelJacobi FullChordCones

noncomputable section

private abbrev J := Icc (0 : ℝ) 1

private def time (a b t : ℝ) := a + (b-a)*t

private theorem time_maps {a b : ℝ} (hab : a ≤ b) :
    MapsTo (time a b) J (Icc a b) := by
  intro t ht
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) ht.1
  have h₂ := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.2)
  unfold time
  constructor <;> linarith

private theorem time_deriv (a b t : ℝ) : HasDerivAt (time a b) (b-a) t := by
  simpa only [time,id_eq,zero_add,mul_one] using
    (hasDerivAt_const (x := t) (c := a)).add ((hasDerivAt_id t).const_mul (b-a))

private theorem time_left (a b : ℝ) : time a b 0 = a := by simp [time]
private theorem time_right (a b : ℝ) : time a b 1 = b := by simp [time]

private def scaledPhase (q : ℝ → E × E) (a b t : ℝ) : E × E :=
  ((q (time a b t)).1,(b-a) • (q (time a b t)).2)

private theorem scaledPhase_deriv {Γ : Symbols E} {q : ℝ → E × E}
    {a b : ℝ} (hab : a ≤ b)
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (spray (christoffelAcceleration Γ) (q t)) (Icc a b) t)
    (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (scaledPhase q a b)
      (spray (christoffelAcceleration Γ) (scaledPhase q a b t)) J t := by
  let l := b-a
  let L : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (l • ContinuousLinearMap.snd ℝ E E)
  have hL (z : E × E) : L z = (z.1,l • z.2) := rfl
  have h := (hq _ (time_maps hab ht)).scomp t (time_deriv a b t).hasDerivWithinAt (time_maps hab)
  convert L.hasFDerivAt.comp_hasDerivWithinAt t h using 1
  rw [map_smul]
  change spray (christoffelAcceleration Γ) (L (q (time a b t))) =
    l • L (spray (christoffelAcceleration Γ) (q (time a b t)))
  rw [hL,spray,hL]
  simp [spray,christoffelAcceleration,map_smul,ContinuousLinearMap.smul_apply,smul_smul,← smul_neg]

private theorem parallel_pairing_constant {C : ℝ → End E} (P : ParallelFrame C)
    (F : ℝ → End E)
    (hF : ∀ t ∈ J, HasDerivWithinAt F (-(C t).comp (F t)) J t) {t : ℝ} (ht : t ∈ J) :
    (P.P t).comp (F 0) = F t := by
  have hd (u : ℝ) (hu : u ∈ J) :
      HasDerivWithinAt (fun s => (P.Q s).comp (F s)) 0 J u := by
    simpa only [ContinuousLinearMap.comp_neg,ContinuousLinearMap.comp_assoc,add_neg_cancel]
      using (P.Qderiv u hu).clm_comp (hF u hu)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun _ _ => (show ‖(0 : End E)‖ ≤ 0 by simp)) t ht
  have he : (P.Q t).comp (F t) = F 0 := by
    simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero,P.Q₀,ContinuousLinearMap.id_comp]
      using h
  ext v
  have hh := congrArg (fun f : End E => P.P t (f v)) he
  simpa only [ContinuousLinearMap.comp_apply,P.PQ t ht] using hh.symm

end
end Local

open CubicHullAffinePaper ShortGeodesicChart CovariantJacobi ParallelJacobi FullChordCones

noncomputable section

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- An affine geodesic on the unit interval, represented by position and
velocity on each closed subinterval lying in a chart of the affine atlas. -/
def IsAffineAlong (A : SmoothAffineAtlas ι E M) (γ : ℝ → M) (velocity : ι → ℝ → E) : Prop :=
  ContinuousOn γ J ∧
  ∀ i a b, a ∈ J → b ∈ J → a < b → MapsTo γ (Icc a b) (A.chart i).source →
    let q := fun t => (A.chart i (γ t), velocity i t)
    ∀ t ∈ Icc a b, HasDerivWithinAt q
      (spray (christoffelAcceleration (A.symbols i)) (q t)) (Icc a b) t

/-- Coordinate representatives of one parallel frame along the curve.
The overlap equation identifies the same vectors, and the ODE is the
parallel equation in each chart containing the subinterval. -/
structure AtlasParallelFrame (A : SmoothAffineAtlas ι E M) (γ : ℝ → M)
    (velocity : ι → ℝ → E) where
  frame : ι → ℝ → E ≃L[ℝ] E
  overlap : ∀ i j t, t ∈ J → γ t ∈ (A.chart i).source → γ t ∈ (A.chart j).source →
    (fderiv ℝ (A.chart j ∘ (A.chart i).symm) (A.chart i (γ t))).comp
      (frame i t).toContinuousLinearMap = (frame j t).toContinuousLinearMap
  parallel : ∀ i a b, a ∈ J → b ∈ J → a < b → MapsTo γ (Icc a b) (A.chart i).source →
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => (frame i u).toContinuousLinearMap)
      (-(A.symbols i (A.chart i (γ t)) (velocity i t)).comp
        (frame i t).toContinuousLinearMap) (Icc a b) t

/-- Local geodesic convexity expressed using a short endpoint inverse in
each chart at each point of the set. Its chord domain can be arbitrarily small. -/
def LocallyChordClosed (A : SmoothAffineAtlas ι E M) (Q : Set M) : Prop :=
  ∀ i p, p ∈ Q → p ∈ (A.chart i).source →
    ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p),
      ∀ ab ∈ g.segmentDomain, ab.1 ∈ chartSet (A.chart i) Q →
        ab.2 ∈ chartSet (A.chart i) Q →
          ∀ r ∈ J, g.segment ab r ∈ chartSet (A.chart i) Q

omit [FiniteDimensional ℝ E] in
/-- A locally selected chord that preserves the set for all sufficiently
nearby endpoint pairs can be restricted to a chart as in
`LocallyChordClosed`. The restriction does not change the selected path. -/
theorem locallyChordClosed_of_eventually (A : SmoothAffineAtlas ι E M) (Q : Set M)
    (h : ∀ i p, p ∈ Q → p ∈ (A.chart i).source →
      let x := A.chart i p
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) x,
        ∀ᶠ ab : E × E in 𝓝 (x,x),
          ab.1 ∈ chartSet (A.chart i) Q → ab.2 ∈ chartSet (A.chart i) Q →
            ∀ t ∈ J, g.segment ab t ∈ chartSet (A.chart i) Q) :
    LocallyChordClosed A Q := by
  intro i p hp hs
  let x := A.chart i p
  obtain ⟨g,hg⟩ := h i p hp hs
  let W := {ab : E × E | ab.1 ∈ chartSet (A.chart i) Q →
    ab.2 ∈ chartSet (A.chart i) Q → ∀ t ∈ J, g.segment ab t ∈ chartSet (A.chart i) Q}
  have hW : W ∈ 𝓝 (x,x) := hg
  let V := interior (g.endpointPair ⁻¹' W)
  have h₀ : g.endpointPair (x,0) = (x,x) := by
    change (x,g.endpoint (x,0)) = (x,x)
    rw [show g.endpoint (x,0) = x from g.endpoint_at_rest]
  have hV : (x,0) ∈ V := mem_interior_iff_mem_nhds.mpr
    (g.endpointPair_strict.continuousAt.preimage_mem_nhds (h₀.symm ▸ hW))
  let g' : ShortExponential (christoffelAcceleration (A.symbols i)) x :=
    { g with
      source := g.source ∩ V
      source_open := g.source_open.inter isOpen_interior
      rest_mem := ⟨g.rest_mem,hV⟩
      initial := fun z hz => g.initial z hz.1
      follows := fun z hz => g.follows z hz.1
      continuous_path := g.continuous_path.mono fun _ hz => ⟨hz.1.1,hz.2⟩
      stationary := fun z hz => g.stationary z hz.1 }
  refine ⟨g',fun ab hab ha hb t ht => ?_⟩
  have he : g'.endpointChart = g.endpointChart := rfl
  have hs' : g.endpointChart.symm ab ∈ V := hab.1.2.2
  have hW' : g.endpointChart (g.endpointChart.symm ab) ∈ W := by
    change g.endpointPair (g.endpointChart.symm ab) ∈ W
    exact interior_subset (s := g.endpointPair ⁻¹' W) hs'
  have hT : ab ∈ g.endpointChart.target := he ▸ hab.1.1
  rw [g.endpointChart.right_inv hT] at hW'
  exact hW' ha hb t ht

/-- The cone written in the given parallel frame using one chart. -/
def frameCone (A : SmoothAffineAtlas ι E M) (γ : ℝ → M) {velocity : ι → ℝ → E}
    (F : AtlasParallelFrame A γ velocity) (Q : Set M) (i : ι) (t : ℝ) : Set E :=
  (F.frame i t) ⁻¹' tangentCone (chartSet (A.chart i) Q) (A.chart i (γ t))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem frameCone_overlap {A : SmoothAffineAtlas ι E M} {γ : ℝ → M}
    {velocity : ι → ℝ → E} (F : AtlasParallelFrame A γ velocity) (Q : Set M)
    {i j : ι} {t : ℝ} (ht : t ∈ J) (hi : γ t ∈ (A.chart i).source)
    (hj : γ t ∈ (A.chart j).source) :
    frameCone A γ F Q i t = frameCone A γ F Q j t := by
  have hi' := (A.chart i).map_source hi
  have hj' := (A.chart j).map_source hj
  have h₁ := (A.smooth i j _ hi' (by rwa [(A.chart i).left_inv hi])).differentiableAt (by simp)
  have h₂ := (A.smooth j i _ hj' (by rwa [(A.chart j).left_inv hj])).differentiableAt (by simp)
  ext v
  change _ ∈ tangentCone _ _ ↔ _ ∈ tangentCone _ _
  have hh := tangentCone_chart_overlap (A.chart i) (A.chart j) Q hi hj h₁ h₂ (F.frame i t v)
  have hv := congrArg (fun L : End E => L v) (F.overlap i j t ht hi hj)
  change fderiv ℝ (A.chart j ∘ (A.chart i).symm) (A.chart i (γ t)) (F.frame i t v) =
    F.frame j t v at hv
  rwa [hv] at hh

private theorem window_transport {A : SmoothAffineAtlas ι E M} {γ : ℝ → M}
    {velocity : ι → ℝ → E} (F : AtlasParallelFrame A γ velocity) {Q : Set M}
    (hQ : MapsTo γ J Q) (hgeo : IsAffineAlong A γ velocity) (hclosed : LocallyChordClosed A Q)
    {i : ι} {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hwin : MapsTo γ (Icc a b) (A.chart i).source) :
    (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, frameCone A γ F Q i x = frameCone A γ F Q i y) ∧
      (∀ x ∈ Ioo a b, frameCone A γ F Q i b ⊆ frameCone A γ F Q i x) := by
  let q := fun t => (A.chart i (γ t), velocity i t)
  let r := scaledPhase q a b
  let T := time a b
  have hJ : Icc a b ⊆ J := fun _ ht => ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have hτ : MapsTo T J (Icc a b) := time_maps hab.le
  have hr (t : ℝ) (ht : t ∈ J) := scaledPhase_deriv hab.le (hgeo.2 i a b ha hb hab hwin) t ht
  let r' : ℝ → E × E := fun t => r (projIcc 0 1 zero_le_one t)
  have he : EqOn r' r J := fun t ht => by simp [r',projIcc_of_mem zero_le_one ht]
  have hc : Continuous r' :=
    (continuousOn_iff_continuous_restrict.mp (fun t ht => (hr t ht).continuousWithinAt)).comp
      continuous_projIcc
  have hr' (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt r' (spray (christoffelAcceleration (A.symbols i)) (r' t)) J t := by
    rw [he ht]
    exact (hr t ht).congr he (he ht)
  let C (t : ℝ) := A.symbols i (r' t).1 (r' t).2
  have hmem (t : ℝ) (ht : t ∈ J) : γ (T t) ∈ (A.chart i).source := hwin (hτ ht)
  have hreg (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ ∞ (A.symbols i) (r' t).1 := by
    rw [he ht]
    exact A.regular i _ ((A.chart i).map_source (hmem t ht))
  have hΓc : ContinuousOn (fun t => A.symbols i (r' t).1) J := by
    intro t ht
    exact ((hreg t ht).continuousAt.comp (f := fun u => (r' u).1)
      hc.fst.continuousAt).continuousWithinAt
  have hC : ContinuousOn C J := hΓc.clm_apply hc.snd.continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hC
  have hs (t : ℝ) (ht : t ∈ J) : ∀ᶠ x in 𝓝 (r' t).1, ∀ u v,
      A.symbols i x u v = A.symbols i x v u := by
    rw [he ht]
    exact eventually_of_mem ((A.chart i).open_target.mem_nhds
      ((A.chart i).map_source (hmem t ht))) (A.torsion_free i)
  have hlocal (t : ℝ) (ht : t ∈ J) :
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (r' t).1,
        ∀ ab ∈ g.segmentDomain, ab.1 ∈ chartSet (A.chart i) Q →
          ab.2 ∈ chartSet (A.chart i) Q →
            ∀ u ∈ J, g.segment ab u ∈ chartSet (A.chart i) Q := by
    rw [he ht]
    exact hclosed i (γ (T t)) (hQ (hJ (hτ ht))) (hmem t ht)
  have htransport := full_chord_cone_transport hc hr'
    (Q := chartSet (A.chart i) Q) (fun t ht => by
      rw [he ht]
      exact ⟨γ (T t),⟨hQ (hJ (hτ ht)),hmem t ht⟩,rfl⟩)
    (fun t ht => (hreg t ht).of_le (by decide)) hs hlocal P
  let f (t : ℝ) := (F.frame i (T t)).toContinuousLinearMap
  have hf (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt f (-(C t).comp (f t)) J t := by
    have h := (F.parallel i a b ha hb hab hwin _ (hτ ht)).scomp t
      (time_deriv a b t).hasDerivWithinAt hτ
    convert h using 1
    unfold C f
    rw [he ht]
    change -(A.symbols i (q (T t)).1 ((b-a) • (q (T t)).2)).comp _ = _
    rw [map_smul,ContinuousLinearMap.smul_comp,smul_neg]
  let K := fun t => (P.P t) ⁻¹' tangentCone (chartSet (A.chart i) Q) (r' t).1
  change (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, K x = K y) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, K 1 ⊆ K x) at htransport
  have hK (t : ℝ) (ht : t ∈ J) (v : E) :
      v ∈ frameCone A γ F Q i (T t) ↔ f 0 v ∈ K t := by
    have hh := congrArg (fun L : End E => L v) (parallel_pairing_constant P f hf ht)
    change (F.frame i (T t)) v ∈ tangentCone (chartSet (A.chart i) Q) (A.chart i (γ (T t))) ↔
      P.P t (f 0 v) ∈ tangentCone (chartSet (A.chart i) Q) (r' t).1
    rw [he ht]
    change (P.P t).comp (f 0) v = f t v at hh
    change f t v ∈ _ ↔ (P.P t).comp (f 0) v ∈ _
    rw [hh]
    rfl
  have hβ (x : ℝ) (hx : x ∈ Ioo a b) : (x-a)/(b-a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab),
      (div_lt_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩
  have hTβ (x : ℝ) : T ((x-a)/(b-a)) = x := by
    dsimp [T,time]
    field_simp [sub_ne_zero.mpr hab.ne']
  refine ⟨?_,?_⟩
  · intro x hx y hy
    ext v
    rw [← hTβ x,← hTβ y,hK _ (Ioo_subset_Icc_self (hβ x hx)),
      hK _ (Ioo_subset_Icc_self (hβ y hy)),htransport.1 _ (hβ x hx) _ (hβ y hy)]
  · intro x hx v hv
    rw [← hTβ x,hK _ (Ioo_subset_Icc_self (hβ x hx))]
    have hb' : T 1 = b := time_right a b
    rw [← hb',hK _ (show (1 : ℝ) ∈ J by simp [J])] at hv
    exact htransport.2 _ (hβ x hx) hv

/-- Lemma 3 on a smooth affine atlas. The cone in one parallel frame
can be computed in any chart containing the point. It is constant at
interior times and contains the transported terminal cone. -/
theorem cone_transport_across_charts (A : SmoothAffineAtlas ι E M) {γ : ℝ → M}
    {velocity : ι → ℝ → E} (hgeo : IsAffineAlong A γ velocity)
    (F : AtlasParallelFrame A γ velocity) (Q : Set M) (hQ : MapsTo γ J Q)
    (hclosed : LocallyChordClosed A Q) :
    ∃ K : ℝ → Set E,
      (∀ i t, t ∈ J → γ t ∈ (A.chart i).source → K t = frameCone A γ F Q i t) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, K x = K y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, K 1 ⊆ K x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ L : E →L[ℝ] ℝ, (∀ v ∈ K x, 0 ≤ L v) →
        ∀ y ∈ Ioc (0 : ℝ) 1, ∀ v ∈ K y, 0 ≤ L v) := by
  let i (t : ℝ) := Classical.choose (A.covers (γ t))
  have hi (t : ℝ) : γ t ∈ (A.chart (i t)).source := Classical.choose_spec (A.covers (γ t))
  let K (t : ℝ) := frameCone A γ F Q (i t) t
  have hK (j : ι) (t : ℝ) (ht : t ∈ J) (hj : γ t ∈ (A.chart j).source) :
      K t = frameCone A γ F Q j t := frameCone_overlap F Q ht (hi t) hj
  have hlocal (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) :
      ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < c ∧ c ≤ b ∧ (c < 1 → c < b) ∧
        (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, K x = K y) ∧
        (∀ x ∈ Ioo a b, K b ⊆ K x) := by
    have hc' : c ∈ J := ⟨hc.1.le,hc.2⟩
    have hpre : γ ⁻¹' (A.chart (i c)).source ∈ 𝓝[J] c :=
      (hgeo.1 c hc').tendsto ((A.chart (i c)).open_source.mem_nhds (hi c))
    obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
    let a := c-min δ c/2
    let b := min 1 (c+δ/2)
    have hac : a < c := sub_lt_self _ (half_pos (lt_min hδ hc.1))
    have hcb : c ≤ b := le_min hc.2 (by linarith)
    have hab : a < b := hac.trans_le hcb
    have ha : a ∈ J := ⟨by dsimp [a]; linarith [min_le_right δ c,hc.1],hac.le.trans hc.2⟩
    have hb : b ∈ J := ⟨hc.1.le.trans hcb,min_le_left _ _⟩
    have hJ : Icc a b ⊆ J := fun _ ht => ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    have hwin : MapsTo γ (Icc a b) (A.chart (i c)).source := by
      intro t ht
      apply hδsub ⟨?_,hJ ht⟩
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by dsimp [a] at ht; linarith [ht.1,min_le_left δ c],
        by dsimp [b] at ht; linarith [ht.2,min_le_right (1:ℝ) (c+δ/2)]⟩
    have hloc := window_transport F hQ hgeo hclosed ha hb hab hwin
    refine ⟨a,b,ha,hb,hac,hcb,fun h => lt_min h (by linarith),?_,?_⟩
    · intro x hx y hy
      have X := Ioo_subset_Icc_self hx
      have Y := Ioo_subset_Icc_self hy
      rw [hK _ _ (hJ X) (hwin X),hK _ _ (hJ Y) (hwin Y)]
      exact hloc.1 _ hx _ hy
    · intro x hx
      have X := Ioo_subset_Icc_self hx
      rw [hK _ _ hb (hwin ⟨hab.le,le_rfl⟩),hK _ _ (hJ X) (hwin X)]
      exact hloc.2 _ hx
  have h := glue_cones K hlocal
  exact ⟨K,hK,h.1,h.2,fun _ hx _ hL => inward_of_cone_transport h hx hL⟩

end
end KKM.AtlasChordCones

#print axioms KKM.AtlasChordCones.tangentCone_chart_overlap
#print axioms KKM.AtlasChordCones.cone_transport_across_charts

#print axioms KKM.AtlasChordCones.locallyChordClosed_of_eventually
