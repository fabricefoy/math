import CubicHullSchur
import MetricAtlasRefinement
import NormalMetricCoordinates
import SmoothLeviCivita

/-! Normal coordinate charts can be added without changing the ambient hull. -/

open Filter Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.CubicHullSchur

open CoordinateCurvature ManifoldLength GaussLemma CurvedNormalChart EinsteinRepeatedAmbientHull

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]
variable (A : MetricAtlas ι E M)

private structure Patch where
  parent : ι
  q : PartialHomeomorph E E
  target_sub : q.target ⊆ (A.chart parent).target
  metric : MetricConnection E
  domain : metric.domain = q.source
  smooth : ∀ x ∈ q.source, ContDiffAt ℝ 3 q x
  smooth_inv : ∀ x ∈ q.target, ContDiffAt ℝ 3 q.symm x
  pulled : ∀ x ∈ q.source, ∀ u v, metric.g x u v =
    (A.metric parent).g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v)

namespace Patch

variable {A}

private def chart (P : Patch A) : PartialHomeomorph M E :=
  (A.chart P.parent).trans P.q.symm

private theorem chart_target (P : Patch A) : P.chart.target = P.q.source := by
  rw [chart, PartialHomeomorph.trans_target]
  exact inter_eq_left.mpr fun _ hx => P.target_sub (P.q.map_source hx)

private theorem parent_source (P : Patch A) : P.chart.source ⊆ (A.chart P.parent).source :=
  fun _ h => h.1

private theorem positive (P : Patch A) {x : E} (hx : x ∈ P.q.source) {v : E} (hv : v ≠ 0) :
    0 < P.metric.g x v v := by
  rw [P.pulled x hx]
  apply A.positive P.parent _ (P.target_sub (P.q.map_source hx))
  intro hz
  have hq := (P.smooth x hx).differentiableAt (by decide)
  have hi := (P.smooth_inv (P.q x) (P.q.map_source hx)).differentiableAt (by decide)
  have hsrc : ∀ᶠ z in 𝓝 x, z ∈ P.q.source := P.q.open_source.mem_nhds hx
  have he : P.q.symm ∘ P.q =ᶠ[𝓝 x] id := hsrc.mono fun _ hz => P.q.left_inv hz
  have hJ := ((hi.hasFDerivAt.comp x hq.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id x)
  apply hv
  have hh := congrArg (fun L : E →L[ℝ] E => L v) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hz, map_zero] using hh.symm

private def old (i : ι) : Patch A where
  parent := i
  q := (PartialHomeomorph.refl E).restrOpen (A.chart i).target (A.chart i).open_target
  target_sub := fun _ h => h.2
  metric := A.metric i
  domain := by simp [A.domain i, PartialHomeomorph.restrOpen_source]
  smooth := fun _ _ => contDiffAt_id
  smooth_inv := fun _ _ => contDiffAt_id
  pulled := by
    intro x _ u v
    change (A.metric i).g x u v = (A.metric i).g x (fderiv ℝ id x u) (fderiv ℝ id x v)
    simp

private theorem chart_old (i : ι) : (old (A := A) i).chart = A.chart i := by
  apply PartialHomeomorph.ext
  · intro x; rfl
  · intro x; rfl
  · rw [chart, PartialHomeomorph.trans_source]
    exact inter_eq_left.mpr fun _ hx => ⟨mem_univ _, (A.chart i).map_source hx⟩

private theorem transition
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (P Q : Patch A) {x : E} (hx : x ∈ P.chart.target)
    (hy : P.chart.symm x ∈ Q.chart.source) :
    ContDiffAt ℝ 3 (Q.chart ∘ P.chart.symm) x ∧ ∀ u v,
      Q.metric.g (Q.chart (P.chart.symm x))
        (fderiv ℝ (Q.chart ∘ P.chart.symm) x u) (fderiv ℝ (Q.chart ∘ P.chart.symm) x v) =
      P.metric.g x u v := by
  let C := A.chart Q.parent ∘ (A.chart P.parent).symm
  let t := Q.chart ∘ P.chart.symm
  have hx' : x ∈ P.q.source := P.chart_target ▸ hx
  have hpx := P.target_sub (P.q.map_source hx')
  have hC : ContDiffAt ℝ 3 C (P.q x) := hA P.parent Q.parent _ hpx (Q.parent_source hy)
  have hy' : C (P.q x) ∈ Q.q.target := hy.2
  have ht : ContDiffAt ℝ 3 t x := by
    change ContDiffAt ℝ 3 (Q.q.symm ∘ (C ∘ P.q)) x
    exact (Q.smooth_inv _ hy').comp x (hC.comp x (P.smooth _ hx'))
  refine ⟨ht, fun u v => ?_⟩
  have hqt : t x ∈ Q.q.source := Q.q.map_target hy'
  have hyN : ∀ᶠ z in 𝓝 x, C (P.q z) ∈ Q.q.target :=
    (hC.continuousAt.comp (P.smooth _ hx').continuousAt).tendsto.eventually
      (Q.q.open_target.mem_nhds hy')
  have he : Q.q ∘ t =ᶠ[𝓝 x] C ∘ P.q := hyN.mono fun _ hz => Q.q.right_inv hz
  have hJ :=
    ((((Q.smooth _ hqt).differentiableAt (by decide)).hasFDerivAt.comp x
      ((ht.differentiableAt (by decide)).hasFDerivAt)).congr_of_eventuallyEq he.symm).unique
      (((hC.differentiableAt (by decide)).hasFDerivAt).comp x
        ((P.smooth _ hx').differentiableAt (by decide)).hasFDerivAt)
  have hJ' (w : E) : fderiv ℝ Q.q (t x) (fderiv ℝ t x w) =
      fderiv ℝ C (P.q x) (fderiv ℝ P.q x w) :=
    congrArg (fun L : E →L[ℝ] E => L w) hJ
  change Q.metric.g (t x) (fderiv ℝ t x u) (fderiv ℝ t x v) = P.metric.g x u v
  rw [Q.pulled _ hqt, P.pulled _ hx', hJ' u, hJ' v]
  change (A.metric Q.parent).g (Q.q (Q.q.symm (C (P.q x)))) _ _ = _
  rw [Q.q.right_inv hy']
  exact A.overlap P.parent Q.parent _ hpx (Q.parent_source hy) _ _

end Patch

private noncomputable def atlasOfPatches
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (P : M → Patch A) : MetricAtlas (ι ⊕ M) E M := by
  let S : ι ⊕ M → Patch A := Sum.elim Patch.old P
  exact
    { chart := fun i => (S i).chart
      covers := fun x => by
        obtain ⟨i,hi⟩ := A.covers x
        refine ⟨Sum.inl i, ?_⟩
        change x ∈ (Patch.old (A := A) i).chart.source
        rwa [Patch.chart_old]
      metric := fun i => (S i).metric
      domain := fun i => (S i).domain.trans (S i).chart_target.symm
      positive := fun i _ hx _ hv => (S i).positive ((S i).chart_target ▸ hx) hv
      smooth := fun i j _ hx hy => ((S i).transition hA (S j) hx hy).1.of_le (by decide)
      overlap := fun i j _ hx hy => ((S i).transition hA (S j) hx hy).2 }

private noncomputable def atlasOfPatches_refinement
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (P : M → Patch A) : AtlasRefinement A (atlasOfPatches A hA P) where
  oldIndex := Sum.inl
  chart_eq := Patch.chart_old
  metric_eq := fun _ => rfl
  parent := fun i => (Sum.elim Patch.old P i).parent
  subordinate := fun i => (Sum.elim Patch.old P i).parent_source

/-- Add one compatible local coordinate change to an existing atlas.
The refinement preserves the original ambient minimizing hull. -/
theorem exists_refinement_with_metric_chart
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (p : M) (i : ι) (q : PartialHomeomorph E E) (n : MetricConnection E)
    (hsub : q.target ⊆ (A.chart i).target) (hdom : n.domain = q.source)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 3 q x)
    (hi : ∀ x ∈ q.target, ContDiffAt ℝ 3 q.symm x)
    (hmetric : ∀ x ∈ q.source, ∀ a b, n.g x a b =
      (A.metric i).g (q x) (fderiv ℝ q x a) (fderiv ℝ q x b)) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      B.chart (Sum.inr p) = (A.chart i).trans q.symm ∧ B.metric (Sum.inr p) = n := by
  let P : Patch A := ⟨i,q,hsub,n,hdom,hq,hi,hmetric⟩
  exact ⟨atlasOfPatches A hA (fun _ => P), atlasOfPatches_refinement A hA (fun _ => P),rfl,rfl⟩

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A smooth metric atlas has a refinement with an actual normal coordinate
chart at each point. Old coordinate metrics are retained exactly. -/
theorem exists_normal_atlas
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      (∀ p : M, ∃ i, NormalAt B i p) ∧
      (∀ i x, x ∈ (B.chart i).target → ContDiffAt ℝ 2 (B.metric i).Γ x) ∧
      (∀ i x, x ∈ (B.chart i).target → ContDiffAt ℝ 2 (B.metric i).g x) ∧
      (∀ i j x, x ∈ (B.chart i).target → (B.chart i).symm x ∈ (B.chart j).source →
        ContDiffAt ℝ 3 (B.chart j ∘ (B.chart i).symm) x) := by
  have exist (p : M) : ∃ P : Patch A, p ∈ P.chart.source ∧ P.chart p = 0 ∧
      (∀ a b, P.metric.g 0 a b = ⟪a,b⟫_ℝ) ∧ P.metric.Γ 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), P.metric.Γ x x x = 0) ∧
      (∀ x ∈ P.q.source, ContDiffAt ℝ 2 P.metric.Γ x) ∧
      (∀ x ∈ P.q.source, ContDiffAt ℝ 2 P.metric.g x) := by
    obtain ⟨i,hp⟩ := A.covers p
    let m := A.metric i
    have hdom : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
    have hcoord : A.chart i p ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
    have hmg (x : E) (hx : x ∈ m.domain) := hg i x (A.domain i ▸ hx)
    have hmΓ (x : E) (hx : x ∈ m.domain) := hΓ i x (A.domain i ▸ hx)
    have hpos (x : E) (hx : x ∈ m.domain) := A.positive i x (A.domain i ▸ hx)
    obtain ⟨q,hsub,hq,hi,h0,hcenter,hinner,hzero,hrad⟩ :=
      exists_normal_metric_coordinates hdom hcoord hmΓ hpos
    let P : Patch A :=
      ⟨i,q,fun _ hx => A.domain i ▸ hsub hx,m.pullback q hsub hq hi,rfl,
        fun x hx => (hq x hx).of_le (by decide),fun x hx => (hi x hx).of_le (by decide),
        fun x _ u v => m.pullback_metric_apply q hsub hq hi x u v⟩
    have hsource : p ∈ P.chart.source := by
      refine ⟨hp, ?_⟩
      change A.chart i p ∈ q.target
      rw [← hcenter]
      exact q.map_source h0
    exact ⟨P,hsource,by
      change q.symm (A.chart i p) = 0
      rw [← hcenter,q.left_inv h0],
      hinner,hzero,hrad,
      fun _ hx => m.pullback_connection_regular q hsub hq hi
        (fun y hy => (hmΓ y hy).of_le (WithTop.coe_le_coe.mpr le_top)) hx,
      fun _ hx => m.pullback_metric_regular q hsub hq hi hmg hx⟩
  choose P hP using exist
  let B := atlasOfPatches A hA P
  refine ⟨B,atlasOfPatches_refinement A hA P,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨hs,hc,hi,hz,hr,_,_⟩ := hP p
    exact ⟨Sum.inr p,⟨hs,hc,hz,hr,hi⟩⟩
  · rintro (i | p) x hx
    · exact (hΓ i x ((Patch.chart_old (A := A) i) ▸ hx)).of_le (WithTop.coe_le_coe.mpr le_top)
    · exact (hP p).2.2.2.2.2.1 x ((P p).chart_target ▸ hx)
  · rintro (i | p) x hx
    · exact hg i x ((Patch.chart_old (A := A) i) ▸ hx)
    · exact (hP p).2.2.2.2.2.2 x ((P p).chart_target ▸ hx)
  · intro i j x hx hy
    exact ((Sum.elim Patch.old P i).transition hA (Sum.elim Patch.old P j) hx hy).1

variable [T2Space M] [PreconnectedSpace M]

/-- In an ordinary metric atlas, closedness of all sufficiently small
three-point hulls containing the marked point forces constant curvature. -/
theorem constant_curvature_of_smooth_atlas_closed_triples
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      IsClosed (hull A ({p,b,c} : Set M))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B,R,hn,hΓ',hg',hB⟩ := exists_normal_atlas A hg hΓ hA
  have hc (p : M) : ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      IsClosed (hull B ({p,b,c} : Set M)) := by
    obtain ⟨U,hU,ht⟩ := hclosed p
    refine ⟨U,hU,fun b hb c hc => ?_⟩
    rw [← R.hull_eq]
    exact ht b hb c hc
  obtain ⟨k,hk⟩ := constant_curvature_of_local_closed_triples B hdim hΓ' hg' hB hn hc
  refine ⟨k,fun i x hx a b c => ?_⟩
  have h := hk (R.oldIndex i) x ((R.chart_eq i).symm ▸ hx) a b c
  rwa [R.metric_eq i] at h

/-- Rigidity from local compactness in the original metric atlas. -/
theorem constant_curvature_of_smooth_atlas_compact_triples
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hcompact : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      IsCompact (hull A ({a,b,c} : Set M))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  apply constant_curvature_of_smooth_atlas_closed_triples A hdim hg hΓ hA
  intro p
  obtain ⟨U,hU,hC⟩ := hcompact p
  exact ⟨U,hU,fun b hb c hc => (hC p (mem_of_mem_nhds hU) b hb c hc).isClosed⟩

/-- Smooth metric coefficients suffice for the local rigidity theorem.
The Christoffel regularity follows from compatibility and torsion freedom. -/
theorem constant_curvature_of_smooth_metric_closed_triples
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      IsClosed (hull A ({p,b,c} : Set M))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  have hΓ (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      ContDiffAt ℝ ∞ (A.metric i).Γ x :=
    (A.metric i).christoffel_smooth
      (by rw [A.domain i]; exact (A.chart i).open_target)
      (fun y hy => hg i y (A.domain i ▸ hy))
      (fun y hy => A.positive i y (A.domain i ▸ hy)) x (A.domain i ▸ hx)
  exact constant_curvature_of_smooth_atlas_closed_triples A hdim
    (fun i x hx => (hg i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hΓ hA hclosed

end KKM.CubicHullSchur

#print axioms KKM.CubicHullSchur.exists_normal_atlas
#print axioms KKM.CubicHullSchur.constant_curvature_of_smooth_atlas_compact_triples
#print axioms KKM.CubicHullSchur.constant_curvature_of_smooth_metric_closed_triples
