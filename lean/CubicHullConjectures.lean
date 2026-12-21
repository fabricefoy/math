import CubicHullNormalAtlas

/-! The compact-hull conjecture of Lytchak–Petrunin and Innami's
two-stage question for ordinary minimizing hulls in a smooth metric atlas. -/

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace KKM.ManifoldLength

open GaussLemma EinsteinRepeatedAmbientHull

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace M]

/-- Coordinate data of a smooth Riemannian metric. Christoffel symbols
and geodesics are derived from these data. -/
structure SmoothRiemannianAtlas (ι E M : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace M] where
  chart : ι → PartialHomeomorph M E
  covers : ∀ p, ∃ i, p ∈ (chart i).source
  g : ι → E → E →L[ℝ] E →L[ℝ] ℝ
  g_smooth : ∀ i x, x ∈ (chart i).target → ContDiffAt ℝ ∞ (g i) x
  g_symm : ∀ i x, x ∈ (chart i).target → ∀ u v, g i x u v = g i x v u
  g_pos : ∀ i x, x ∈ (chart i).target → ∀ v ≠ 0, 0 < g i x v v
  transition : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ContDiffAt ℝ ∞ (chart j ∘ (chart i).symm) x
  overlap : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ∀ v w, g j (chart j ((chart i).symm x))
      (fderiv ℝ (chart j ∘ (chart i).symm) x v)
      (fderiv ℝ (chart j ∘ (chart i).symm) x w) = g i x v w

namespace SmoothRiemannianAtlas

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Equip the atlas with the Levi-Civita connection. -/
noncomputable def toMetricAtlas (A : SmoothRiemannianAtlas ι E M) : MetricAtlas ι E M where
  chart := A.chart
  covers := A.covers
  metric i := MetricConnection.ofPositiveMetric (A.chart i).target (A.chart i).open_target (A.g i)
    (fun x hx => (A.g_smooth i x hx).differentiableAt (by simp)) (A.g_symm i) (A.g_pos i)
  domain _ := rfl
  positive := A.g_pos
  smooth i j x hx hy := (A.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)
  overlap := A.overlap

end SmoothRiemannianAtlas

/-- A set is geodesically convex if it contains every ambient minimizing segment
between its points. Chords are parametrized at constant speed. -/
def MinimizingConvex (A : MetricAtlas ι E M) (S : Set M) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ D : AffineChord A a b, D.Minimizing → MapsTo D.pos times S

/-- The finite-stage definition gives exactly the least geodesically convex
set containing the generators, including on an incomplete manifold. -/
theorem ordinaryHull_isLeast (A : MetricAtlas ι E M) (S : Set M) :
    IsLeast {T : Set M | S ⊆ T ∧ MinimizingConvex A T} (hull A S) := by
  have hmono : Monotone (stage A S) :=
    monotone_nat_of_le_succ (fun _ _ hx => Or.inl hx)
  refine ⟨⟨fun x hx => mem_iUnion.mpr ⟨0,hx⟩, ?_⟩, ?_⟩
  · intro a ha b hb D hD t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    refine mem_iUnion.mpr ⟨max i j + 1, Or.inr ?_⟩
    exact ⟨a,hmono (le_max_left i j) hi,b,hmono (le_max_right i j) hj,D,hD,t,ht,rfl⟩
  · intro T hT x hx
    have hsub (n : ℕ) : stage A S n ⊆ T := by
      induction n with
      | zero => exact hT.1
      | succ n ih =>
        intro y hy
        rcases hy with hy | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
        · exact ih hy
        · exact hT.2 a (ih ha) b (ih hb) D hD ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hsub n hn

end KKM.ManifoldLength

namespace KKM.CubicHullSchur

open CoordinateCurvature ManifoldLength EinsteinRepeatedAmbientHull
  ShortGeodesicChart ShortHullTrapping

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
  (A : MetricAtlas ι E M)

/-- The tensor identity for one sectional curvature value throughout the atlas. -/
def HasConstantSectionalCurvature : Prop :=
  ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
    riemann (A.metric i).Γ x a b c =
      k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b)

omit [T2Space M] in
private theorem exists_normal_atlas_of_smooth_metric
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      (∀ p : M, ∃ i, NormalAt B i p) ∧
      (∀ i x, x ∈ (B.chart i).target → ContDiffAt ℝ 2 (B.metric i).Γ x) ∧
      (∀ i x, x ∈ (B.chart i).target → ContDiffAt ℝ 2 (B.metric i).g x) ∧
      (∀ i j x, x ∈ (B.chart i).target → (B.chart i).symm x ∈ (B.chart j).source →
        ContDiffAt ℝ 3 (B.chart j ∘ (B.chart i).symm) x) := by
  have hΓ (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      ContDiffAt ℝ ∞ (A.metric i).Γ x :=
    (A.metric i).christoffel_smooth
      (by rw [A.domain i]; exact (A.chart i).open_target)
      (fun y hy => hg i y (A.domain i ▸ hy))
      (fun y hy => A.positive i y (A.domain i ▸ hy)) x (A.domain i ▸ hx)
  exact exists_normal_atlas A
    (fun i x hx => (hg i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hΓ htrans

/-- Local closedness for genuine anchored triples is sufficient. Normal
coordinates and their compatibility with the original hull are derived. -/
theorem constant_curvature_of_distinct_closed_triples [PreconnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      b ≠ p → c ≠ p → c ≠ b → IsClosed (hull A ({p,b,c} : Set M))) :
    HasConstantSectionalCurvature A := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B,R,hnormal,hΓ,hgB,htransB⟩ := exists_normal_atlas_of_smooth_metric A hg htrans
  have hclosedB (p : M) : ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      b ≠ p → c ≠ p → c ≠ b → IsClosed (hull B ({p,b,c} : Set M)) := by
    obtain ⟨U,hU,h⟩ := hclosed p
    refine ⟨U,hU,fun b hb c hc hbp hcp hcb => ?_⟩
    rw [← R.hull_eq]
    exact h b hb c hc hbp hcp hcb
  obtain ⟨k,hk⟩ := constant_curvature_of_local_distinct_closed_triples B hdim hΓ hgB
    htransB hnormal hclosedB
  refine ⟨k,fun i x hx a b c => ?_⟩
  have h := hk (R.oldIndex i) x ((R.chart_eq i).symm ▸ hx) a b c
  rwa [R.metric_eq i] at h

/-- Lytchak–Petrunin, Conjecture 1.3. Compactness is required only for
sets of exactly three points. The manifold need not be complete. -/
theorem lytchakPetrunin_conjecture_of_metricAtlas [PreconnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hcompact : ∀ S : Set M, S.ncard = 3 → IsCompact (hull A S)) :
    HasConstantSectionalCurvature A := by
  classical
  apply constant_curvature_of_distinct_closed_triples A hdim hg htrans
  intro p
  refine ⟨univ,univ_mem,fun b _ c _ hbp hcp hcb => (hcompact {p,b,c} ?_).isClosed⟩
  have h : p ∉ ({b,c} : Set M) := by simp [hbp.symm, hcp.symm]
  rw [Set.ncard_insert_of_not_mem h (by simp), Set.ncard_pair hcb.symm]

/-- Around a normal center, the stages of any compact set of generators
in a sufficiently small neighborhood are compact. The stages use all
ambient minimizers; the locally unique interpolation is constructed. -/
theorem exists_nhds_compact_ambient_stages_of_normal {i : ι} {p : M}
    (hn : NormalAt A i p) (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) :
    ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → IsCompact S → ∀ n : ℕ, IsCompact (stage A S n) := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
  have h0 : (0 : E) ∈ (A.chart i).target := hn.center ▸ (A.chart i).map_source hn.source
  obtain ⟨ε,hε,hambient⟩ := Metric.mem_nhds_iff.mp
    (eventually_ambient_chords g hΓ h0
      (fun v => (hn.inner_at_center v v).trans (real_inner_self_eq_norm_sq v)))
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨R,hR,htrap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  let r := min R (ε / 2)
  have hr : 0 < r := lt_min hR (half_pos hε)
  have hrε : r < ε := (min_le_right R (ε / 2)).trans_lt (half_lt_self hε)
  let F := (A.chart i).symm
  let K := F '' closedBall (0 : E) r
  let U := F '' ball (0 : E) r
  have hnear (ab : E × E) (ha : ab.1 ∈ closedBall 0 r) (hb : ab.2 ∈ closedBall 0 r) :
      ab ∈ ball ((0 : E),(0 : E)) ε := by
    change max (dist ab.1 0) (dist ab.2 0) < ε
    exact max_lt_iff.mpr ⟨ha.trans_lt hrε,hb.trans_lt hrε⟩
  have htarget : closedBall (0 : E) r ⊆ (A.chart i).target := fun a ha =>
    (hambient (hnear (a,0) ha (mem_closedBall_self hr.le))).1
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hsource : K ⊆ (A.chart i).source := by
    rintro _ ⟨a,ha,rfl⟩
    exact (A.chart i).map_target (htarget ha)
  have hcoords : MapsTo (A.chart i) K (closedBall (0 : E) r) := by
    rintro _ ⟨a,ha,rfl⟩
    simpa only [F,(A.chart i).right_inv (htarget ha)] using ha
  have hU : U ∈ 𝓝 p := by
    have hc := ((A.chart i).continuousOn p hn.source).continuousAt
      ((A.chart i).open_source.mem_nhds hn.source)
    have hv : ball (0 : E) r ∈ 𝓝 (A.chart i p) := by
      rw [hn.center]
      exact ball_mem_nhds 0 hr
    filter_upwards [hc.tendsto.eventually hv, (A.chart i).open_source.mem_nhds hn.source] with x hx hx'
    exact ⟨A.chart i x, hx, (A.chart i).left_inv hx'⟩
  let Q (z : (M × M) × ℝ) : (E × E) × ℝ :=
    ((A.chart i z.1.1,A.chart i z.1.2),z.2)
  let J (z : (M × M) × ℝ) := F (g.segment (Q z).1 z.2)
  have hsegment (ab : E × E) (ha : ab.1 ∈ closedBall 0 r) (hb : ab.2 ∈ closedBall 0 r) :
      ab ∈ g.segmentDomain ∧ ∀ t ∈ times, g.segment ab t ∈ closedBall 0 r := by
    have h := htrap r (min_le_left _ _) ab
      (by simpa [ShortHullTrapping.coordinateBall,e] using ha)
      (by simpa [ShortHullTrapping.coordinateBall,e] using hb)
    exact ⟨h.1,fun t ht => by simpa [ShortHullTrapping.coordinateBall,e] using h.2 t ht⟩
  have hQ : MapsTo Q ((K ×ˢ K) ×ˢ times) (g.segmentDomain ×ˢ times) := fun z hz =>
    ⟨(hsegment (Q z).1 (hcoords hz.1.1) (hcoords hz.1.2)).1,hz.2⟩
  have hJmaps : MapsTo J ((K ×ˢ K) ×ˢ times) K := fun z hz =>
    ⟨g.segment (Q z).1 z.2,(hsegment (Q z).1 (hcoords hz.1.1) (hcoords hz.1.2)).2 _ hz.2,rfl⟩
  have hJ : ContinuousOn J ((K ×ˢ K) ×ˢ times) := by
    have hc := (A.chart i).continuousOn.mono hsource
    have hQa : ContinuousOn (fun z : (M × M) × ℝ => A.chart i z.1.1)
        ((K ×ˢ K) ×ˢ times) :=
      hc.comp (continuous_fst.comp continuous_fst).continuousOn (fun _ hz => hz.1.1)
    have hQb : ContinuousOn (fun z : (M × M) × ℝ => A.chart i z.1.2)
        ((K ×ˢ K) ×ˢ times) :=
      hc.comp (continuous_snd.comp continuous_fst).continuousOn (fun _ hz => hz.1.2)
    exact (A.chart i).continuousOn_symm.comp
      (g.segment_continuous.comp ((hQa.prodMk hQb).prodMk continuous_snd.continuousOn) hQ)
      (fun z hz => htarget ((hsegment (Q z).1 (hcoords hz.1.1) (hcoords hz.1.2)).2 _ hz.2))
  have hchord (a b : M) (ha : a ∈ K) (hb : b ∈ K) :
      ∃ C : AffineChord A a b, C.Minimizing ∧
        (∀ t ∈ times, C.pos t = J ((a,b),t)) ∧
        ∀ D : AffineChord A a b, D.Minimizing → EqOn D.pos C.pos times := by
    have h := (hambient (hnear (A.chart i a,A.chart i b) (hcoords ha) (hcoords hb))).2.2
    rw [(A.chart i).left_inv (hsource ha),(A.chart i).left_inv (hsource hb)] at h
    obtain ⟨C,hC,hpos,_,_,huniq⟩ := h
    exact ⟨C,hC,hpos,huniq⟩
  refine ⟨U,hU,fun S hS hcompact n => ?_⟩
  suffices h : stage A S n ⊆ K ∧ IsCompact (stage A S n) from h.2
  induction n with
  | zero => exact ⟨hS.trans hUK,hcompact⟩
  | succ n ih =>
    let T := stage A S n
    have hsub : ((T ×ˢ T) ×ˢ times) ⊆ ((K ×ˢ K) ×ˢ times) :=
      fun _ hz => ⟨⟨ih.1 hz.1.1,ih.1 hz.1.2⟩,hz.2⟩
    have he : stage A S (n+1) = T ∪ J '' ((T ×ˢ T) ×ˢ times) := by
      ext x
      change (x ∈ T ∨ _) ↔ x ∈ T ∨ _
      apply or_congr_right
      constructor
      · rintro ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
        obtain ⟨C,_,hp,hu⟩ := hchord a b (ih.1 ha) (ih.1 hb)
        exact ⟨((a,b),t),⟨⟨ha,hb⟩,ht⟩,(hp t ht).symm.trans (hu D hD ht).symm⟩
      · rintro ⟨⟨⟨a,b⟩,t⟩,⟨⟨ha,hb⟩,ht⟩,rfl⟩
        obtain ⟨C,hC,hp,_⟩ := hchord a b (ih.1 ha) (ih.1 hb)
        exact ⟨a,ha,b,hb,C,hC,t,ht,hp t ht⟩
    rw [he]
    exact ⟨union_subset ih.1 (hJmaps.mono_left hsub).image_subset,
      ih.2.union (((ih.2.prod ih.2).prod isCompact_Icc).image_of_continuousOn (hJ.mono hsub))⟩

/-- Innami's exact two-stage hypothesis. Only stabilization of the
ordinary hull after two joins is assumed, and the neighborhoods
can be shrunk to the strong convexity scale of the ambient stages. -/
theorem innami_two_stage_of_metricAtlas [PreconnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hstage : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → S.ncard = 3 →
      hull A S = stage A S 2) :
    HasConstantSectionalCurvature A := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B,R,hnormal,hΓ,_,_⟩ := exists_normal_atlas_of_smooth_metric A hg htrans
  apply constant_curvature_of_distinct_closed_triples A hdim hg htrans
  intro p
  obtain ⟨i,hi⟩ := hnormal p
  have h0 : (0 : E) ∈ (B.chart i).target := hi.center ▸ (B.chart i).map_source hi.source
  obtain ⟨V,hV,hcompact⟩ := exists_nhds_compact_ambient_stages_of_normal B hi (hΓ i 0 h0)
  obtain ⟨U,hU,he⟩ := hstage p
  refine ⟨U ∩ V,inter_mem hU hV,fun b hb c hc hbp hcp hcb => ?_⟩
  have hsub (W : Set M) (hp : p ∈ W) (hb : b ∈ W) (hc : c ∈ W) :
      ({p,b,c} : Set M) ⊆ W :=
    insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
  have hcard : ({p,b,c} : Set M).ncard = 3 := by
    have h : p ∉ ({b,c} : Set M) := by simp [hbp.symm,hcp.symm]
    rw [Set.ncard_insert_of_not_mem h (by simp), Set.ncard_pair hcb.symm]
  rw [he _ (hsub U (mem_of_mem_nhds hU) hb.1 hc.1) hcard, R.stage_eq]
  exact (hcompact _ (hsub V (mem_of_mem_nhds hV) hb.2 hc.2) ((isCompact_singleton.insert b).insert p) 2).isClosed

/-- Conjecture 1.3 for a connected smooth Riemannian manifold in coordinates.
Only the metric and smooth chart data are supplied. -/
theorem lytchakPetrunin_conjecture [PreconnectedSpace M]
    (G : SmoothRiemannianAtlas ι E M) (hdim : 2 < Module.finrank ℝ E)
    (hcompact : ∀ S : Set M, S.ncard = 3 → IsCompact (hull G.toMetricAtlas S)) :
    HasConstantSectionalCurvature G.toMetricAtlas :=
  lytchakPetrunin_conjecture_of_metricAtlas G.toMetricAtlas hdim G.g_smooth
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)) hcompact

/-- Innami's three-point question from the same smooth Riemannian
metric and chart data, with stage zero equal to the generators. -/
theorem innami_two_stage [PreconnectedSpace M]
    (G : SmoothRiemannianAtlas ι E M) (hdim : 2 < Module.finrank ℝ E)
    (hstage : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → S.ncard = 3 →
      hull G.toMetricAtlas S = stage G.toMetricAtlas S 2) :
    HasConstantSectionalCurvature G.toMetricAtlas :=
  innami_two_stage_of_metricAtlas G.toMetricAtlas hdim G.g_smooth
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)) hstage

/-! Componentwise forms of the local rigidity statements. -/

/-- Local closedness of anchored triples gives one curvature value on each
connected component, without requiring the manifold to be connected. -/
theorem componentwise_curvature_of_local_distinct_closed_triples
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hclosed : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      b ≠ p → c ≠ p → c ≠ b → IsClosed (hull A ({p,b,c} : Set M))) :
    ∀ p : M, ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target →
      (A.chart i).symm x ∈ connectedComponent p → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B,R,hnormal,hΓ,hgB,htransB⟩ := exists_normal_atlas_of_smooth_metric A hg htrans
  have hclosedB (p : M) : ∃ U ∈ 𝓝 p, ∀ b ∈ U, ∀ c ∈ U,
      b ≠ p → c ≠ p → c ≠ b → IsClosed (hull B ({p,b,c} : Set M)) := by
    obtain ⟨U,hU,h⟩ := hclosed p
    refine ⟨U,hU,fun b hb c hc hbp hcp hcb => ?_⟩
    rw [← R.hull_eq]
    exact h b hb c hc hbp hcp hcb
  obtain ⟨κ,hκ,hmodel⟩ := locally_constant_curvature_of_local_distinct_closed_triples
    B hdim hΓ hgB htransB hnormal hclosedB
  intro p
  refine ⟨κ p, fun i x hx hxp a b c => ?_⟩
  have he : κ ((A.chart i).symm x) = κ p :=
    hκ.apply_eq_of_isPreconnected isPreconnected_connectedComponent hxp mem_connectedComponent
  have h := hmodel (R.oldIndex i) x ((R.chart_eq i).symm ▸ hx) a b c
  rw [R.chart_eq i, R.metric_eq i, he] at h
  exact h

/-- Theorem 2 in compactness-only form. The Hausdorff dimension bound in the
statement is unnecessary: compactness already implies closedness. -/
theorem innami_dimension_componentwise_of_metricAtlas
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hcompact : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → S.ncard = 3 →
      IsCompact (hull A S)) :
    ∀ p : M, ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target →
      (A.chart i).symm x ∈ connectedComponent p → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  apply componentwise_curvature_of_local_distinct_closed_triples A hdim hg htrans
  intro p
  obtain ⟨U,hU,hC⟩ := hcompact p
  refine ⟨U,hU,fun b hb c hc hbp hcp hcb => (hC {p,b,c} ?_ ?_).isClosed⟩
  · exact insert_subset (mem_of_mem_nhds hU) (insert_subset hb (singleton_subset_iff.mpr hc))
  · have h : p ∉ ({b,c} : Set M) := by simp [hbp.symm,hcp.symm]
    rw [Set.ncard_insert_of_not_mem h (by simp), Set.ncard_pair hcb.symm]

/-- Interpolation restricted to minimizing chords contained in the neighborhood.
Stage zero is the generating set. -/
def stageWithin (U S : Set M) : ℕ → Set M
  | 0 => S
  | n+1 => stageWithin U S n ∪ {x | ∃ a ∈ stageWithin U S n, ∃ b ∈ stageWithin U S n,
      ∃ D : AffineChord A a b, D.Minimizing ∧ MapsTo D.pos times U ∧
        ∃ t ∈ times, D.pos t = x}

/-- The ordinary hull formed inside the neighborhood. -/
def hullWithin (U S : Set M) : Set M := ⋃ n, stageWithin A U S n

/-- The confinement property of a strongly convex normal neighborhood.
Only this part of strong convexity is needed to compare the stages. -/
def MinimizersStayIn (U : Set M) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ D : AffineChord A a b, D.Minimizing → MapsTo D.pos times U

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem stageWithin_eq_stage {U S : Set M} (hU : MinimizersStayIn A U)
    (hS : S ⊆ U) (n : ℕ) : stageWithin A U S n = stage A S n := by
  have hsub (k : ℕ) : stage A S k ⊆ U := by
    induction k with
    | zero => exact hS
    | succ k ih =>
      rintro x (hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩)
      · exact ih hx
      · exact hU a (ih ha) b (ih hb) D hD ht
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    simp only [stageWithin, stage, ih, mem_union, mem_setOf_eq]
    constructor
    · rintro (hx | ⟨a,ha,b,hb,D,hD,_,t,ht,he⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a,ha,b,hb,D,hD,t,ht,he⟩
    · rintro (hx | ⟨a,ha,b,hb,D,hD,t,ht,he⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a,ha,b,hb,D,hD,hU a (hsub n ha) b (hsub n hb) D hD,t,ht,he⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem hullWithin_eq_hull {U S : Set M} (hU : MinimizersStayIn A U)
    (hS : S ⊆ U) : hullWithin A U S = hull A S := by
  unfold hullWithin hull
  exact iUnion_congr fun n => stageWithin_eq_stage A hU hS n

/-- Innami's two-stage hypothesis on neighborhoods, componentwise. -/
theorem innami_two_stage_componentwise_of_metricAtlas
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (htrans : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hstage : ∀ p : M, ∃ U ∈ 𝓝 p, MinimizersStayIn A U ∧
      ∀ S : Set M, S ⊆ U → S.ncard = 3 → hullWithin A U S = stageWithin A U S 2) :
    ∀ p : M, ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target →
      (A.chart i).symm x ∈ connectedComponent p → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B,R,hnormal,hΓ,_,_⟩ := exists_normal_atlas_of_smooth_metric A hg htrans
  apply componentwise_curvature_of_local_distinct_closed_triples A hdim hg htrans
  intro p
  obtain ⟨i,hi⟩ := hnormal p
  have h0 : (0 : E) ∈ (B.chart i).target := hi.center ▸ (B.chart i).map_source hi.source
  obtain ⟨V,hV,hcompact⟩ := exists_nhds_compact_ambient_stages_of_normal B hi (hΓ i 0 h0)
  obtain ⟨U,hU,hsafe,he⟩ := hstage p
  refine ⟨U ∩ V,inter_mem hU hV,fun b hb c hc hbp hcp hcb => ?_⟩
  have hsub (W : Set M) (hp : p ∈ W) (hb : b ∈ W) (hc : c ∈ W) :
      ({p,b,c} : Set M) ⊆ W :=
    insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
  have hcard : ({p,b,c} : Set M).ncard = 3 := by
    have h : p ∉ ({b,c} : Set M) := by simp [hbp.symm,hcp.symm]
    rw [Set.ncard_insert_of_not_mem h (by simp), Set.ncard_pair hcb.symm]
  have hsubU := hsub U (mem_of_mem_nhds hU) hb.1 hc.1
  have he' : hull A ({p,b,c} : Set M) = stage A {p,b,c} 2 := by
    rw [← hullWithin_eq_hull A hsafe hsubU, he _ hsubU hcard,
      stageWithin_eq_stage A hsafe hsubU]
  rw [he', R.stage_eq]
  exact (hcompact _ (hsub V (mem_of_mem_nhds hV) hb.2 hc.2)
    ((isCompact_singleton.insert b).insert p) 2).isClosed

/-- The local compact-hull theorem, with one curvature value per connected
component. Compactness suffices; the paper's Hausdorff dimension bound is
therefore not needed. -/
theorem innami_dimension_componentwise
    (G : SmoothRiemannianAtlas ι E M) (hdim : 2 < Module.finrank ℝ E)
    (hcompact : ∀ p : M, ∃ U ∈ 𝓝 p, MinimizersStayIn G.toMetricAtlas U ∧
      ∀ S : Set M, S ⊆ U → S.ncard = 3 → IsCompact (hullWithin G.toMetricAtlas U S)) :
    ∀ p : M, ∃ k : ℝ, ∀ i x, x ∈ (G.chart i).target →
      (G.chart i).symm x ∈ connectedComponent p → ∀ a b c : E,
      riemann (G.toMetricAtlas.metric i).Γ x a b c =
        k • ((G.g i x b c) • a - (G.g i x a c) • b) := by
  apply innami_dimension_componentwise_of_metricAtlas G.toMetricAtlas hdim G.g_smooth
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top))
  intro p
  obtain ⟨U,hU,hsafe,hC⟩ := hcompact p
  refine ⟨U,hU,fun S hS hcard => ?_⟩
  rw [← hullWithin_eq_hull G.toMetricAtlas hsafe hS]
  exact hC S hS hcard

/-- Innami's two-stage corollary on strongly convex neighborhoods, without a
connectedness assumption. -/
theorem innami_two_stage_componentwise
    (G : SmoothRiemannianAtlas ι E M) (hdim : 2 < Module.finrank ℝ E)
    (hstage : ∀ p : M, ∃ U ∈ 𝓝 p, MinimizersStayIn G.toMetricAtlas U ∧
      ∀ S : Set M, S ⊆ U → S.ncard = 3 →
        hullWithin G.toMetricAtlas U S = stageWithin G.toMetricAtlas U S 2) :
    ∀ p : M, ∃ k : ℝ, ∀ i x, x ∈ (G.chart i).target →
      (G.chart i).symm x ∈ connectedComponent p → ∀ a b c : E,
      riemann (G.toMetricAtlas.metric i).Γ x a b c =
        k • ((G.g i x b c) • a - (G.g i x a c) • b) :=
  innami_two_stage_componentwise_of_metricAtlas G.toMetricAtlas hdim G.g_smooth
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)) hstage

#print axioms KKM.CubicHullSchur.innami_dimension_componentwise
#print axioms KKM.CubicHullSchur.innami_two_stage_componentwise

end KKM.CubicHullSchur

#print axioms KKM.CubicHullSchur.lytchakPetrunin_conjecture
#print axioms KKM.CubicHullSchur.exists_nhds_compact_ambient_stages_of_normal
#print axioms KKM.CubicHullSchur.innami_two_stage
