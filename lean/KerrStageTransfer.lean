import KerrAmbient

open Filter Set
open KKM KKM.ShortGeodesicChart KKM.HullInterpolation KKM.ManifoldLength
  KKM.NormalChartLength KKM.GaussLemma KKM.EinsteinRepeatedMinimizingHull
  KKM.ShortChordOrdinaryTransfer
open scoped Topology

namespace KerrAmbient

/-- Transfer all stages to the full ambient minimizing hull. Only the
minimizers with endpoints in the short closure are used. -/
theorem ambient_stages_eq {E Y M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] (A : MetricAtlas ι Y M) (i : ι) (e : E ≃ₜ Y)
    {D : E × E → E} {p : E} (g : ShortExponential D p) (S : Set E)
    (hseg : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      (a,b) ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t ∈ closure (shortHull g S))
    (ha : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      ∃ C : AffineChord A ((A.chart i).symm (e a)) ((A.chart i).symm (e b)),
        C.Minimizing ∧ EqOn C.pos (fun t => (A.chart i).symm (e (g.segment (a,b) t))) times ∧
        ∀ W : AffineChord A ((A.chart i).symm (e a)) ((A.chart i).symm (e b)),
          W.Minimizing → EqOn W.pos C.pos times) :
    ∀ n, EinsteinRepeatedAmbientHull.stage A ((A.chart i).symm ∘ e '' S) n =
      ((A.chart i).symm ∘ e) '' HullStageDescent.stage (shortInterp g) S n := by
  classical
  let F := (A.chart i).symm ∘ e
  let J := HullStageDescent.stage (shortInterp g) S
  change ∀ n, EinsteinRepeatedAmbientHull.stage A (F '' S) n = F '' J n
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hQ (x : E) (hx : x ∈ J n) : x ∈ closure (shortHull g S) :=
      subset_closure (mem_iUnion.mpr ⟨n, hx⟩)
    ext x
    constructor
    · rintro (hx | ⟨a,ha',b,hb,C,hC,t,ht,rfl⟩)
      · obtain ⟨y,hy,rfl⟩ := ih ▸ hx
        exact ⟨y, Or.inl hy, rfl⟩
      · obtain ⟨a',ha'',rfl⟩ := ih ▸ ha'
        obtain ⟨b',hb',rfl⟩ := ih ▸ hb
        obtain ⟨D,_,hD,hu⟩ := ha a' (hQ _ ha'') b' (hQ _ hb')
        refine ⟨g.segment (a',b') t, Or.inr ⟨a',ha'',b',hb',⟨t,ht⟩,?_⟩, ?_⟩
        · exact if_pos (hseg _ (hQ _ ha'') _ (hQ _ hb')).1
        · exact ((hu C hC ht).trans (hD ht)).symm
    · rintro ⟨y,hy,rfl⟩
      rcases hy with hy | ⟨a,ha',b,hb,t,he⟩
      · exact Or.inl (ih.symm ▸ mem_image_of_mem F hy)
      · obtain ⟨C,hC,hpos,_⟩ := ha a (hQ _ ha') b (hQ _ hb)
        have he' : g.segment (a,b) t = y := by
          simpa only [shortInterp, if_pos (hseg _ (hQ _ ha') _ (hQ _ hb)).1] using he
        exact Or.inr ⟨F a, ih.symm ▸ mem_image_of_mem F ha',
          F b, ih.symm ▸ mem_image_of_mem F hb,C,hC,t,t.property,
          (hpos t.property).trans (congrArg F he')⟩

/-- Compact closure and interior under a partial homeomorphism. -/
theorem closure_interior {E M : Type} [TopologicalSpace E] [TopologicalSpace M] [T2Space M]
    (e : PartialHomeomorph M E) (S : Set E)
    (hc : IsCompact (closure S)) (hd : closure S ⊆ e.target)
    (hi : (interior (closure S)).Nonempty) :
    closure (e.symm '' S) = e.symm '' closure S ∧
      (interior (closure (e.symm '' S))).Nonempty := by
  have hcont : ContinuousOn (e.symm : E → M) (closure S) := e.continuousOn_symm.mono hd
  have hcomp := hc.image_of_continuousOn hcont
  have heq : closure (e.symm '' S) = e.symm '' closure S := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hcomp.isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact (hcont x hx).mono subset_closure |>.mem_closure hx (mapsTo_image _ _)
  refine ⟨heq, ?_⟩
  rw [heq]
  obtain ⟨x,hx⟩ := hi
  have hopen : IsOpen (e.symm '' interior (closure S)) :=
    e.symm.isOpen_image_of_subset_source isOpen_interior (by
      simpa only [PartialHomeomorph.symm_source] using
        (interior_subset.trans hd : interior (closure S) ⊆ e.target))
  exact ⟨e.symm x, interior_maximal (image_mono interior_subset) hopen (mem_image_of_mem _ hx)⟩

theorem frontier_transfer {E M : Type} [TopologicalSpace E] [TopologicalSpace M] [T2Space M]
    (e : PartialHomeomorph M E) (S : Set E)
    (hc : IsCompact (closure S)) (hd : closure S ⊆ e.target)
    (hi : (interior (closure S)).Nonempty) {p : E}
    (hp : p ∈ frontier (closure S)) : e.symm p ∈ frontier (closure (e.symm '' S)) := by
  have heq := (closure_interior e S hc hd hi).1
  have hp' : p ∈ closure S := by
    simpa only [closure_closure] using (frontier_subset_closure hp)
  rw [heq]
  change e.symm p ∈ closure (e.symm '' closure S) ∧
    e.symm p ∉ interior (e.symm '' closure S)
  refine ⟨subset_closure (mem_image_of_mem _ hp'), ?_⟩
  intro h
  have hn : e.symm ⁻¹' (e.symm '' closure S) ∈ 𝓝 p :=
    (e.continuousAt_symm (hd hp')).tendsto (mem_interior_iff_mem_nhds.mp h)
  have ht : e.target ∈ 𝓝 p := e.open_target.mem_nhds (hd hp')
  have hq : closure S ∈ 𝓝 p := Filter.mem_of_superset (Filter.inter_mem hn ht) (by
    rintro x ⟨⟨y,hy,he⟩,hx⟩
    have he' : y = x := e.symm.injOn (hd hy) hx he
    exact he' ▸ hy)
  have : p ∈ interior (closure S) := mem_interior_iff_mem_nhds.mpr hq
  exact (disjoint_interior_frontier.le_bot ⟨this,hp⟩)

theorem ambient_contact_transfer {E Y M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [T2Space M] (A : MetricAtlas ι Y M) (i : ι) (e : E ≃ₜ Y)
    {D : E × E → E} {p : E} (g : ShortExponential D p) (S : Set E)
    (hc : IsCompact (closure (shortHull g S))) (hi : (interior (closure (shortHull g S))).Nonempty)
    (hd : closure (shortHull g S) ⊆ e ⁻¹' (A.chart i).target)
    (hs : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      (a,b) ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t ∈ closure (shortHull g S))
    (ha : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      ∃ C : AffineChord A ((A.chart i).symm (e a)) ((A.chart i).symm (e b)),
        C.Minimizing ∧ EqOn C.pos (fun t => (A.chart i).symm (e (g.segment (a,b) t))) times ∧
        ∀ W : AffineChord A ((A.chart i).symm (e a)) ((A.chart i).symm (e b)),
          W.Minimizing → EqOn W.pos C.pos times)
    {q : E} (hq : q ∈ frontier (closure (shortHull g S))) (ho : q ∉ shortHull g S)
    (hn : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S), a ≠ b →
      ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q) :
    let F := (A.chart i).symm ∘ e
    let H := EinsteinRepeatedAmbientHull.hull A (F '' S)
    IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧
      (∀ n, EinsteinRepeatedAmbientHull.stage A (F '' S) n =
        F '' HullStageDescent.stage (shortInterp g) S n) ∧
      closure H = F '' closure (shortHull g S) ∧
      F q ∈ frontier (closure H) ∧ F q ∉ H ∧
      ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
        ∀ C : AffineChord A x y, C.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ F q := by
  classical
  let d := (A.chart i).trans e.symm.toPartialHomeomorph
  let F := (A.chart i).symm ∘ e
  let T := shortHull g S
  let H := EinsteinRepeatedAmbientHull.hull A (F '' S)
  have hF : (d.symm : E → M) = F := rfl
  have hd' : closure T ⊆ d.target := by
    intro x hx
    change x ∈ e.symm.toPartialHomeomorph.target ∩
      ((e.symm.toPartialHomeomorph).symm : E → Y) ⁻¹' (A.chart i).target
    exact ⟨Set.mem_univ _, hd hx⟩
  have hst := ambient_stages_eq A i e g S hs ha
  have hH : H = F '' T := by
    change (⋃ n, EinsteinRepeatedAmbientHull.stage A (F '' S) n) = F '' (⋃ n,
      HullStageDescent.stage (shortInterp g) S n)
    rw [image_iUnion]
    exact iUnion_congr hst
  have hcl : closure H = F '' closure T := by
    rw [hH]
    simpa only [hF] using (closure_interior d T hc hd' hi).1
  have hf := frontier_transfer d T hc hd' hi hq
  rw [hF, ← hH] at hf
  have hint := (closure_interior d T hc hd' hi).2
  rw [hF, ← hH] at hint
  have hmiss : F q ∉ H := by
    rw [hH]
    rintro ⟨x,hx,he⟩
    have hqx : q ∈ closure T := by
      simpa only [closure_closure] using (frontier_subset_closure hq)
    have he' : d.symm x = d.symm q := by simpa only [hF] using he
    exact ho ((d.symm.injOn (hd' (subset_closure hx)) (hd' hqx) he') ▸ hx)
  have hcomp : IsCompact (closure H) := by
    rw [hcl]
    simpa only [hF] using hc.image_of_continuousOn (d.continuousOn_symm.mono hd')
  refine ⟨hcomp, hint, hst, hcl, hf, hmiss, ?_⟩
  intro x hx y hy hxy C hC t ht he
  obtain ⟨a,ha',rfl⟩ := hcl ▸ hx
  obtain ⟨b,hb',rfl⟩ := hcl ▸ hy
  have hab : a ≠ b := fun h => hxy (congrArg F h)
  obtain ⟨D,_,hD,hu⟩ := ha a ha' b hb'
  have he' : F (g.segment (a,b) t) = F q :=
    ((hu C hC ⟨ht.1.le,ht.2.le⟩).trans (hD ⟨ht.1.le,ht.2.le⟩)).symm.trans he
  have hqt : q ∈ closure T := by
    simpa only [closure_closure] using (frontier_subset_closure hq)
  have he'' : d.symm (g.segment (a,b) t) = d.symm q := by simpa only [hF] using he'
  exact hn a ha' b hb' hab t ht
    (d.symm.injOn (hd' ((hs a ha' b hb').2 t ⟨ht.1.le,ht.2.le⟩)) (hd' hqt) he'')

/-- The closure is segment-convex when its pairs lie in the short domain. -/
theorem closure_shortHull_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : E × E → E} {p : E} (g : ShortExponential D p) (S : Set E)
    (hd : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      (a,b) ∈ g.segmentDomain) :
    ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      (a,b) ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        g.segment (a,b) t ∈ closure (shortHull g S) := by
  intro a ha b hb
  refine ⟨hd a ha b hb, ?_⟩
  intro t ht
  let f : E × E → E := fun z => g.segment z t
  have hf : ContinuousOn f g.segmentDomain := by
    exact g.segment_continuous.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, ht⟩)
  have hab : (a,b) ∈ closure (shortHull g S ×ˢ shortHull g S) := by
    rw [closure_prod_eq]
    exact ⟨ha,hb⟩
  have hca : ContinuousWithinAt f (shortHull g S ×ˢ shortHull g S) (a,b) :=
    ((hf _ (hd a ha b hb)).continuousAt (g.segmentDomain_open.mem_nhds (hd a ha b hb))).continuousWithinAt
  exact hca.mem_closure hab (fun z hz => shortHull_segmentClosed g S z
    (hd _ (subset_closure hz.1) _ (subset_closure hz.2)) hz.1 hz.2 t ht)

end KerrAmbient
