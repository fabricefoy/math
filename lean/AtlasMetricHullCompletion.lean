import RegularMetricHullCompletion
import ManifoldPathMetric
import EinsteinRepeatedAmbientHull

open Set Filter Metric
open scoped Topology
open UniformSpace (Completion)

namespace KKM.AtlasMetricHullCompletion

open ManifoldLength NormalChartLength EinsteinRepeatedAmbientHull RegularMetricCompletion

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M]
  {A : MetricAtlas ι E M}

/-- If a minimizing affine trace lies in a chart, each parameter value is
a between-point for the atlas path metric. -/
theorem between_of_chord_in_chart (hd : dist = A.pathLengthDistance)
    {a b : M} (D : AffineChord A a b) (hD : D.Minimizing) (i : ι)
    (hin : MapsTo D.pos times (A.chart i).source) {t : ℝ} (ht : t ∈ times) :
    dist a (D.pos t) + dist (D.pos t) b = dist a b := by
  by_cases ht0 : t = 0
  · simp [ht0,D.start]
  by_cases ht1 : t = 1
  · simp [ht1,D.finish]
  have h0 : 0 ∈ times := ⟨le_rfl,zero_le_one⟩
  have h1 : 1 ∈ times := ⟨zero_le_one,le_rfl⟩
  have hlen {s u : ℝ} (hs : s ∈ times) (hu : u ∈ times) (hsu : s < u) :
      ∃ P : Piece A (D.pos s) (D.pos u), P.length = (u-s)*D.length := by
    obtain ⟨γ,_,hγ,_⟩ := D.in_chart i s u hs hu hsu
      (hin.mono_left (Icc_subset_Icc hs.1 hu.2))
    exact ⟨⟨i,hin hs,hin hu,γ⟩,hγ⟩
  obtain ⟨P,hP⟩ := hlen h0 h1 zero_lt_one
  have hP' : P.length = D.length := by simpa using hP
  have hwhole : A.pathLengthDistance a b = D.length := by
    let P' : Piece A a b := P.relabel D.start.symm D.finish.symm
    have hp' : P'.length = D.length := by
      simpa only [P',Piece.relabel_length] using hP'
    refine le_antisymm ((A.pathLengthDistance_le_piece P').trans hp'.le) ?_
    obtain ⟨Q,hQ⟩ := P'.exists_path
    have he : {l : ℝ | ∃ P : PiecewisePath A a b, P.length = l}.Nonempty := ⟨Q.length,Q,rfl⟩
    apply le_csInf he
    rintro l ⟨P'',rfl⟩
    exact hD P''
  obtain ⟨P₁,hP₁⟩ := hlen h0 ht (lt_of_le_of_ne ht.1 (Ne.symm ht0))
  obtain ⟨P₂,hP₂⟩ := hlen ht h1 (lt_of_le_of_ne ht.2 ht1)
  have hp₁ := A.pathLengthDistance_le_piece P₁
  have hp₂ := A.pathLengthDistance_le_piece P₂
  rw [hP₁,D.start,sub_zero,← hd] at hp₁
  rw [hP₂,D.finish,← hd] at hp₂
  have h := dist_triangle a (D.pos t) b
  have hd' : dist a b = D.length := hd ▸ hwhole
  linarith

theorem metric_stage_eq (S : Set M)
    (hchord : ∀ a ∈ closure (hull A S), ∀ b ∈ closure (hull A S), ∀ z,
      dist a z + dist z b = dist a b ↔
        ∃ D : AffineChord A a b, D.Minimizing ∧ ∃ t ∈ times, D.pos t = z)
    (n : ℕ) : metricStage S n = stage A S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs (a : M) (ha : a ∈ stage A S n) : a ∈ closure (hull A S) :=
      subset_closure (mem_iUnion.mpr ⟨n,ha⟩)
    ext z
    simp only [metricStage,ih,stage,mem_union,mem_setOf_eq]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      obtain ⟨D,hD,t,ht,he⟩ := (hchord a (hs a ha) b (hs b hb) z).mp h
      exact ⟨a,ha,b,hb,D,hD,t,ht,he⟩
    · rintro ⟨a,ha,b,hb,D,hD,t,ht,he⟩
      exact ⟨a,ha,b,hb,(hchord a (hs a ha) b (hs b hb) z).mpr ⟨D,hD,t,ht,he⟩⟩

theorem completion_of_atlas_hull [WeaklyLocallyCompactSpace M] (p : M) :
    ∃ R > 0, ∀ r ∈ Ioo 0 R, ∀ S : Set M,
      let H := hull A S
      let f : M → Completion M := (↑)
      let H' := metricHull (f '' S)
      (∀ a ∈ closure H, ∀ b ∈ closure H, ∀ z,
        dist a z + dist z b = dist a b ↔
          ∃ D : AffineChord A a b, D.Minimizing ∧ ∃ t ∈ times, D.pos t = z) →
      H ⊆ closedBall p r → IsCompact (closure H) →
      (∀ n, metricStage (f '' S) n = f '' stage A S n) ∧
      H' = f '' H ∧ closure H' = f '' closure H ∧ IsCompact (closure H') ∧
      ((interior (closure H)).Nonempty → (interior (closure H')).Nonempty) ∧
      (¬ IsClosed H → ¬ IsClosed H') ∧
      ∀ z ∈ closure H, z ∉ H →
        (∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
          ∀ D : AffineChord A a b, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ z) →
        f z ∈ closure H' ∧ f z ∉ H' ∧
        ∀ a ∈ closure H', ∀ b ∈ closure H', f z ≠ a → f z ≠ b →
          dist a (f z) + dist (f z) b ≠ dist a b := by
  obtain ⟨R₁,hR₁,h₁⟩ := metric_hull_in_completion p
  obtain ⟨R₂,hR₂,h₂⟩ := compact_closure_and_extreme_in_completion p
  refine ⟨min R₁ R₂,lt_min hR₁ hR₂,?_⟩
  intro r hr S H f H' hch htrap hc
  have hs := metric_stage_eq S hch
  have he : metricHull S = H := by simp only [metricHull,H,hull,hs]
  obtain ⟨hstage,hh⟩ := h₁ r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ S (he.symm ▸ htrap)
  obtain ⟨hcl,hcompact,hn,hext⟩ :=
    h₂ r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ S (he.symm ▸ htrap) (he.symm ▸ hc)
  rw [he] at hh hcl hn hext
  refine ⟨fun n => (hstage n).trans (congrArg (f '' ·) (hs n)),hh,hcl,hcompact,?_,hn,?_⟩
  · intro hi
    have hsub : f '' interior (closure H) ⊆ interior (closure H') :=
      interior_maximal (hcl.symm ▸ image_mono interior_subset)
        (completion_openEmbedding.isOpenMap _ isOpen_interior)
    exact (hi.image f).mono hsub
  · intro z hz hnot hD
    apply hext z hz hnot
    intro a ha b hb hza hzb hbwt
    have hab : a ≠ b := by
      rintro rfl
      have he := dist_pos.mpr hza
      rw [dist_comm a z,dist_self] at hbwt
      linarith
    obtain ⟨D,hDmin,t,ht,htz⟩ := (hch a ha b hb z).mp hbwt
    have hti : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · intro h
        rw [← h,D.start] at htz
        exact hza htz.symm
      · intro h
        rw [h,D.finish] at htz
        exact hzb htz.symm
    exact hD a ha b hb hab D hDmin t hti htz

#print axioms between_of_chord_in_chart
#print axioms completion_of_atlas_hull

end KKM.AtlasMetricHullCompletion
