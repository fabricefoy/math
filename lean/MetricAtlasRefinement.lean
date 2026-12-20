import EinsteinRepeatedAmbientHull

/-! Adding subordinate charts that agree with the original metric preserves
ambient minimizing chords and every stage of the geodesic hull. -/

open Set

namespace KKM.ManifoldLength

open NormalChartLength EinsteinRepeatedAmbientHull

variable {E M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M} {B : MetricAtlas κ E M}

/-- The new atlas retains the original charts and every new chart is
contained in an original chart. Both atlases have their own checked
metric overlap identities. -/
structure AtlasRefinement (A : MetricAtlas ι E M) (B : MetricAtlas κ E M) where
  oldIndex : ι → κ
  chart_eq : ∀ i, B.chart (oldIndex i) = A.chart i
  metric_eq : ∀ i, B.metric (oldIndex i) = A.metric i
  parent : κ → ι
  subordinate : ∀ j, (B.chart j).source ⊆ (A.chart (parent j)).source

namespace AtlasRefinement

variable (R : AtlasRefinement A B)

private theorem curve_copy {a b : M} (i : ι)
    (γ : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b)) :
    ∃ δ : ChartCurve (B.chart (R.oldIndex i)).target
        (B.chart (R.oldIndex i) a) (B.chart (R.oldIndex i) b),
      δ.pos = γ.pos ∧ δ.length (B.metric (R.oldIndex i)).g =
        γ.length (A.metric i).g ∧
      (IsAffine (B.metric (R.oldIndex i)) δ ↔ IsAffine (A.metric i) γ) := by
  rw [R.chart_eq i, R.metric_eq i]
  exact ⟨γ, rfl, rfl, Iff.rfl⟩

include R

private theorem piece_copy {a b : M} (P : Piece A a b) :
    ∃ Q : Piece B a b, Q.length = P.length := by
  obtain ⟨δ, _, hL, _⟩ := R.curve_copy P.index P.curve
  exact ⟨⟨R.oldIndex P.index, by rw [R.chart_eq]; exact P.start_mem,
    by rw [R.chart_eq]; exact P.finish_mem, δ⟩, hL⟩

private theorem piece_parent {a b : M} (P : Piece B a b) :
    ∃ Q : Piece A a b, Q.length = P.length := by
  let i := R.parent P.index
  have hi : MapsTo P.pos times (A.chart i).source := fun _ ht =>
    R.subordinate P.index ((B.chart P.index).map_target (P.curve.mem ht))
  have hai : a ∈ (A.chart i).source := P.start ▸ hi (by exact ⟨le_rfl, zero_le_one⟩)
  have hbi : b ∈ (A.chart i).source := P.finish ▸ hi (by exact ⟨zero_le_one, le_rfl⟩)
  have hlift (j : κ) (he : B.chart j = A.chart i) (hm : B.metric j = A.metric i) :
      ∃ δ : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b),
        δ.length (A.metric i).g = P.length := by
    rw [← he, ← hm]
    have hj : MapsTo P.pos times (B.chart j).source := he ▸ hi
    have htarget : MapsTo ((B.chart j) ∘ P.pos) times (B.chart j).target :=
      fun _ ht => (B.chart j).map_source (hj ht)
    exact ⟨P.rechart j htarget hj, P.rechart_length j htarget hj⟩
  obtain ⟨δ, hL⟩ := hlift (R.oldIndex i) (R.chart_eq i) (R.metric_eq i)
  exact ⟨⟨i, hai, hbi, δ⟩, hL⟩

omit R in
private theorem path_reexpress {I J : Type*}
    {C : MetricAtlas I E M} {D : MetricAtlas J E M}
    (h : ∀ {x y : M} (P : Piece C x y), ∃ Q : Piece D x y, Q.length = P.length)
    {a b : M} (P : PiecewisePath C a b) :
    ∃ Q : PiecewisePath D a b, Q.length = P.length := by
  choose Q hQ using fun i : Fin P.n => h (P.piece i)
  exact ⟨⟨P.n, P.point, P.start, P.finish, Q⟩, Finset.sum_congr rfl (fun i _ => hQ i)⟩

omit R in
private theorem subinterval {s t : ℝ} (hst : s ≤ t) :
    MapsTo (fun u : ℝ => s + (t - s) * u) times (Icc s t) := by
  intro u hu
  change s ≤ s + (t - s) * u ∧ s + (t - s) * u ≤ t
  exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hst) hu.1],
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hst) hu.2]⟩

private theorem chord_copy {a b : M} (C : AffineChord A a b) :
    ∃ D : AffineChord B a b, D.pos = C.pos ∧ D.length = C.length := by
  refine ⟨⟨C.pos, C.start, C.finish, C.continuous, C.length, C.nonnegative, ?_⟩, rfl, rfl⟩
  intro j s t hs ht hst hj
  let i := R.parent j
  have hi : MapsTo C.pos (Icc s t) (A.chart i).source := hj.mono_right (R.subordinate j)
  obtain ⟨γ, ha, hL, hp⟩ := C.in_chart i s t hs ht hst hi
  let k := R.oldIndex i
  have he := R.chart_eq i
  obtain ⟨δ, hδp, hδL, hδa⟩ := R.curve_copy i γ
  let P : Piece B (C.pos s) (C.pos t) :=
    ⟨k, by rw [he]; exact hi ⟨le_rfl, hst.le⟩,
      by rw [he]; exact hi ⟨hst.le, le_rfl⟩, δ⟩
  have hpos (u : ℝ) (hu : u ∈ times) : P.pos u = C.pos (s + (t - s) * u) := by
    change (B.chart k).symm (δ.pos u) = _
    rw [hδp, he, hp u hu, (A.chart i).left_inv (hi (subinterval hst.le hu))]
  have hsrc : MapsTo P.pos times (B.chart j).source := fun u hu =>
    hpos u hu ▸ hj (subinterval hst.le hu)
  have htgt : MapsTo ((B.chart j) ∘ P.pos) times (B.chart j).target :=
    fun _ hu => (B.chart j).map_source (hsrc hu)
  refine ⟨P.rechart j htgt hsrc, P.rechart_affine j htgt hsrc (hδa.mpr ha), ?_, ?_⟩
  · rw [P.rechart_length j htgt hsrc]
    exact hδL.trans hL
  · exact fun u hu => congrArg (B.chart j) (hpos u hu)

private theorem chord_parent {a b : M} (C : AffineChord B a b) :
    ∃ D : AffineChord A a b, D.pos = C.pos ∧ D.length = C.length := by
  refine ⟨⟨C.pos, C.start, C.finish, C.continuous, C.length, C.nonnegative, ?_⟩, rfl, rfl⟩
  intro i s t hs ht hst hi
  have hcopy := C.in_chart (R.oldIndex i) s t hs ht hst
  rw [R.chart_eq i, R.metric_eq i] at hcopy
  exact hcopy hi

theorem minimizing_iff {a b : M} (C : ℝ → M) (l : ℝ) :
    (∃ D : AffineChord A a b, D.Minimizing ∧ D.pos = C ∧ D.length = l) ↔
      (∃ D : AffineChord B a b, D.Minimizing ∧ D.pos = C ∧ D.length = l) := by
  constructor
  · rintro ⟨D, hm, hp, hl⟩
    obtain ⟨D', hp', hl'⟩ := R.chord_copy D
    refine ⟨D', fun P => ?_, hp'.trans hp, hl'.trans hl⟩
    obtain ⟨Q, hQ⟩ := path_reexpress R.piece_parent P
    exact hl' ▸ hQ ▸ hm Q
  · rintro ⟨D, hm, hp, hl⟩
    obtain ⟨D', hp', hl'⟩ := R.chord_parent D
    refine ⟨D', fun P => ?_, hp'.trans hp, hl'.trans hl⟩
    obtain ⟨Q, hQ⟩ := path_reexpress R.piece_copy P
    exact hl' ▸ hQ ▸ hm Q

theorem stage_eq (gen : Set M) (n : ℕ) : stage A gen n = stage B gen n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    simp only [stage, ih, mem_union, mem_setOf_eq]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨a, ha, b, hb, D, hD, t, ht, hxt⟩
      obtain ⟨Q, hQ, hp, _⟩ := (R.minimizing_iff D.pos D.length).mp ⟨D, hD, rfl, rfl⟩
      exact ⟨a, ha, b, hb, Q, hQ, t, ht, by rwa [hp]⟩
    · rintro ⟨a, ha, b, hb, D, hD, t, ht, hxt⟩
      obtain ⟨Q, hQ, hp, _⟩ := (R.minimizing_iff D.pos D.length).mpr ⟨D, hD, rfl, rfl⟩
      exact ⟨a, ha, b, hb, Q, hQ, t, ht, by rwa [hp]⟩

theorem hull_eq (gen : Set M) : hull A gen = hull B gen :=
  congrArg (fun H : ℕ → Set M => ⋃ n, H n) (funext (R.stage_eq gen))

end AtlasRefinement
end KKM.ManifoldLength
