import HullStageDescent

/-! Finite interpolation descent for the three generator fans. -/

open Set
open scoped unitInterval

namespace KKM.ComplexHullBoundary

open HullStageDescent

variable {X : Type*} (interp : X → X → I → X) (generators : Set X)

/-- For three generators, stage one is the union of their three edges. -/
def edges : Set X := stage interp generators 1

/-- All segments from a generator to a point on a generator edge. -/
def fans : Set X :=
  {x | ∃ a ∈ generators, ∃ z ∈ edges interp generators, ∃ t : I, interp a z t = x}

theorem edges_subset_fans (hgen : generators.Nonempty)
    (hone : ∀ a b, interp a b 1 = b) : edges interp generators ⊆ fans interp generators := by
  obtain ⟨a, ha⟩ := hgen
  exact fun _ hz => ⟨a, ha, _, hz, 1, hone _ _⟩

theorem fans_subset_stage_two : fans interp generators ⊆ stage interp generators 2 := by
  rintro _ ⟨a, ha, z, hz, t, rfl⟩
  exact Or.inr ⟨a, Or.inl ha, z, hz, t, rfl⟩

/-- If the endpoint maps at this fraction are open, an interior endpoint
would make the interpolated point interior as well. -/
theorem frontier_endpoints_of_isOpenMap [TopologicalSpace X] {Q : Set X}
    (hQ : IsClosed Q) (hconv : SegmentClosed interp Q) {a b : X} {t : I}
    (ha : a ∈ Q) (hb : b ∈ Q)
    (hleft : IsOpenMap (fun x => interp x b t)) (hright : IsOpenMap (fun y => interp a y t))
    (hx : interp a b t ∈ frontier Q) : a ∈ frontier Q ∧ b ∈ frontier Q := by
  have hnot : interp a b t ∉ interior Q := hx.2
  rw [frontier, hQ.closure_eq]
  refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
  · intro hain
    apply hnot
    have hsub : (fun x => interp x b t) '' interior Q ⊆ Q := by
      rintro _ ⟨x, hx, rfl⟩
      exact hconv x (interior_subset hx) b hb t
    exact interior_maximal hsub (hleft _ isOpen_interior) ⟨a, hain, rfl⟩
  · intro hbin
    apply hnot
    have hsub : (fun y => interp a y t) '' interior Q ⊆ Q := by
      rintro _ ⟨y, hy, rfl⟩
      exact hconv a ha y (interior_subset hy) t
    exact interior_maximal hsub (hright _ isOpen_interior) ⟨b, hbin, rfl⟩

/-- Open boundary chords must inherit the boundary at their endpoints.
The edge and fan join rules then determine the attained boundary in
every finite interpolation stage. -/
theorem attained_boundary_eq_fans {boundary : Set X}
    (hgen : generators.Nonempty)
    (hzero : ∀ a b, interp a b 0 = a)
    (hone : ∀ a b, interp a b 1 = b)
    (hdiag : ∀ a t, interp a a t = a)
    (endpoints : ∀ a ∈ hull interp generators, ∀ b ∈ hull interp generators,
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → a ≠ b →
        interp a b t ∈ boundary → a ∈ boundary ∧ b ∈ boundary)
    (edgeJoin : ∀ a ∈ edges interp generators, ∀ b ∈ edges interp generators,
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → a ≠ b →
        interp a b t ∈ boundary → interp a b t ∈ fans interp generators)
    (fanJoin : ∀ a ∈ fans interp generators, ∀ b ∈ fans interp generators,
      a ∈ boundary → b ∈ boundary →
      (a ∉ edges interp generators ∨ b ∉ edges interp generators) →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → a ≠ b →
        interp a b t ∈ boundary → interp a b t ∈ fans interp generators) :
    hull interp generators ∩ boundary = fans interp generators ∩ boundary := by
  have hedges := edges_subset_fans interp generators hgen hone
  have hstage (n : ℕ) : stage interp generators n ∩ boundary ⊆ fans interp generators := by
    induction n with
    | zero =>
      exact fun _ hx => hedges (Or.inl hx.1)
    | succ n ih =>
      intro x hx
      by_cases hold : x ∈ stage interp generators n
      · exact ih ⟨hold, hx.2⟩
      obtain ⟨a, ha, b, hb, t, hlt, hgt, rfl⟩ :=
        openChord_of_mem_succ interp generators hzero hone hx.1 hold
      have hne : a ≠ b := by
        rintro rfl
        exact hold ((hdiag a t).symm ▸ ha)
      obtain ⟨haB, hbB⟩ := endpoints a (mem_iUnion.mpr ⟨n, ha⟩)
        b (mem_iUnion.mpr ⟨n, hb⟩) t hlt hgt hne hx.2
      by_cases he : a ∈ edges interp generators ∧ b ∈ edges interp generators
      · exact edgeJoin a he.1 b he.2 t hlt hgt hne hx.2
      · exact fanJoin a (ih ⟨ha, haB⟩) b (ih ⟨hb, hbB⟩) haB hbB
          (not_and_or.mp he) t hlt hgt hne hx.2
  apply Subset.antisymm
  · rintro x ⟨hx, hb⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨hstage n ⟨hn, hb⟩, hb⟩
  · exact fun _ hx => ⟨mem_iUnion.mpr ⟨2, fans_subset_stage_two interp generators hx.1⟩, hx.2⟩

theorem stage_two_boundary_eq_fans {boundary : Set X}
    (h : hull interp generators ∩ boundary = fans interp generators ∩ boundary) :
    stage interp generators 2 ∩ boundary = fans interp generators ∩ boundary := by
  apply Subset.antisymm
  · rw [← h]
    exact fun _ hx => ⟨mem_iUnion.mpr ⟨2, hx.1⟩, hx.2⟩
  · exact fun _ hx => ⟨fans_subset_stage_two interp generators hx.1, hx.2⟩

#print axioms frontier_endpoints_of_isOpenMap
#print axioms attained_boundary_eq_fans
#print axioms stage_two_boundary_eq_fans

end KKM.ComplexHullBoundary
