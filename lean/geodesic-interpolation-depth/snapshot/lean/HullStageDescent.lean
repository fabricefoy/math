import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Sqrt
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.UnitInterval

/-!
Finite interpolation stages in the proof of the local three-point hull theorem.
The interpolator represents the unique short geodesic segment in the chosen
neighborhood. Continuation with a parallel support is an input to the descent.
-/

open Set
open scoped unitInterval

namespace KKM.HullStageDescent

variable {X : Type*} (interp : X → X → I → X) (generators : Set X)

/-- Stage zero consists of the generators. A successor stage also joins all pairs
of points in the preceding stage. -/
def stage : ℕ → Set X
  | 0 => generators
  | n + 1 => stage n ∪
      {x | ∃ a ∈ stage n, ∃ b ∈ stage n, ∃ t : I, interp a b t = x}

/-- The ordinary hull is the union of finite interpolation stages. -/
def hull : Set X := ⋃ n, stage interp generators n

theorem stage_mono : Monotone (stage interp generators) :=
  monotone_nat_of_le_succ (fun _ _ h => Or.inl h)

/-- A set contains the entire segment between each pair of its points. -/
def SegmentClosed (s : Set X) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ t : I, interp a b t ∈ s

theorem hull_segmentClosed : SegmentClosed interp (hull interp generators) := by
  intro a ha b hb t
  obtain ⟨m, hm⟩ := mem_iUnion.mp ha
  obtain ⟨n, hn⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨max m n + 1, Or.inr
    ⟨a, stage_mono interp generators (le_max_left m n) hm,
     b, stage_mono interp generators (le_max_right m n) hn, t, rfl⟩⟩

theorem hull_minimal {s : Set X} (hgen : generators ⊆ s) (hs : SegmentClosed interp s) :
    hull interp generators ⊆ s := by
  have hstage : ∀ n, stage interp generators n ⊆ s := by
    intro n
    induction n with
    | zero => exact hgen
    | succ n ih =>
      intro x hx
      rcases hx with hx | ⟨a, ha, b, hb, t, rfl⟩
      · exact ih hx
      · exact hs a (ih ha) b (ih hb) t
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact hstage n hn

/-- An inclusion identifying intrinsic and ambient segments identifies each
finite interpolation stage. The intrinsic interpolator takes values in the patch. -/
theorem image_stage_of_interpolation {Y : Type*} (f : X → Y)
    (ambient : Y → Y → I → Y)
    (h : ∀ a b t, f (interp a b t) = ambient (f a) (f b) t) (n : ℕ) :
    f '' stage interp generators n = stage ambient (f '' generators) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with hx | ⟨a, ha, b, hb, t, rfl⟩
      · exact Or.inl (ih ▸ ⟨x, hx, rfl⟩)
      · exact Or.inr ⟨f a, ih ▸ ⟨a, ha, rfl⟩, f b, ih ▸ ⟨b, hb, rfl⟩, t, (h a b t).symm⟩
    · rintro (hy | ⟨a, ha, b, hb, t, rfl⟩)
      · obtain ⟨x, hx, rfl⟩ := ih.symm ▸ hy
        exact ⟨x, Or.inl hx, rfl⟩
      · obtain ⟨a', ha', rfl⟩ := ih.symm ▸ ha
        obtain ⟨b', hb', rfl⟩ := ih.symm ▸ hb
        exact ⟨interp a' b' t, Or.inr ⟨a', ha', b', hb', t, rfl⟩, h a' b' t⟩

/-- Under a segment-preserving inclusion, the image of the ordinary intrinsic
hull is the ordinary ambient hull. -/
theorem image_hull_of_interpolation {Y : Type*} (f : X → Y)
    (ambient : Y → Y → I → Y)
    (h : ∀ a b t, f (interp a b t) = ambient (f a) (f b) t) :
    f '' hull interp generators = hull ambient (f '' generators) := by
  simp only [hull, image_iUnion, image_stage_of_interpolation interp generators f ambient h]

/-- Compactness transfers along the embedding even when its range is open in
the relative topology of a larger submanifold. -/
theorem isCompact_hull_iff_of_interpolation {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (hf : Topology.IsEmbedding f)
    (ambient : Y → Y → I → Y)
    (h : ∀ a b t, f (interp a b t) = ambient (f a) (f b) t) :
    IsCompact (hull interp generators) ↔ IsCompact (hull ambient (f '' generators)) := by
  rw [hf.isInducing.isCompact_iff, image_hull_of_interpolation interp generators f ambient h]

/-- Equality of two successive stages makes the earlier stage the whole hull. -/
theorem hull_eq_stage_of_stable {n : ℕ}
    (h : stage interp generators (n + 1) = stage interp generators n) :
    hull interp generators = stage interp generators n := by
  refine Subset.antisymm (hull_minimal interp generators ?_ ?_) (subset_iUnion _ n)
  · exact stage_mono interp generators (Nat.zero_le n)
  · intro a ha b hb t
    rw [← h]
    exact Or.inr ⟨a, ha, b, hb, t, rfl⟩

/-- An interior point of an interpolation chord, with endpoints in a given set. -/
def OpenChord (s : Set X) (x : X) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ interp a b t = x

variable (interp_zero : ∀ a b, interp a b 0 = a)
variable (interp_one : ∀ a b, interp a b 1 = b)

include interp_zero interp_one in
/-- New points at a successor stage lie in the open portion of a chord from the
preceding stage. -/
theorem openChord_of_mem_succ {n : ℕ} {x : X}
    (hx : x ∈ stage interp generators (n + 1)) (hprev : x ∉ stage interp generators n) :
    OpenChord interp (stage interp generators n) x := by
  rcases hx with hx | ⟨a, ha, b, hb, t, ht⟩
  · exact (hprev hx).elim
  refine ⟨a, ha, b, hb, t, ?_, ?_, ht⟩
  · apply lt_of_le_of_ne t.property.1
    intro h
    have ht0 : t = 0 := Subtype.ext h.symm
    exact hprev ((by simpa [ht0, interp_zero] using ht : a = x) ▸ ha)
  · apply lt_of_le_of_ne t.property.2
    intro h
    have ht1 : t = 1 := Subtype.ext h
    exact hprev ((by simpa [ht1, interp_one] using ht : b = x) ▸ hb)

include interp_zero interp_one in
/-- The least-stage argument also identifies a chord in the ordinary hull. -/
theorem openChord_of_mem_hull {x : X} (hx : x ∈ hull interp generators)
    (hgen : x ∉ generators) : OpenChord interp (hull interp generators) x := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  induction n with
  | zero => exact (hgen hn).elim
  | succ n ih =>
    by_cases hp : x ∈ stage interp generators n
    · exact ih hp
    · obtain ⟨a, ha, b, hb, t, hlo, hhi, ht⟩ :=
        openChord_of_mem_succ interp generators interp_zero interp_one hn hp
      exact ⟨a, mem_iUnion.mpr ⟨n, ha⟩, b, mem_iUnion.mpr ⟨n, hb⟩, t, hlo, hhi, ht⟩

section Descent

variable {Prefix : Type*} (tip : Prefix → X) (supported : Prefix → Prop)
variable (Advances : Prefix → Prefix → Prop)

/-- The geometric join step extends a supported prefix to one of the two
generating chord endpoints. -/
def CanContinue : Prop :=
  ∀ p, supported p → ∀ a ∈ hull interp generators, ∀ b ∈ hull interp generators,
    ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → interp a b t = tip p →
      ∃ p', Advances p p' ∧ supported p' ∧ (tip p' = a ∨ tip p' = b)

include interp_zero interp_one in
/-- Continuation across open generating chords must reach a generator in finitely
many steps. The induction uses the first interpolation stage of the current tip,
and advances furnished by the geometric continuation lemma. -/
theorem exists_terminal_prefix
    (extend : CanContinue interp generators tip supported Advances)
    {p : Prefix} (hp : supported p) (htip : tip p ∈ hull interp generators) :
    ∃ p', Relation.ReflTransGen Advances p p' ∧ supported p' ∧ tip p' ∈ generators := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp htip
  clear htip
  induction n generalizing p with
  | zero => exact ⟨p, Relation.ReflTransGen.refl, hp, hn⟩
  | succ n ih =>
    by_cases hold : tip p ∈ stage interp generators n
    · exact ih hp hold
    · obtain ⟨a, ha, b, hb, t, hlo, hhi, ht⟩ :=
        openChord_of_mem_succ interp generators interp_zero interp_one hn hold
      obtain ⟨p', hadvance, hp', htip'⟩ :=
        extend p hp a (mem_iUnion.mpr ⟨n, ha⟩) b (mem_iUnion.mpr ⟨n, hb⟩) t hlo hhi ht
      have hprev : tip p' ∈ stage interp generators n := by
        rcases htip' with h | h
        · simpa only [h] using ha
        · simpa only [h] using hb
      obtain ⟨p'', hmoves, hp'', hgen⟩ := ih hp' hprev
      exact ⟨p'', hmoves.head hadvance, hp'', hgen⟩

end Descent

section Topology

variable [TopologicalSpace X]

/-- Continuity of the interpolation in its endpoints preserves segment closure
when passing to the topological closure. -/
theorem closure_hull_segmentClosed
    (hcont : ∀ t : I, Continuous (fun ab : X × X => interp ab.1 ab.2 t)) :
    SegmentClosed interp (closure (hull interp generators)) := by
  intro a ha b hb t
  have hmaps : MapsTo (fun ab : X × X => interp ab.1 ab.2 t)
      (hull interp generators ×ˢ hull interp generators) (hull interp generators) := by
    intro ab hab
    exact hull_segmentClosed interp generators ab.1 hab.1 ab.2 hab.2 t
  have hab : (a, b) ∈ closure (hull interp generators ×ˢ hull interp generators) := by
    rw [closure_prod_eq]
    exact ⟨ha, hb⟩
  exact hmaps.closure (hcont t) hab

/-- A compact, closed, segment-closed trapping set supplies compact closure. -/
theorem isCompact_closure_hull {trap : Set X} (hgen : generators ⊆ trap)
    (htrap : SegmentClosed interp trap) (hclosed : IsClosed trap) (hcompact : IsCompact trap) :
    IsCompact (closure (hull interp generators)) :=
  hcompact.of_isClosed_subset isClosed_closure
    (closure_minimal (hull_minimal interp generators hgen htrap) hclosed)

include interp_zero interp_one in
/-- If a contact in the closure could be generated at a finite stage, its open
chord would supply a supported prefix. Continuation would then reach a generator,
contradicting the geometric terminal exclusion. -/
theorem not_isClosed_hull_of_descent {Prefix : Type*} {x : X}
    (tip : Prefix → X) (supported : Prefix → Prop) (Advances : Prefix → Prefix → Prop)
    (hx : x ∈ closure (hull interp generators)) (hgen : x ∉ generators)
    (start : OpenChord interp (hull interp generators) x →
      ∃ p, supported p ∧ tip p ∈ hull interp generators)
    (extend : CanContinue interp generators tip supported Advances)
    (exclude : ∀ p, supported p → tip p ∉ generators) :
    ¬ IsClosed (hull interp generators) := by
  intro hclosed
  have hxhull : x ∈ hull interp generators := hclosed.closure_eq ▸ hx
  obtain ⟨p, hp, htip⟩ :=
    start (openChord_of_mem_hull interp generators interp_zero interp_one hxhull hgen)
  obtain ⟨p', _, hp', htip'⟩ :=
    exists_terminal_prefix interp generators interp_zero interp_one tip supported Advances
      extend hp htip
  exact exclude p' hp' htip'

include interp_zero interp_one in
/-- A contact that excludes every open chord in the closed hull is outside the
ordinary hull, provided it lies away from the generators. -/
theorem not_mem_hull_of_no_openChord {x : X} (hgen : x ∉ generators)
    (hchord : ¬ OpenChord interp (closure (hull interp generators)) x) :
    x ∉ hull interp generators := by
  intro hx
  obtain ⟨a, ha, b, hb, t, hlo, hhi, ht⟩ :=
    openChord_of_mem_hull interp generators interp_zero interp_one hx hgen
  exact hchord ⟨a, subset_closure ha, b, subset_closure hb, t, hlo, hhi, ht⟩

end Topology

/-- A squared-distance function with a convex quadratic correction gives the
uniform length bound for any already-constructed prefix. -/
theorem prefix_length_le {f : ℝ → ℝ} {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hconv : ConvexOn ℝ (Icc 0 s) (fun t => f t - t ^ 2 / 2))
    (hstart : f 0 ≤ r ^ 2) (hend : f s ≤ r ^ 2) (hmiddle : 0 ≤ f (s / 2)) :
    s ≤ Real.sqrt 8 * r := by
  have hmid := hconv.2 (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_zero] at hmid
  rw [one_div_mul_eq_div] at hmid
  have hsq : s ^ 2 ≤ 8 * r ^ 2 := by nlinarith
  have hroot : 0 ≤ Real.sqrt 8 * r := mul_nonneg (Real.sqrt_nonneg _) hr
  rw [← Real.sq_sqrt (show 0 ≤ (8 : ℝ) by norm_num), ← mul_pow] at hsq
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hroot hsq

end KKM.HullStageDescent

#print axioms KKM.HullStageDescent.openChord_of_mem_succ
#print axioms KKM.HullStageDescent.exists_terminal_prefix
#print axioms KKM.HullStageDescent.closure_hull_segmentClosed
#print axioms KKM.HullStageDescent.isCompact_closure_hull
#print axioms KKM.HullStageDescent.isCompact_hull_iff_of_interpolation
#print axioms KKM.HullStageDescent.hull_eq_stage_of_stable
#print axioms KKM.HullStageDescent.not_isClosed_hull_of_descent
#print axioms KKM.HullStageDescent.not_mem_hull_of_no_openChord
#print axioms KKM.HullStageDescent.prefix_length_le
