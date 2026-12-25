import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ShrinkingLemma

/-! # KKM covers and universal maps into products of simplices -/

open Set
open scoped BigOperators

namespace KKM

noncomputable section

variable {ι : Type*} {L : ι → Type*} [∀ i, Fintype (L i)]
variable {X : Type*}

abbrev SimplexProduct (L : ι → Type*) [∀ i, Fintype (L i)] :=
  (i : ι) → stdSimplex ℝ (L i)

/-- The inverse image of the product of faces indexed by the projections of `A`.
Here `A` is an arbitrary finite subset of the product label set. -/
def rectangularHull (F : X → SimplexProduct L) (A : Finset (∀ i, L i)) : Set X :=
  {x | ∀ i j, (¬ ∃ l ∈ A, l i = j) → (F x i).1 j = 0}

def simplexFace {β : Type*} [Fintype β] (A : Set β) : Set (stdSimplex ℝ β) :=
  {p | ∀ j, j ∉ A → p.1 j = 0}

theorem rectangularHull_eq_preimage (F : X → SimplexProduct L) (A : Finset (∀ i, L i)) :
    rectangularHull F A =
      F ⁻¹' Set.pi Set.univ (fun i => simplexFace ((fun l => l i) '' (A : Set (∀ k, L k)))) := by
  ext x
  simp [rectangularHull, simplexFace, Set.mem_image]

def IsKKMCover (F : X → SimplexProduct L) (G : (∀ i, L i) → Set X) : Prop :=
  ∀ A : Finset (∀ i, L i), A.Nonempty →
    ∀ ⦃x⦄, x ∈ rectangularHull F A → ∃ l ∈ A, x ∈ G l

def HasKKMPrinciple (F : X → SimplexProduct L) (admissible : Set X → Prop) : Prop :=
  ∀ G : (∀ i, L i) → Set X, (∀ l, admissible (G l)) → IsKKMCover F G →
    ∃ x, ∀ l, x ∈ G l

def IsUniversal [TopologicalSpace X] (F : X → SimplexProduct L) : Prop :=
  ∀ h : X → SimplexProduct L, Continuous h → ∃ x, F x = h x

private theorem continuous_coord [TopologicalSpace X] {F : X → SimplexProduct L}
    (hF : Continuous F) (i : ι) (j : L i) : Continuous fun x => (F x i).1 j :=
  (continuous_apply j).comp (continuous_subtype_val.comp ((continuous_apply i).comp hF))

theorem isClosed_rectangularHull [TopologicalSpace X] {F : X → SimplexProduct L}
    (hF : Continuous F) (A : Finset (∀ i, L i)) : IsClosed (rectangularHull F A) := by
  have heq : rectangularHull F A =
      ⋂ i, ⋂ j, ⋂ (_ : ¬ ∃ l ∈ A, l i = j), {x | (F x i).1 j = 0} := by
    ext x
    simp [rectangularHull]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_eq (continuous_coord hF i j) continuous_const

/-- The coordinate marginal of a probability vector on the full product label set. -/
def marginal [Fintype ι] [DecidableEq ι] (w : stdSimplex ℝ (∀ i, L i)) (i : ι) :
    stdSimplex ℝ (L i) := by
  classical
  refine ⟨fun j => ∑ l ∈ Finset.univ.filter (fun l : ∀ i, L i => l i = j), w.1 l, ?_⟩
  refine ⟨fun j => Finset.sum_nonneg (fun l _ => w.2.1 l), ?_⟩
  exact (Finset.sum_fiberwise Finset.univ (fun l : ∀ i, L i => l i) w.1).trans w.2.2

/-- A positive marginal coordinate has a positive-weight label in its fiber. -/
theorem marginal_pos_iff [Fintype ι] [DecidableEq ι]
    (w : stdSimplex ℝ (∀ i, L i)) (i : ι) (j : L i) :
    0 < (marginal w i).1 j ↔ ∃ l : ∀ i, L i, l i = j ∧ 0 < w.1 l := by
  classical
  change 0 < ∑ l ∈ Finset.univ.filter (fun l : ∀ i, L i => l i = j), w.1 l ↔ _
  constructor
  · intro hp
    by_contra! hzero
    have hs : (∑ l ∈ Finset.univ.filter (fun l : ∀ i, L i => l i = j), w.1 l) = 0 :=
      Finset.sum_eq_zero fun l hl =>
        le_antisymm (hzero l (Finset.mem_filter.mp hl).2) (w.2.1 l)
    exact (ne_of_gt hp) hs
  · rintro ⟨l, hl, hp⟩
    exact Finset.sum_pos' (fun k _ => w.2.1 k)
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, hp⟩

private theorem exists_coord_gt {β : Type*} [Fintype β]
    (p q : stdSimplex ℝ β) (hne : p ≠ q) : ∃ j, q.1 j < p.1 j := by
  classical
  by_contra! hle
  apply hne
  apply Subtype.ext
  funext j
  apply le_antisymm (hle j)
  by_contra! hlt
  have hs := Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, hlt⟩
  rw [p.2.2, q.2.2] at hs
  exact (lt_irrefl (1 : ℝ)) hs

private theorem exists_coord_le {β : Type*} [Fintype β] [Nonempty β]
    (p q : stdSimplex ℝ β) : ∃ j, p.1 j ≤ q.1 j := by
  by_cases h : q = p
  · subst q
    exact ⟨Classical.choice inferInstance, le_rfl⟩
  · obtain ⟨j, hj⟩ := exists_coord_gt q p h
    exact ⟨j, hj.le⟩

theorem universal_of_openKKM [TopologicalSpace X] [∀ i, Nonempty (L i)]
    {F : X → SimplexProduct L} (hF : Continuous F) (hKKM : HasKKMPrinciple F IsOpen) :
    IsUniversal F := by
  classical
  intro h hh
  by_contra! hne
  let G (l : ∀ i, L i) : Set X := {x | ∃ i, (h x i).1 (l i) < (F x i).1 (l i)}
  have hOpen (l : ∀ i, L i) : IsOpen (G l) := by
    have heq : G l = ⋃ i, {x | (h x i).1 (l i) < (F x i).1 (l i)} := by
      ext x
      simp [G]
    rw [heq]
    exact isOpen_iUnion fun i =>
      isOpen_lt (continuous_coord hh i (l i)) (continuous_coord hF i (l i))
  have hCover : IsKKMCover F G := by
    intro A _ x hx
    have hn : ∃ i, F x i ≠ h x i := by
      by_contra! heq
      exact hne x (funext heq)
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := exists_coord_gt (F x i) (h x i) hi
    have hp : ∃ l ∈ A, l i = j := by
      by_contra hn
      rw [hx i j hn] at hj
      exact (not_lt_of_ge ((h x i).2.1 j)) hj
    obtain ⟨l, hl, hlj⟩ := hp
    exact ⟨l, hl, i, hlj ▸ hj⟩
  obtain ⟨x, hx⟩ := hKKM G hOpen hCover
  have hchoose : ∀ i, ∃ j, (F x i).1 j ≤ (h x i).1 j :=
    fun i => exists_coord_le (F x i) (h x i)
  choose l hl using hchoose
  obtain ⟨i, hi⟩ := hx l
  exact (not_lt_of_ge (hl i)) hi

theorem closedKKM_of_universal [MetricSpace X] [Fintype ι]
    {F : X → SimplexProduct L} (hF : IsUniversal F)
    (hSingleton : ∀ l, (rectangularHull F {l}).Nonempty) :
    HasKKMPrinciple F IsClosed := by
  classical
  intro G hClosed hCover
  by_contra! hNoPoint
  have hNonempty (l : ∀ i, L i) : (G l).Nonempty := by
    obtain ⟨x, hx⟩ := hSingleton l
    obtain ⟨label, hl, hg⟩ := hCover {l} (Finset.singleton_nonempty l) hx
    exact ⟨x, (Finset.mem_singleton.mp hl) ▸ hg⟩
  let z (l : ∀ i, L i) (x : X) := Metric.infDist x (G l)
  have hz₀ (l : ∀ i, L i) (x : X) : 0 ≤ z l x := Metric.infDist_nonneg
  have hz (l : ∀ i, L i) (x : X) : x ∉ G l ↔ 0 < z l x :=
    (hClosed l).not_mem_iff_infDist_pos (hNonempty l)
  let total (x : X) := ∑ l, z l x
  have ht (x : X) : 0 < total x := by
    obtain ⟨l, hl⟩ := hNoPoint x
    exact Finset.sum_pos' (fun k _ => hz₀ k x) ⟨l, Finset.mem_univ _, (hz l x).mp hl⟩
  let w (x : X) : stdSimplex ℝ (∀ i, L i) :=
    ⟨fun l => z l x / total x, fun l => div_nonneg (hz₀ l x) (ht x).le, by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (ne_of_gt (ht x))⟩
  let h (x : X) : SimplexProduct L := fun i => marginal (w x) i
  have hTotal : Continuous total :=
    continuous_finset_sum _ fun l _ => Metric.continuous_infDist_pt (G l)
  have hw (l : ∀ i, L i) : Continuous fun x => (w x).1 l :=
    (Metric.continuous_infDist_pt (G l)).div hTotal fun x => ne_of_gt (ht x)
  have hh : Continuous h := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact continuous_finset_sum _ fun l _ => hw l
  obtain ⟨x, heq⟩ := hF h hh
  -- Test the support itself, which can be strictly smaller than the product of its projections.
  let W : Finset (∀ i, L i) := Finset.univ.filter fun l => 0 < (w x).1 l
  have hW : W.Nonempty := by
    obtain ⟨l, hl⟩ := hNoPoint x
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_pos ((hz l x).mp hl) (ht x)⟩⟩
  have hHull : x ∈ rectangularHull F W := by
    intro i j hn
    have hzero : (h x i).1 j = 0 := by
      apply le_antisymm _ ((h x i).2.1 j)
      apply le_of_not_gt
      intro hp
      obtain ⟨l, hlj, hwpos⟩ := (marginal_pos_iff (w x) i j).mp hp
      exact hn ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩, hlj⟩
    rwa [heq]
  obtain ⟨l, hl, hmem⟩ := hCover W hW hHull
  have hwpos := (Finset.mem_filter.mp hl).2
  have hzpos : 0 < z l x := (div_pos_iff.mp hwpos).resolve_right
    (fun bad => (not_lt_of_ge (ht x).le) bad.2) |>.1
  exact (hz l x).mpr hzpos hmem

theorem openKKM_of_closedKKM [MetricSpace X] [CompactSpace X] [Fintype ι]
    {F : X → SimplexProduct L} (hF : Continuous F)
    (hKKM : HasKKMPrinciple F IsClosed) : HasKKMPrinciple F IsOpen := by
  classical
  intro G hOpen hCover
  let Test := {A : Finset (∀ i, L i) // A.Nonempty}
  have shrink (A : Test) : ∃ V : A.1 → Set X,
      rectangularHull F A.1 ⊆ ⋃ l, V l ∧ ∀ l, closure (V l) ⊆ G l := by
    have covers : rectangularHull F A.1 ⊆ ⋃ l : A.1, G l := by
      intro x hx
      obtain ⟨l, hl, hg⟩ := hCover A.1 A.2 hx
      exact mem_iUnion.mpr ⟨⟨l, hl⟩, hg⟩
    obtain ⟨V, hV, _, hSub, _⟩ :=
      exists_subset_iUnion_closure_subset_t2space (isClosed_rectangularHull hF A.1).isCompact
        (fun l : A.1 => hOpen l) (fun _ _ => Set.toFinite _) covers
    exact ⟨V, hV, hSub⟩
  choose V hV hSub using shrink
  let H (l : ∀ i, L i) : Set X :=
    ⋃ A : Test, ⋃ h : l ∈ A.1, closure (V A ⟨l, h⟩)
  have hClosed (l : ∀ i, L i) : IsClosed (H l) :=
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hHC : IsKKMCover F H := by
    intro A hA x hx
    let B : Test := ⟨A, hA⟩
    obtain ⟨l, hl⟩ := mem_iUnion.mp (hV B hx)
    exact ⟨l, l.2, mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨l.2, subset_closure hl⟩⟩⟩
  obtain ⟨x, hx⟩ := hKKM H hClosed hHC
  refine ⟨x, fun l => ?_⟩
  obtain ⟨A, hA⟩ := mem_iUnion.mp (hx l)
  obtain ⟨hl, h⟩ := mem_iUnion.mp hA
  exact hSub A ⟨l, hl⟩ h

/-- The three equivalent conditions, with every finite label subset tested. -/
theorem kkm_iff_universal [MetricSpace X] [CompactSpace X] [Fintype ι]
    [∀ i, Nonempty (L i)] {F : X → SimplexProduct L} (hF : Continuous F)
    (hSingleton : ∀ l, (rectangularHull F {l}).Nonempty) :
    (HasKKMPrinciple F IsClosed ↔ IsUniversal F) ∧
    (HasKKMPrinciple F IsOpen ↔ IsUniversal F) := by
  refine ⟨⟨fun h => universal_of_openKKM hF (openKKM_of_closedKKM hF h),
    fun h => closedKKM_of_universal h hSingleton⟩, ?_⟩
  exact ⟨universal_of_openKKM hF,
    fun h => openKKM_of_closedKKM hF (closedKKM_of_universal h hSingleton)⟩

/-- The simplex vertex at a label. -/
def simplexVertex {β : Type*} [Fintype β] (j : β) : stdSimplex ℝ β := by
  classical
  exact ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩

/-- The KKM–universality equivalence for a product of vertex-hitting maps. -/
theorem product_kkm_iff_universal [Fintype ι] [∀ i, Nonempty (L i)]
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (f : (i : ι) → Y i → stdSimplex ℝ (L i)) (hf : ∀ i, Continuous (f i))
    (hVertex : ∀ i j, ∃ y, f i y = simplexVertex j) :
    let F : (∀ i, Y i) → SimplexProduct L := fun x i => f i (x i)
    (HasKKMPrinciple F IsClosed ↔ IsUniversal F) ∧
    (HasKKMPrinciple F IsOpen ↔ IsUniversal F) := by
  classical
  dsimp only
  apply kkm_iff_universal (continuous_pi fun i => (hf i).comp (continuous_apply i))
  intro l
  have h : ∀ i, ∃ x, f i x = simplexVertex (l i) := fun i => hVertex i (l i)
  choose x hx using h
  refine ⟨x, ?_⟩
  intro i j hn
  have hne : j ≠ l i := fun he => hn ⟨l, Finset.mem_singleton_self l, he.symm⟩
  change (f i (x i)).1 j = 0
  rw [hx i]
  simp [simplexVertex, Pi.single_apply, hne]

/-- The two constant Boolean labels have full projections and omit a mixed label.
Their rectangular hull is the entire domain. -/
theorem exists_nonrectangular_full_hull (F : X → SimplexProduct (fun _ : Fin 2 => Bool)) :
    ∃ A : Finset (Fin 2 → Bool), A.Nonempty ∧
      (∃ l : Fin 2 → Bool, l ∉ A ∧ ∀ i, ∃ a ∈ A, a i = l i) ∧
      rectangularHull F A = Set.univ := by
  classical
  let low : Fin 2 → Bool := fun _ => false
  let high : Fin 2 → Bool := fun _ => true
  let mixed : Fin 2 → Bool := fun i => i.val == 1
  let A : Finset (Fin 2 → Bool) := {low, high}
  have hLow : low ∈ A := by simp [A]
  have hHigh : high ∈ A := by simp [A]
  have projects (i : Fin 2) (j : Bool) : ∃ a ∈ A, a i = j := by
    cases j
    · exact ⟨low, hLow, rfl⟩
    · exact ⟨high, hHigh, rfl⟩
  have hMixedLow : mixed ≠ low :=
    fun he => Bool.noConfusion (show true = false from congrFun he 1)
  have hMixedHigh : mixed ≠ high :=
    fun he => Bool.noConfusion (show false = true from congrFun he 0)
  refine ⟨A, ⟨low, hLow⟩, ⟨mixed, ?_, fun i => projects i (mixed i)⟩, ?_⟩
  · simp [A, hMixedLow, hMixedHigh]
  · apply eq_univ_of_forall
    intro x i j hmissing
    exact (hmissing (projects i j)).elim

#print axioms rectangularHull_eq_preimage
#print axioms marginal_pos_iff
#print axioms kkm_iff_universal
#print axioms product_kkm_iff_universal
#print axioms exists_nonrectangular_full_hull

end

end KKM
