import KKMSubhullConvex
import KKMSubhullRestriction

/-! The square and the truncated interval hull give a compact KKM product counterexample. -/

open Set
open scoped BigOperators

namespace KKM.SquareInterval

open Subhull

noncomputable section

abbrev Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
abbrev J : Set ℝ := Icc (-2) 2
instance : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

def squareHull : Finset Q → Set Q := convexHullIn Q Subtype.val

def ordinaryIntervalHull : Finset J → Set J := convexHullIn J Subtype.val

/-- Interpolate at most two labels and keep larger label sets discrete. -/
def intervalHull (A : Finset J) : Set J :=
  if A.card ≤ 2 then ordinaryIntervalHull A else ↑A

private theorem mem_interval_hull_iff (A : Finset J) (hA : A.Nonempty) (z : J) :
    z ∈ ordinaryIntervalHull A ↔ A.min' hA ≤ z ∧ z ≤ A.max' hA := by
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo : lo ∈ A := Finset.min'_mem A hA
  have hhi : hi ∈ A := Finset.max'_mem A hA
  have he : convexHull ℝ (Subtype.val '' (A : Set J)) = Icc (lo : ℝ) (hi : ℝ) := by
    refine (convexHull_min ?_ (convex_Icc _ _)).antisymm ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨A.min'_le x hx,A.le_max' x hx⟩
    · rw [← segment_eq_Icc (show (lo : ℝ) ≤ (hi : ℝ) from A.min'_le hi hhi),
        ← convexHull_pair]
      apply convexHull_mono
      exact insert_subset (mem_image_of_mem _ hlo) (singleton_subset_iff.mpr (mem_image_of_mem _ hhi))
  change (z : ℝ) ∈ convexHull ℝ (Subtype.val '' (A : Set J)) ↔ _
  rw [he]
  rfl

theorem square_principles : Principle squareHull IsClosed ∧ Principle squareHull IsOpen := by
  apply ordinary_convex_principles
  apply convexHull_min
  · rintro _ ⟨x,rfl⟩
    exact x.2
  · exact (convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1).prod (convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1)

private theorem interval_pair_covers {G : J → Set J} (hg : Covers intervalHull G) :
    Covers ordinaryIntervalHull G := by
  classical
  intro A hA z hz
  let lo := A.min' hA
  let hi := A.max' hA
  let B : Finset J := {lo,hi}
  have hB : B.Nonempty := ⟨lo,by simp [B]⟩
  have hcard : B.card ≤ 2 := Finset.card_le_two
  have hb : (z : ℝ) ∈ convexHull ℝ ({(lo : ℝ), (hi : ℝ)} : Set ℝ) := by
    rw [convexHull_pair,segment_eq_Icc (show (lo : ℝ) ≤ (hi : ℝ) from
      A.min'_le hi (Finset.max'_mem A hA))]
    exact (mem_interval_hull_iff A hA z).mp hz
  have hzB : z ∈ intervalHull B := by
    rw [intervalHull,if_pos hcard]
    change (z : ℝ) ∈ convexHull ℝ (Subtype.val '' (B : Set J))
    simpa only [B,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton] using hb
  obtain ⟨x,hx,hG⟩ := hg B hB hzB
  refine ⟨x,?_,hG⟩
  rcases (Finset.mem_insert.mp hx) with h | h
  · exact h.symm ▸ Finset.min'_mem A hA
  · exact (Finset.mem_singleton.mp h).symm ▸ Finset.max'_mem A hA

theorem interval_principles : Principle intervalHull IsClosed ∧ Principle intervalHull IsOpen := by
  have hh : convexHull ℝ (range (Subtype.val : J → ℝ)) ⊆ J := by
    apply convexHull_min
    · rintro _ ⟨z,rfl⟩
      exact z.2
    · exact convex_Icc _ _
  obtain ⟨hc,ho⟩ := ordinary_convex_principles J Subtype.val hh
  exact ⟨fun G hG hg => hc G hG (interval_pair_covers hg),
    fun G hG hg => ho G hG (interval_pair_covers hg)⟩

theorem square_hulls_compact (A : Finset Q) : IsCompact (squareHull A) :=
  ((A.finite_toSet.image (Subtype.val : Q → ℝ × ℝ)).isClosed_convexHull.preimage
    continuous_subtype_val).isCompact

theorem interval_hulls_compact (A : Finset J) : IsCompact (intervalHull A) := by
  unfold intervalHull
  split
  · exact ((A.finite_toSet.image (Subtype.val : J → ℝ)).isClosed_convexHull.preimage
      continuous_subtype_val).isCompact
  · exact A.finite_toSet.isCompact

theorem intervalHull_not_monotone : ¬ Monotone intervalHull := by
  classical
  let a : J := ⟨-1,by constructor <;> norm_num⟩
  let b : J := ⟨1,by constructor <;> norm_num⟩
  let c : J := ⟨2,by constructor <;> norm_num⟩
  let p : J := ⟨0,by constructor <;> norm_num⟩
  have hab : a ≠ b := fun h => by have h' := congrArg Subtype.val h; norm_num [a,b] at h'
  have hca : c ≠ a := fun h => by have h' := congrArg Subtype.val h; norm_num [a,c] at h'
  have hcb : c ≠ b := fun h => by have h' := congrArg Subtype.val h; norm_num [b,c] at h'
  have hpa : p ≠ a := fun h => by have h' := congrArg Subtype.val h; norm_num [a,p] at h'
  have hpb : p ≠ b := fun h => by have h' := congrArg Subtype.val h; norm_num [b,p] at h'
  have hpc : p ≠ c := fun h => by have h' := congrArg Subtype.val h; norm_num [c,p] at h'
  let A : Finset J := {a,b}
  have hA : A.card = 2 := Finset.card_pair hab
  have hC : (insert c A).card = 3 := by
    rw [Finset.card_insert_of_not_mem (by simp [A,hca,hcb]),hA]
  have hp : p ∈ intervalHull A := by
    rw [intervalHull,if_pos hA.le]
    change (p : ℝ) ∈ convexHull ℝ (Subtype.val '' (↑A : Set J))
    rw [show Subtype.val '' (↑A : Set J) = ({-1,1} : Set ℝ) by
      simp only [A,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
      rfl]
    rw [convexHull_pair,segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num [p]
  intro hm
  have hx := hm (Finset.subset_insert c A) hp
  rw [intervalHull,if_neg (by omega)] at hx
  exact (by simpa [A,hpa,hpb,hpc] using hx : False)

/-- The two-coordinate rectangular hull with both factors fully labelled. -/
def productHull (A : Finset (Q × J)) : Set (Q × J) := by
  classical
  exact squareHull (A.image Prod.fst) ×ˢ intervalHull (A.image Prod.snd)

end
end KKM.SquareInterval
