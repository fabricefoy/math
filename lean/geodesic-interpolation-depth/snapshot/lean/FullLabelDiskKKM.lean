import FoldedAnnulus
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Order.Lattice

/-! # Full-label rectangular KKM principles for disk maps -/

open Set
open scoped BigOperators InnerProductSpace

namespace KKM.FullLabelDisk

noncomputable section

variable {ι : Type*} {X : ι → Type*}

abbrev Disk := FoldedAnnulus.Disk
abbrev Profile (X : ι → Type*) := (i : ι) → X i

/-- The rectangular product of inverse convex hulls. Tests can use any finite label
set, including a nonrectangular set. -/
def hull (f : ∀ i, X i → Disk) (A : Finset (Profile X)) : Set (Profile X) :=
  {x | ∀ i, (f i (x i) : ℂ) ∈ convexHull ℝ ((fun d : Profile X => (f i (d i) : ℂ)) '' (A : Set (Profile X)))}

def IsCover (f : ∀ i, X i → Disk) (G : Profile X → Set (Profile X)) : Prop :=
  ∀ A : Finset (Profile X), A.Nonempty →
    ∀ ⦃x⦄, x ∈ hull f A → ∃ d ∈ A, x ∈ G d

/-- Every finite test family has a common point. The label set is the entire profile space. -/
def HasPrinciple (f : ∀ i, X i → Disk) (admissible : Set (Profile X) → Prop) : Prop :=
  ∀ G : Profile X → Set (Profile X), (∀ d, admissible (G d)) → IsCover f G →
    ∀ A : Finset (Profile X), ∃ x, ∀ d ∈ A, x ∈ G d

def Universal [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → Disk) : Prop :=
  ∀ h : Profile X → (ι → Disk), Continuous h → ∃ x, ∀ i, f i (x i) = h x i

/-- Reindex the profiles and continuous competitors of a constant family
of disk maps along an equivalence of its index sets. -/
theorem universal_reindex_const {κ A : Type*} [TopologicalSpace A]
    (e : ι ≃ κ) {f : A → Disk} (hu : Universal (fun _ : κ => f)) :
    Universal (fun _ : ι => f) := by
  intro h hh
  let reindex (x : κ → A) : ι → A := fun i => x (e i)
  have hreindex : Continuous reindex := continuous_pi fun i => continuous_apply (e i)
  let competitor (x : κ → A) : κ → Disk := fun j => h (reindex x) (e.symm j)
  have hc : Continuous competitor :=
    continuous_pi fun j => (continuous_apply (e.symm j)).comp (hh.comp hreindex)
  obtain ⟨x, hx⟩ := hu competitor hc
  refine ⟨reindex x, fun i => ?_⟩
  simpa only [competitor, Equiv.symm_apply_apply] using hx (e i)

variable [Fintype ι] [∀ i, MetricSpace (X i)]

omit [Fintype ι] in
private theorem isClosed_hull {f : ∀ i, X i → Disk} (hf : ∀ i, Continuous (f i))
    (A : Finset (Profile X)) : IsClosed (hull f A) := by
  have heq : hull f A = ⋂ i, (fun x : Profile X => (f i (x i) : ℂ)) ⁻¹'
      convexHull ℝ ((fun d : Profile X => (f i (d i) : ℂ)) '' (A : Set (Profile X))) := by
    ext x
    simp [hull]
  rw [heq]
  exact isClosed_iInter fun i =>
    ((A.finite_toSet.image _).isClosed_convexHull).preimage
      (continuous_subtype_val.comp ((hf i).comp (continuous_apply i)))

theorem closed_of_universal {f : ∀ i, X i → Disk} (hf : Universal f) :
    HasPrinciple f IsClosed := by
  classical
  intro G hclosed hcover A
  by_contra! hfail
  have hG (d : Profile X) : (G d).Nonempty := by
    have hd : d ∈ hull f {d} := fun i =>
      subset_convexHull ℝ _ ⟨d, by simp, rfl⟩
    obtain ⟨l, hl, hm⟩ := hcover {d} (Finset.singleton_nonempty d) hd
    exact ⟨d, (Finset.mem_singleton.mp hl) ▸ hm⟩
  let gap (d x : Profile X) := Metric.infDist x (G d)
  have hgap (d x : Profile X) : x ∉ G d ↔ 0 < gap d x :=
    (hclosed d).not_mem_iff_infDist_pos (hG d)
  let total (x : Profile X) := ∑ d ∈ A, gap d x
  have htotal (x : Profile X) : 0 < total x := by
    obtain ⟨d, hd, hnot⟩ := hfail x
    exact Finset.sum_pos' (fun _ _ => Metric.infDist_nonneg)
      ⟨d, hd, (hgap d x).mp hnot⟩
  let weight (x d : Profile X) := gap d x / total x
  have hnonneg (x d : Profile X) : 0 ≤ weight x d :=
    div_nonneg Metric.infDist_nonneg (htotal x).le
  have hsum (x : Profile X) : ∑ d ∈ A, weight x d = 1 := by
    simp only [weight, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (htotal x).ne'
  let average (x : Profile X) (i : ι) : Disk :=
    ⟨∑ d ∈ A, weight x d • (f i (d i) : ℂ), by
      have hm := (convex_closedBall (0 : ℂ) 1).sum_mem
        (fun d _ => hnonneg x d) (hsum x)
        (fun d _ => Metric.mem_closedBall.mpr (by simpa using (f i (d i)).property))
      simpa only [Metric.mem_closedBall, dist_zero_right] using hm⟩
  have hcontinuous : Continuous average := by
    have ht : Continuous total :=
      continuous_finset_sum _ fun d _ => Metric.continuous_infDist_pt (G d)
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact continuous_finset_sum _ fun d _ =>
      ((Metric.continuous_infDist_pt (G d)).div ht (fun x => (htotal x).ne')).smul continuous_const
  obtain ⟨x, hx⟩ := hf average hcontinuous
  let W := A.filter (fun d => 0 < weight x d)
  have hW : W.Nonempty := by
    obtain ⟨d, hd, hm⟩ := hfail x
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, div_pos ((hgap d x).mp hm) (htotal x)⟩⟩
  have removeZeros {E : Type} [AddCommMonoid E] (g : Profile X → E)
      (hg : ∀ d, weight x d = 0 → g d = 0) :
      ∑ d ∈ W, g d = ∑ d ∈ A, g d := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    exact hg d (le_antisymm (le_of_not_gt fun hp => hnot (Finset.mem_filter.mpr ⟨hd, hp⟩))
      (hnonneg x d))
  have hHull : x ∈ hull f W := by
    intro i
    rw [hx i]
    change (∑ d ∈ A, weight x d • (f i (d i) : ℂ)) ∈ convexHull ℝ _
    rw [← removeZeros (fun d => weight x d • (f i (d i) : ℂ)) (by intro d hd; simp [hd])]
    exact (convex_convexHull ℝ _).sum_mem (fun d _ => hnonneg x d)
      ((removeZeros (weight x) (fun _ hd => hd)).trans (hsum x))
      (fun d hd => subset_convexHull ℝ _ ⟨d, hd, rfl⟩)
  obtain ⟨d, hd, hg⟩ := hcover W hW hHull
  have hp := (Finset.mem_filter.mp hd).2
  have hp' : 0 < gap d x := (div_pos_iff.mp hp).resolve_right
    (fun bad => (not_lt_of_ge (htotal x).le) bad.2) |>.1
  exact (hgap d x).mpr hp' hg

theorem open_of_closed [∀ i, CompactSpace (X i)] {f : ∀ i, X i → Disk}
    (hf : ∀ i, Continuous (f i)) (hc : HasPrinciple f IsClosed) :
    HasPrinciple f IsOpen := by
  classical
  intro G hopen hcover A
  let Test := {B : A.powerset // B.1.Nonempty}
  have shrink (B : Test) : ∃ V : B.1.1 → Set (Profile X),
      hull f B.1.1 ⊆ ⋃ d, V d ∧ ∀ d, closure (V d) ⊆ G d := by
    have hsub : hull f B.1.1 ⊆ ⋃ d : B.1.1, G d := by
      intro x hx
      obtain ⟨d, hd, hg⟩ := hcover B.1.1 B.2 hx
      exact mem_iUnion.mpr ⟨⟨d, hd⟩, hg⟩
    obtain ⟨V, hv, _, hclosure, _⟩ :=
      exists_subset_iUnion_closure_subset_t2space (isClosed_hull hf _).isCompact
        (fun d : B.1.1 => hopen d) (fun _ _ => Set.toFinite _) hsub
    exact ⟨V, hv, hclosure⟩
  choose V hV hclosure using shrink
  let closedCover (d : Profile X) :=
    if d ∈ A then ⋃ B : Test, ⋃ hd : d ∈ B.1.1, closure (V B ⟨d, hd⟩) else univ
  have hclosed (d : Profile X) : IsClosed (closedCover d) := by
    unfold closedCover
    split_ifs
    · exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
    · exact isClosed_univ
  have hcover' : IsCover f closedCover := by
    intro B hB x hx
    by_cases hBA : B ⊆ A
    · let T : Test := ⟨⟨B, Finset.mem_powerset.mpr hBA⟩, hB⟩
      obtain ⟨d, hd⟩ := mem_iUnion.mp (hV T hx)
      refine ⟨d, d.2, ?_⟩
      simp only [closedCover, if_pos (hBA d.2)]
      exact mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨d.2, subset_closure hd⟩⟩
    · obtain ⟨d, hd, hnot⟩ := Finset.not_subset.mp hBA
      exact ⟨d, hd, by simp [closedCover, hnot]⟩
  obtain ⟨x, hx⟩ := hc closedCover hclosed hcover' A
  refine ⟨x, fun d hd => ?_⟩
  have hm := hx d hd
  simp only [closedCover, if_pos hd] at hm
  obtain ⟨B, hB⟩ := mem_iUnion.mp hm
  obtain ⟨hdB, hv⟩ := mem_iUnion.mp hB
  exact hclosure B ⟨d, hdB⟩ hv

/-- A continuous coincidence-free competitor gives finite witnesses against both
principles. Compactness extracts a finite subfamily from the closed score cover. -/
theorem failure_of_avoider [Nonempty ι] [∀ i, CompactSpace (X i)]
    {f : ∀ i, X i → Disk} (hf : ∀ i, Continuous (f i))
    (hsurj : ∀ i, Function.Surjective (f i))
    {h : Profile X → (ι → Disk)} (hh : Continuous h)
    (havoid : ∀ x : Profile X, ∃ i, f i (x i) ≠ h x i) :
    (¬ HasPrinciple f IsClosed) ∧ (¬ HasPrinciple f IsOpen) := by
  classical
  let F (i : ι) (x : Profile X) : ℂ := f i (x i)
  let v (i : ι) (x : Profile X) : ℂ := (h x i : ℂ) - F i x
  let size (i : ι) (x : Profile X) : ℝ := ‖v i x‖ ^ 2
  let margin (x : Profile X) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun i => size i x)
  let score (l : Profile X) (i : ι) (x : Profile X) : ℝ :=
    size i x - ⟪v i x, F i l - F i x⟫_ℝ
  have hF (i : ι) : Continuous (F i) :=
    continuous_subtype_val.comp ((hf i).comp (continuous_apply i))
  have hv (i : ι) : Continuous (v i) :=
    (continuous_subtype_val.comp ((continuous_apply i).comp hh)).sub (hF i)
  have hsize (i : ι) : Continuous (size i) := (hv i).norm.pow 2
  have hmargin : Continuous margin :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => hsize i)
  have hscore (l : Profile X) (i : ι) : Continuous (score l i) :=
    (hsize i).sub ((hv i).inner (continuous_const.sub (hF i)))
  have hpositive (x : Profile X) : 0 < margin x := by
    obtain ⟨i, hi⟩ := havoid x
    have hne : v i x ≠ 0 := sub_ne_zero.mpr fun he => hi (Subtype.ext he.symm)
    have hpos : 0 < size i x := pow_pos (norm_pos_iff.mpr hne) _
    exact hpos.trans_le (Finset.le_sup' (fun j => size j x) (Finset.mem_univ i))
  let Gopen (l : Profile X) : Set (Profile X) := {x | ∃ i, margin x / 2 < score l i x}
  let Gclosed (l : Profile X) : Set (Profile X) := {x | ∃ i, margin x / 2 ≤ score l i x}
  have ho (l : Profile X) : IsOpen (Gopen l) := by
    have heq : Gopen l = ⋃ i, {x | margin x / 2 < score l i x} := by
      ext x
      simp [Gopen]
    rw [heq]
    exact isOpen_iUnion fun i => isOpen_lt (hmargin.div_const 2) (hscore l i)
  have hc (l : Profile X) : IsClosed (Gclosed l) := by
    have heq : Gclosed l = ⋃ i, {x | margin x / 2 ≤ score l i x} := by
      ext x
      simp [Gclosed]
    rw [heq]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (hmargin.div_const 2) (hscore l i)
  have hsubset (l : Profile X) : Gopen l ⊆ Gclosed l := by
    rintro x ⟨i, hi⟩
    exact ⟨i, hi.le⟩
  have hcover : IsCover f Gopen := by
    intro A _ x hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => size j x)
    have heq : margin x = size i x := hi
    have hle : ∃ l ∈ A, ⟪v i x, F i l - F i x⟫_ℝ ≤ 0 := by
      by_contra! hbad
      let L := innerSL ℝ (v i x)
      have hlinear : IsLinearMap ℝ L := L.toLinearMap.isLinear
      have hs : ((fun l : Profile X => (f i (l i) : ℂ)) '' (A : Set (Profile X))) ⊆
          {y | L (F i x) < L y} := by
        rintro _ ⟨l, hl, rfl⟩
        have hpos := hbad l hl
        change 0 < L (F i l - F i x) at hpos
        rw [map_sub, sub_pos] at hpos
        exact hpos
      have hmem := convexHull_min hs (convex_halfSpace_gt hlinear _) (hx i)
      exact (lt_irrefl (L (F i x))) hmem
    obtain ⟨l, hl, hle⟩ := hle
    refine ⟨l, hl, i, ?_⟩
    have hp := hpositive x
    change margin x / 2 < size i x - ⟪v i x, F i l - F i x⟫_ℝ
    linarith
  have noCommon (x : Profile X) : ¬ ∀ l, x ∈ Gclosed l := by
    intro hall
    choose l hl using fun i => hsurj i (h x i)
    obtain ⟨i, hi⟩ := hall l
    have hd : F i l - F i x = v i x := by
      change (f i (l i) : ℂ) - F i x = (h x i : ℂ) - F i x
      rw [hl i]
    change margin x / 2 ≤ ‖v i x‖ ^ 2 - ⟪v i x, F i l - F i x⟫_ℝ at hi
    rw [hd, real_inner_self_eq_norm_sq, sub_self] at hi
    linarith [hpositive x]
  have failsFIP : ¬ ∀ A : Finset (Profile X), ∃ x, ∀ l ∈ A, x ∈ Gclosed l := by
    intro hfip
    have hcommon :=
      (isCompact_univ : IsCompact (univ : Set (Profile X))).inter_iInter_nonempty Gclosed hc
        (fun A => by
          obtain ⟨x, hx⟩ := hfip A
          exact ⟨x, mem_univ x, by simpa only [mem_iInter] using hx⟩)
    obtain ⟨x, _, hx⟩ := hcommon
    exact noCommon x (mem_iInter.mp hx)
  refine ⟨fun principle => failsFIP (principle Gclosed hc ?_), fun principle => ?_⟩
  · intro A hA x hx
    obtain ⟨l, hl, hm⟩ := hcover A hA hx
    exact ⟨l, hl, hsubset l hm⟩
  · apply failsFIP
    intro A
    obtain ⟨x, hx⟩ := principle Gopen ho hcover A
    exact ⟨x, fun l hl => hsubset l (hx l hl)⟩

/-- For finitely many compact disk factors with all points as labels, each
rectangular KKM principle is equivalent to universality of the disk map. -/
theorem kkm_iff_universal [Nonempty ι] [∀ i, CompactSpace (X i)]
    {f : ∀ i, X i → Disk} (hf : ∀ i, Continuous (f i))
    (hsurj : ∀ i, Function.Surjective (f i)) :
    (HasPrinciple f IsClosed ↔ Universal f) ∧ (HasPrinciple f IsOpen ↔ Universal f) := by
  classical
  have fromKKM (hKKM : HasPrinciple f IsClosed ∨ HasPrinciple f IsOpen) :
      Universal f := by
    intro h hh
    by_contra! hfail
    obtain ⟨hc, ho⟩ := failure_of_avoider hf hsurj hh hfail
    exact hKKM.elim hc ho
  exact ⟨⟨fun h => fromKKM (Or.inl h), closed_of_universal⟩,
    ⟨fun h => fromKKM (Or.inr h), fun h => open_of_closed hf (closed_of_universal h)⟩⟩

end

end KKM.FullLabelDisk
