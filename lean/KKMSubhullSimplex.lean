import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Order.Lattice

/-! Missing-point witnesses on an embedded finite simplex. -/

open Set Topology
open scoped BigOperators

namespace KKM.Subhull

noncomputable section

variable {E ι : Type*} [TopologicalSpace E] [Fintype ι]

def Face (A : Finset ι) : Set (stdSimplex ℝ ι) :=
  {x | ∀ i ∉ A, x.1 i = 0}

def Covers {D : Type*} (Γ : Finset D → Set E) (G : D → Set E) : Prop :=
  ∀ A : Finset D, A.Nonempty → ∀ ⦃x⦄, x ∈ Γ A → ∃ i ∈ A, x ∈ G i

def Principle {D : Type*} (Γ : Finset D → Set E) (admissible : Set E → Prop) : Prop :=
  ∀ G : D → Set E, (∀ i, admissible (G i)) → Covers Γ G →
    ∀ A : Finset D, A.Nonempty → ∃ x, ∀ i ∈ A, x ∈ G i

def saturation {D : Type*} (Γ : Finset D → Set E) (A : Finset D) : Set E :=
  {x | ∃ B ⊆ A, B.Nonempty ∧ x ∈ Γ B}

theorem covers_saturation_iff {D : Type*} (Γ : Finset D → Set E) (G : D → Set E) :
    Covers (saturation Γ) G ↔ Covers Γ G := by
  constructor
  · intro h A hA x hx
    exact h A hA ⟨A,Finset.Subset.rfl,hA,hx⟩
  · intro h A _ x hx
    obtain ⟨B,hB,hBne,hx⟩ := hx
    obtain ⟨i,hi,hg⟩ := h B hBne hx
    exact ⟨i,hB hi,hg⟩

private theorem compact_face (e : stdSimplex ℝ ι → E) (he : Continuous e) (A : Finset ι) :
    IsCompact (e '' Face A) := by
  have hc : Face A = ⋂ i, ⋂ _ : i ∉ A, {x : stdSimplex ℝ ι | x.1 i = 0} := by
    ext x
    simp [Face]
  rw [hc]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const).isCompact.image he

private theorem exists_coordinates [T35Space E] [Nonempty ι]
    (e : stdSimplex ℝ ι → E) (he : Continuous e) (hi : Function.Injective e) :
    ∃ coord : ι → C(E, ℝ), (∀ x, ∑ i, coord i x = 1) ∧ ∀ s i, coord i (e s) = s.1 i := by
  classical
  let j : ι := Classical.choice inferInstance
  let k : stdSimplex ℝ ι → StoneCech E := stoneCechUnit ∘ e
  have hk : IsClosedEmbedding k :=
    (continuous_stoneCechUnit.comp he).isClosedEmbedding
      (injective_stoneCechUnit_of_t35Space.comp hi)
  have h (i : ι) : ∃ f : C(StoneCech E, ℝ), f ∘ k = fun s : stdSimplex ℝ ι => s.1 i :=
    ContinuousMap.exists_extension' hk
      ⟨fun s => s.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  choose f hf using h
  let g (i : ι) : C(E, ℝ) := (f i).comp ⟨stoneCechUnit,continuous_stoneCechUnit⟩
  let coord (i : ι) : C(E, ℝ) := if i = j then
    ⟨fun x => 1-∑ l ∈ Finset.univ.erase j, g l x,
      continuous_const.sub (continuous_finset_sum _ fun l _ => (g l).continuous)⟩ else g i
  have hge (s : stdSimplex ℝ ι) (i : ι) : g i (e s) = s.1 i := congrFun (hf i) s
  have hsum_erase (x : E) : (∑ i ∈ Finset.univ.erase j, coord i x) = ∑ i ∈ Finset.univ.erase j, g i x := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [coord,(Finset.mem_erase.mp hi).1]
  refine ⟨coord,?_,?_⟩
  · intro x
    have hs := Finset.sum_erase_add Finset.univ (fun i => coord i x) (Finset.mem_univ j)
    rw [hsum_erase] at hs
    simpa [coord] using hs.symm
  · intro s i
    by_cases hij : i = j
    · subst i
      have hs := Finset.sum_erase_add Finset.univ (fun i => s.1 i) (Finset.mem_univ j)
      rw [s.2.2] at hs
      simp only [coord, if_pos rfl, ContinuousMap.coe_mk, hge]
      linarith only [hs]
    · simp [coord,hij,hge]

private theorem positive_on_face [DecidableEq ι] (s p : stdSimplex ℝ ι) (A : Finset ι)
    (hs : s ∈ Face A) (hp : ∀ i, 0 < p.1 i) (hne : s ≠ p) :
    ∃ i ∈ A, p.1 i < s.1 i := by
  by_contra! hn
  have hall (i : ι) : s.1 i ≤ p.1 i := by
    by_cases hi : i ∈ A
    · exact hn i hi
    · rw [hs i hi]
      exact (hp i).le
  apply hne
  apply Subtype.ext
  funext i
  apply le_antisymm (hall i)
  by_contra! hbad
  have ht := Finset.sum_lt_sum (fun j _ => hall j) ⟨i,Finset.mem_univ i,hbad⟩
  rw [s.2.2,p.2.2] at ht
  exact (lt_irrefl _ ht)

private theorem positive_margin [DecidableEq ι] (coord : ι → C(E,ℝ)) (p : ι → ℝ)
    (A : Finset ι) (hA : A.Nonempty) (K : Set E)
    (hk : IsCompact K) (hne : K.Nonempty)
    (hpos : ∀ x ∈ K, ∃ i ∈ A, p i < coord i x) :
    ∃ ε > 0, ∀ x ∈ K, ∃ i ∈ A, p i + ε ≤ coord i x := by
  let M (x : E) := A.sup' hA (fun i => coord i x-p i)
  have hc : Continuous M :=
    Continuous.finset_sup'_apply hA (f := fun i x => coord i x-p i) fun i _ =>
      (coord i).continuous.sub continuous_const
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne hc.continuousOn
  have h ε (hε : 0 < ε) (hle : ∀ y ∈ K, ε ≤ M y) :
      ∃ ε > 0, ∀ x ∈ K, ∃ i ∈ A, p i + ε ≤ coord i x := by
    refine ⟨ε,hε,fun y hy => ?_⟩
    obtain ⟨i,hi,hineq⟩ := (Finset.le_sup'_iff hA).mp (hle y hy)
    exact ⟨i,hi,by linarith only [hineq]⟩
  apply h (M x) _ (fun y hy => hmin hy)
  obtain ⟨i,hi,hix⟩ := hpos x hx
  exact (Finset.lt_sup'_iff hA).mpr ⟨i,hi,sub_pos.mpr hix⟩

/-- An omitted positive-coordinate point of an embedded simplex yields the
open KKM counterfamily. -/
theorem open_missing_point_with_coordinates [Nonempty ι]
    (e : stdSimplex ℝ ι → E) (coord : ι → C(E,ℝ))
    (hsum : ∀ x, ∑ i, coord i x = 1) (hcoord : ∀ p i, coord i (e p) = p.1 i)
    (Γ : Finset ι → Set E) (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hΓ : ∀ A : Finset ι, A.Nonempty → Γ A ⊆ e '' Face A)
    (hmiss : e p ∉ Γ Finset.univ) :
    (∀ i, IsOpen {x | p.1 i < coord i x}) ∧
      Covers Γ (fun i => {x | p.1 i < coord i x}) ∧
        (⋂ i, {x | p.1 i < coord i x}) = ∅ := by
  classical
  refine ⟨fun i => isOpen_lt continuous_const (coord i).continuous, ?_, ?_⟩
  · intro A hA x hx
    obtain ⟨s,hs,rfl⟩ := hΓ A hA hx
    have hne : s ≠ p := by
      intro h
      subst s
      by_cases hU : A = Finset.univ
      · exact hmiss (hU ▸ hx)
      · obtain ⟨i,hi⟩ : ∃ i, i ∉ A := by
          by_contra! h
          exact hU (Finset.eq_univ_of_forall h)
        exact (hp i).ne' (hs i hi)
    obtain ⟨i,hi,hh⟩ := positive_on_face s p A hs hp hne
    exact ⟨i,hi,by simpa [hcoord] using hh⟩
  · apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have hg (i : ι) : p.1 i < coord i x := mem_iInter.mp hx i
    have ht := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
      (fun i _ => hg i)
    rw [p.2.2,hsum x] at ht
    exact (lt_irrefl _ ht)

theorem open_missing_point [T35Space E] [Nonempty ι]
    (e : stdSimplex ℝ ι → E) (he : Continuous e) (hi : Function.Injective e)
    (Γ : Finset ι → Set E) (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hΓ : ∀ A : Finset ι, A.Nonempty → Γ A ⊆ e '' Face A)
    (hmiss : e p ∉ Γ Finset.univ) :
    ∃ G : ι → Set E, (∀ i, IsOpen (G i)) ∧ Covers Γ G ∧ (⋂ i, G i) = ∅ := by
  obtain ⟨coord,hsum,hcoord⟩ := exists_coordinates e he hi
  exact ⟨_,open_missing_point_with_coordinates e coord hsum hcoord Γ p hp hΓ hmiss⟩

/-- An omitted positive-coordinate point of the ambient closure of the full
subhull yields the closed KKM counterfamily. -/
theorem closed_missing_point_with_coordinates [T2Space E] [Nonempty ι]
    (e : stdSimplex ℝ ι → E) (he : Continuous e) (coord : ι → C(E,ℝ))
    (hsum : ∀ x, ∑ i, coord i x = 1) (hcoord : ∀ p i, coord i (e p) = p.1 i)
    (Γ : Finset ι → Set E) (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hΓ : ∀ A : Finset ι, A.Nonempty → Γ A ⊆ e '' Face A)
    (hne : ∀ A : Finset ι, A.Nonempty → (Γ A).Nonempty)
    (hmiss : e p ∉ closure (Γ Finset.univ)) :
    ∃ δ > 0, (∀ i, IsClosed {x | p.1 i + δ ≤ coord i x}) ∧
      Covers Γ (fun i => {x | p.1 i + δ ≤ coord i x}) ∧
        (⋂ i, {x | p.1 i + δ ≤ coord i x}) = ∅ := by
  classical
  let Test := {A : Finset ι // A.Nonempty}
  have hε (A : Test) : ∃ ε > 0, ∀ x ∈ closure (Γ A.1),
      ∃ i ∈ A.1, p.1 i + ε ≤ coord i x := by
    have hcomp := compact_face e he A.1
    have hsub : closure (Γ A.1) ⊆ e '' Face A.1 :=
      closure_minimal (hΓ A.1 A.2) hcomp.isClosed
    apply positive_margin coord p.1 A.1 A.2 (closure (Γ A.1))
      (hcomp.of_isClosed_subset isClosed_closure hsub) ((hne A.1 A.2).mono subset_closure)
    intro x hx
    obtain ⟨s,hs,rfl⟩ := hsub hx
    have hn : s ≠ p := by
      intro h
      subst s
      by_cases hU : A.1 = Finset.univ
      · exact hmiss (hU ▸ hx)
      · obtain ⟨i,hi⟩ : ∃ i, i ∉ A.1 := by
          by_contra! h
          exact hU (Finset.eq_univ_of_forall h)
        exact (hp i).ne' (hs i hi)
    obtain ⟨i,hi,hh⟩ := positive_on_face s p A.1 hs hp hn
    exact ⟨i,hi,by simpa [hcoord] using hh⟩
  choose ε hεpos hεcover using hε
  have hU : (Finset.univ : Finset Test).Nonempty :=
    ⟨⟨Finset.univ,Finset.univ_nonempty⟩,Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hU ε
  have hδ : 0 < δ := (Finset.lt_inf'_iff hU).mpr fun A _ => hεpos A
  refine ⟨δ,hδ,fun i => isClosed_le continuous_const (coord i).continuous,?_,?_⟩
  · intro A hA x hx
    let B : Test := ⟨A,hA⟩
    obtain ⟨i,hi,hg⟩ := hεcover B x (subset_closure hx)
    have hd : δ ≤ ε B := Finset.inf'_le _ (Finset.mem_univ B)
    exact ⟨i,hi,le_trans (add_le_add_left hd _) hg⟩
  · apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have ht := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
      (fun i _ => lt_of_lt_of_le (lt_add_of_pos_right (p.1 i) hδ) (mem_iInter.mp hx i))
    rw [p.2.2,hsum x] at ht
    exact (lt_irrefl _ ht)

theorem closed_missing_point [T35Space E] [Nonempty ι]
    (e : stdSimplex ℝ ι → E) (he : Continuous e) (hi : Function.Injective e)
    (Γ : Finset ι → Set E) (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hΓ : ∀ A : Finset ι, A.Nonempty → Γ A ⊆ e '' Face A)
    (hne : ∀ A : Finset ι, A.Nonempty → (Γ A).Nonempty)
    (hmiss : e p ∉ closure (Γ Finset.univ)) :
    ∃ G : ι → Set E, (∀ i, IsClosed (G i)) ∧ Covers Γ G ∧ (⋂ i, G i) = ∅ := by
  obtain ⟨coord,hsum,hcoord⟩ := exists_coordinates e he hi
  obtain ⟨δ,_,hw⟩ := closed_missing_point_with_coordinates e he coord hsum hcoord Γ p hp hΓ hne hmiss
  exact ⟨fun i => {x | p.1 i + δ ≤ coord i x},hw⟩

end

end KKM.Subhull
