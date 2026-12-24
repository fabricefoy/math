import KKMSubhullSimplex
import Mathlib.Topology.Category.TopCat.Basic

/-! Radial retraction of a punctured simplex onto its boundary. -/

open Set
open scoped BigOperators
namespace KKM.Subhull

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def simplexBoundary : Set (stdSimplex ℝ ι) := {x | ∃ i, x.1 i = 0}

def puncturedSimplex (p : stdSimplex ℝ ι) : Set (stdSimplex ℝ ι) := {p}ᶜ

private def smallestRatio (p x : stdSimplex ℝ ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x.1 i / p.1 i)

private theorem ratio_le (p x : stdSimplex ℝ ι) (i : ι) :
    smallestRatio p x ≤ x.1 i / p.1 i :=
  Finset.inf'_le _ (Finset.mem_univ _)

private theorem ratio_nonneg (p x : stdSimplex ℝ ι) : 0 ≤ smallestRatio p x :=
  (Finset.le_inf'_iff _ _).mpr fun i _ => div_nonneg (x.2.1 i) (p.2.1 i)

private theorem ratio_lt_one (p x : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (hx : x ≠ p) : smallestRatio p x < 1 := by
  by_contra! h
  have hle (i : ι) : p.1 i ≤ x.1 i := by
    have hh := (le_div_iff₀ (hp i)).mp (h.trans (ratio_le p x i))
    simpa only [one_mul] using hh
  apply hx
  apply Subtype.ext
  funext i
  apply le_antisymm _ (hle i)
  by_contra! hbad
  have ht := Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ _,hbad⟩
  rw [x.2.2,p.2.2] at ht
  exact (lt_irrefl _ ht)

private theorem exists_ratio_eq (p x : stdSimplex ℝ ι) :
    ∃ i, x.1 i / p.1 i = smallestRatio p x := by
  let f (i : ι) : ℝ := x.1 i / p.1 i
  obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff (H := Finset.univ_nonempty) (f := f)).mp
    (le_refl (smallestRatio p x))
  exact ⟨i,hi.antisymm (ratio_le p x i)⟩

/-- The normalized barycentric rays define a continuous boundary retraction. -/
def simplexRadial (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i) :
    C(puncturedSimplex p, simplexBoundary (ι := ι)) := by
  let f (x : puncturedSimplex p) (i : ι) : ℝ :=
    (x.1.1 i - smallestRatio p x.1 * p.1 i)/(1-smallestRatio p x.1)
  have hδ (x : puncturedSimplex p) : 0 < 1-smallestRatio p x.1 :=
    sub_pos.mpr (ratio_lt_one p x.1 hp x.2)
  have hnum (x : puncturedSimplex p) (i : ι) : smallestRatio p x.1 * p.1 i ≤ x.1.1 i :=
    (le_div_iff₀ (hp i)).mp (ratio_le p x.1 i)
  let y (x : puncturedSimplex p) : stdSimplex ℝ ι := ⟨f x,fun i =>
    div_nonneg (sub_nonneg.mpr (hnum x i)) (hδ x).le, by
      simp only [f,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
        x.1.2.2,p.2.2,mul_one]
      exact mul_inv_cancel₀ (hδ x).ne'⟩
  have hy (x : puncturedSimplex p) : y x ∈ simplexBoundary := by
    obtain ⟨i,hi⟩ := exists_ratio_eq p x.1
    have he := (div_eq_iff (hp i).ne').mp hi
    exact ⟨i,by change f x i = 0; simp [f,he]⟩
  have hx (i : ι) : Continuous (fun x : puncturedSimplex p => x.1.1 i) :=
    ((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val
  have hr : Continuous (fun x : puncturedSimplex p => smallestRatio p x.1) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty
      (f := fun i (x : puncturedSimplex p) => x.1.1 i / p.1 i)
      fun i _ => (hx i).div_const _
  have hf (i : ι) : Continuous (fun x => f x i) :=
    ((hx i).sub (hr.mul continuous_const)).div (continuous_const.sub hr) fun x => (hδ x).ne'
  exact ⟨fun x => ⟨y x,hy x⟩,(Continuous.subtype_mk (continuous_pi hf) _).subtype_mk _⟩

theorem simplexRadial_fixes_boundary (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (x : simplexBoundary (ι := ι)) :
    ∃ hx : x.1 ∈ puncturedSimplex p, simplexRadial p hp ⟨x.1,hx⟩ = x := by
  obtain ⟨i,hi⟩ := x.2
  have hne : x.1 ≠ p := fun h => (hp i).ne' (h ▸ hi)
  refine ⟨hne,?_⟩
  have hr : smallestRatio p x.1 = 0 := by
    apply (ratio_nonneg p x.1).antisymm'
    simpa only [hi,zero_div] using ratio_le p x.1 i
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change (x.1.1 i-smallestRatio p x.1*p.1 i)/(1-smallestRatio p x.1) = _
  simp [hr]

theorem radial_retraction_on (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (S : Set (stdSimplex ℝ ι)) (hb : simplexBoundary ⊆ S) (hs : S ⊆ puncturedSimplex p) :
    ∃ r : C(S, simplexBoundary (ι := ι)),
      Function.LeftInverse r (fun x : simplexBoundary (ι := ι) => (⟨x.1,hb x.2⟩ : S)) := by
  refine ⟨(simplexRadial p hp).comp ⟨fun x : S => ⟨x.1,hs x.2⟩,
    continuous_subtype_val.subtype_mk _⟩,?_⟩
  intro x
  obtain ⟨_,hx⟩ := simplexRadial_fixes_boundary p hp x
  exact hx

open CategoryTheory in
/-- Any covariant invariant sends the boundary inclusion to a split
monomorphism when the set contains the boundary and omits an interior point. -/
theorem radial_split_under_functor {C : Type*} [Category C] (F : TopCat ⥤ C)
    (p : stdSimplex ℝ ι) (hp : ∀ i, 0 < p.1 i)
    (S : Set (stdSimplex ℝ ι)) (hb : simplexBoundary ⊆ S) (hs : S ⊆ puncturedSimplex p) :
    ∃ i : TopCat.of (simplexBoundary (ι := ι)) ⟶ TopCat.of S,
      (∀ x, (i x).1 = x.1) ∧
      ∃ r : F.obj (TopCat.of S) ⟶ F.obj (TopCat.of (simplexBoundary (ι := ι))),
        F.map i ≫ r = 𝟙 _ := by
  let i : TopCat.of (simplexBoundary (ι := ι)) ⟶ TopCat.of S :=
    TopCat.ofHom ⟨fun x => ⟨x.1,hb x.2⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨r,hr⟩ := radial_retraction_on p hp S hb hs
  refine ⟨i,fun _ => rfl,F.map (TopCat.ofHom r),?_⟩
  have he : i ≫ TopCat.ofHom r = 𝟙 _ := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext hr
  rw [← F.map_comp, he, F.map_id]


end
end KKM.Subhull
