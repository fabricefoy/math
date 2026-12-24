import KKMSubhullSimplex

/-! Barycentric maps of finite simplex faces onto the corresponding convex hulls. -/

open Set
open scoped BigOperators
namespace KKM.Subhull

noncomputable section

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

def barycentric (v : ι → V) (p : stdSimplex ℝ ι) : V :=
  ∑ i, p.1 i • v i

theorem barycentric_injective (v : ι → V) (hv : AffineIndependent ℝ v) :
    Function.Injective (barycentric v) := by
  intro p q h
  apply Subtype.ext
  exact funext fun i => hv.eq_of_sum_eq_sum (p.2.2.trans q.2.2.symm) h i (Finset.mem_univ _)

theorem continuous_barycentric [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] (v : ι → V) : Continuous (barycentric v) :=
  continuous_finset_sum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem barycentric_face (v : ι → V) (A : Finset ι) :
    barycentric v '' Face A = convexHull ℝ (v '' (A : Set ι)) := by
  classical
  have hR : Set.range (fun i : A => v i) = v '' (A : Set ι) := by
    ext x
    simp
  rw [← hR, convexHull_range_eq_exists_affineCombination]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    let w (i : A) := p.1 i
    have hsum : ∑ i : A, w i = 1 := by
      change (∑ i : A, p.1 i) = 1
      rw [← p.2.2, Finset.sum_coe_sort]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp i hi)
    refine ⟨Finset.univ,w,fun i _ => p.2.1 i,hsum,?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    change (∑ i : A, p.1 i • v i) = ∑ i, p.1 i • v i
    exact (Finset.sum_coe_sort A (fun i => p.1 i • v i)).trans
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hp i hi,zero_smul]))
  · rintro ⟨B,w,hw,hB,hx⟩
    let emb : A ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
    let W (i : ι) : ℝ := if hi : i ∈ A then if ⟨i,hi⟩ ∈ B then w ⟨i,hi⟩ else 0 else 0
    have hzero (i : ι) (hi : i ∉ B.map emb) : W i = 0 := by
      by_cases hm : i ∈ A
      · have hn : (⟨i,hm⟩ : A) ∉ B := fun h => hi (Finset.mem_map.mpr ⟨_,h,rfl⟩)
        simp [W,hm,hn]
      · simp [W,hm]
    have hm (i : A) (hi : i ∈ B) : W (emb i) = w i := by simp [W,emb,i.2,hi]
    have hsum : ∑ i, W i = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (B.map emb)) (fun i _ => hzero i), Finset.sum_map]
      exact (Finset.sum_congr rfl hm).trans hB
    let p : stdSimplex ℝ ι := ⟨W,fun i => by
      by_cases hi : i ∈ B.map emb
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        rw [hm j hj]
        exact hw j hj
      · rw [hzero i hi],hsum⟩
    refine ⟨p,fun i hi => by simp [p,W,hi],?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hB] at hx
    unfold barycentric
    change (∑ i, W i • v i) = x
    rw [← Finset.sum_subset (Finset.subset_univ (B.map emb))
      (fun i _ hi => by rw [hzero i hi,zero_smul]),Finset.sum_map]
    exact (Finset.sum_congr rfl fun i hi => by rw [hm i hi]; rfl).trans hx

end
end KKM.Subhull
