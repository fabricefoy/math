import AffineSingularSimplices
import SingularShuffleProduct

/-! # Barycentric subdivision on integral singular chains -/

open CategoryTheory CategoryTheory.Preadditive KKM.RelativeSingular KKM.ShuffleWords KKM.FoldedAnnulus
open scoped Simplicial BigOperators

namespace KKM.CellularComparison

noncomputable section

set_option maxHeartbeats 1200000

private abbrev Δ (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌

private abbrev face {n : ℕ} (i : Fin (n+2)) : Δ n ⟶ Δ (n+1) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

private theorem face_eq_vertexMap {n : ℕ} (i : Fin (n+2)) : face i = vertexMap i.succAbove :=
  (vertexMap_face i).symm

/-- The standard simplex as its ordered vertex list. -/
def standardPoints (n : ℕ) : List ⦋n⦌.toTopObj :=
  (canonicalWord n).map standardVertex

@[simp] theorem standardPoints_length (n : ℕ) : (standardPoints n).length = n+1 := by
  simp [standardPoints, canonicalWord_length]

private theorem standardPoints_regular (n : ℕ) :
    wordVertex (standardPoints n) (standardPoints_length n) = standardVertex := by
  funext i
  have hh := canonicalWord_vertex n i
  unfold wordVertex at hh ⊢
  unfold standardPoints
  rw [List.getElem_map, hh]

private theorem standardPoints_erase {n : ℕ} (i : Fin (n+2)) :
    (standardPoints (n+1)).eraseIdx i.val = (standardPoints n).map (face i) := by
  simp only [standardPoints, List.eraseIdx_map, canonicalWord_erase, List.map_map]
  congr 1
  funext j
  change standardVertex (i.succAbove j) = face i (standardVertex j)
  rw [face_eq_vertexMap, ← affineSimplex_standard, affineSimplex_vertex]

/-- Realize a word of the specified length by its affine simplex, then map
it into the space via the original singular simplex. -/
def affineWordChain {X : TopCat.{0}} {m : ℕ} (σ : Simplex X m) (n : ℕ)
    (l : List ⦋m⦌.toTopObj) : Chain X n :=
  if h : l.length = n+1 then simplexChain (affineSimplex (wordVertex l h) ≫ σ) else 0

def realizeAffine {X : TopCat.{0}} {m : ℕ} (σ : Simplex X m) (n : ℕ) :
    Words ⦋m⦌.toTopObj →ₗ[ℤ] Chain X n :=
  Finsupp.lsum ℤ (fun l => LinearMap.toSpanSingleton ℤ _ (affineWordChain σ n l))

@[simp] theorem realizeAffine_basis {X : TopCat.{0}} {m : ℕ} (σ : Simplex X m) (n : ℕ)
    (l : List ⦋m⦌.toTopObj) :
    realizeAffine σ n (basis l) = affineWordChain σ n l := by simp [realizeAffine]

theorem realizeAffine_standard {X : TopCat.{0}} {n : ℕ} (σ : Simplex X n) :
    realizeAffine σ n (basis (standardPoints n)) = simplexChain σ := by
  rw [realizeAffine_basis, affineWordChain, dif_pos (standardPoints_length n),
    standardPoints_regular]
  have h : affineSimplex (fun i : Fin (n+1) => standardVertex i) = 𝟙 (Δ n) := by
    rw [affineSimplex_standard]
    exact vertexMap_id n
  rw [h, Category.id_comp]

private theorem affineFace {m n : ℕ} (l : List ⦋m⦌.toTopObj) (hl : l.length = n+2)
    (i : Fin (n+2)) :
    affineSimplex (wordVertex (l.eraseIdx i.val)
      (by rw [List.length_eraseIdx_of_lt (hl.symm ▸ i.isLt), hl]; rfl)) =
      face i ≫ affineSimplex (wordVertex l hl) := by
  have he : (l.eraseIdx i.val).length = n+1 := by
    rw [List.length_eraseIdx_of_lt (hl.symm ▸ i.isLt), hl]
    rfl
  have h : wordVertex (l.eraseIdx i.val) he = wordVertex l hl ∘ i.succAbove :=
    funext (wordVertex_erase l hl i)
  rw [h]
  rw [face_eq_vertexMap, ← affineSimplex_standard, affineSimplex_comp]
  simp only [affineSimplex_vertex, Function.comp_def]

theorem boundary_realizeAffine {X : TopCat.{0}} {m n : ℕ} (σ : Simplex X m)
    (c : Words ⦋m⦌.toTopObj) (hc : ∀ l ∈ c.support, l.length = n+2) :
    boundary (realizeAffine σ (n+1) c) = realizeAffine σ n (del c) := by
  change ((boundaryLinear X n).comp (realizeAffine σ (n+1))) c =
    ((realizeAffine σ n).comp del) c
  apply on_support_linear
  intro l hl
  have h := hc l hl
  simp only [LinearMap.comp_apply, realizeAffine_basis, affineWordChain, dif_pos h, del_basis]
  change boundary (simplexChain (affineSimplex (wordVertex l h) ≫ σ)) = _
  rw [boundary_simplexChain, faces_eq_sum_of_length l h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (l.eraseIdx i.val).length = n+1 := by
    rw [List.length_eraseIdx_of_lt (h.symm ▸ i.isLt), h]
    rfl
  rw [map_zsmul, realizeAffine_basis, affineWordChain, dif_pos he]
  rw [affineFace l h i, Category.assoc]
  rfl

theorem realizeAffine_push {X Y : TopCat.{0}} {m n : ℕ} (σ : Simplex X m)
    (f : X ⟶ Y) (c : Words ⦋m⦌.toTopObj) :
    push f (realizeAffine σ n c) = realizeAffine (σ ≫ f) n c := by
  have h : (pushLinear f n).comp (realizeAffine σ n) = realizeAffine (σ ≫ f) n := by
    apply on_basis_linear
    intro l
    simp only [LinearMap.comp_apply, realizeAffine_basis, affineWordChain]
    by_cases hl : l.length = n+1
    · simp only [dif_pos hl]
      change push f (simplexChain _) = simplexChain _
      rw [push_simplexChain, Category.assoc]
    · simp [dif_neg hl]
  exact LinearMap.congr_fun h c

private theorem realizeAffine_map {X : TopCat.{0}} {m k n : ℕ}
    (σ : Simplex X k) (w : Fin (m+1) → ⦋k⦌.toTopObj) (c : Words ⦋m⦌.toTopObj) :
    realizeAffine σ n (mapWord (affineSimplex w) c) = realizeAffine (affineSimplex w ≫ σ) n c := by
  have he : (realizeAffine σ n).comp (mapWord (affineSimplex w)) =
      realizeAffine (affineSimplex w ≫ σ) n := by
    apply on_basis_linear
    intro l
    change realizeAffine σ n (mapWord (affineSimplex w) (basis l)) =
      realizeAffine (affineSimplex w ≫ σ) n (basis l)
    rw [mapWord_basis, realizeAffine_basis, realizeAffine_basis]
    by_cases hl : l.length = n+1
    · have hm : (l.map (affineSimplex w)).length = n+1 := by simpa using hl
      rw [affineWordChain, dif_pos hm, affineWordChain, dif_pos hl, ← Category.assoc,
        affineSimplex_comp]
      have hv : wordVertex (l.map (affineSimplex w)) hm =
          fun i => affineSimplex w (wordVertex l hl i) := by
        funext i
        unfold wordVertex
        exact List.getElem_map (affineSimplex w)
      rw [hv]
    · have hm : ¬ (l.map (affineSimplex w)).length = n+1 := by simpa using hl
      rw [affineWordChain, dif_neg hm, affineWordChain, dif_neg hl]
  exact LinearMap.congr_fun he c

private theorem realizeAffine_face {X : TopCat.{0}} {m n : ℕ}
    (σ : Simplex X (m+1)) (i : Fin (m+2)) (c : Words ⦋m⦌.toTopObj) :
    realizeAffine σ n (mapWord (face i) c) = realizeAffine (face i ≫ σ) n c := by
  rw [face_eq_vertexMap, ← affineSimplex_standard]
  exact realizeAffine_map σ _ c

private theorem realize_subdivided_faces {X : TopCat.{0}} {n : ℕ} (σ : Simplex X (n+1)) :
    realizeAffine σ n (extend (subdivideWord vertexAverage n)
      (faces (standardPoints (n+1)))) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        realizeAffine (face i ≫ σ) n (subdivideWord vertexAverage n (standardPoints n)) := by
  rw [faces_eq_sum_of_length _ (standardPoints_length (n+1)), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_zsmul, extend_basis, standardPoints_erase]
  have h := map_subdivideWord (face i) vertexAverage vertexAverage
    (by rw [face_eq_vertexMap]; exact vertexMap_average _) n (standardPoints n)
    (standardPoints_length n)
  rw [← h, realizeAffine_face]

private theorem realize_homotopy_faces {X : TopCat.{0}} {n : ℕ} (σ : Simplex X (n+1)) :
    realizeAffine σ (n+1) (extend (subdivideHomotopyWord vertexAverage n)
      (faces (standardPoints (n+1)))) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        realizeAffine (face i ≫ σ) (n+1) (subdivideHomotopyWord vertexAverage n (standardPoints n)) := by
  rw [faces_eq_sum_of_length _ (standardPoints_length (n+1)), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_zsmul, extend_basis, standardPoints_erase]
  have h := map_subdivideHomotopyWord (face i) vertexAverage vertexAverage
    (by rw [face_eq_vertexMap]; exact vertexMap_average _) n (standardPoints n)
    (standardPoints_length n)
  rw [← h, realizeAffine_face]

/-- Barycentric subdivision of integral singular chains. -/
def singularSubdivision (X : TopCat.{0}) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X n :=
  extendChainLinear fun σ =>
    realizeAffine σ n (subdivideWord vertexAverage n (standardPoints n))

/-- Coning homotopy from the identity to subdivision on integral chains. -/
def singularSubdivisionHomotopy (X : TopCat.{0}) (n : ℕ) :
    Chain X n →ₗ[ℤ] Chain X (n+1) :=
  extendChainLinear fun σ =>
    realizeAffine σ (n+1) (subdivideHomotopyWord vertexAverage n (standardPoints n))

theorem boundary_singularSubdivision {X : TopCat.{0}} {n : ℕ} (c : Chain X (n+1)) :
    boundary (singularSubdivision X (n+1) c) = singularSubdivision X n (boundary c) := by
  have h : (boundaryLinear X n).comp (singularSubdivision X (n+1)) =
      (singularSubdivision X n).comp (boundaryLinear X n) := by
    apply chainLinear_ext
    intro σ
    change boundary (singularSubdivision X (n+1) (simplexChain σ)) =
      singularSubdivision X n (boundary (simplexChain σ))
    simp only [singularSubdivision, extendChainLinear_simplex]
    rw [boundary_realizeAffine σ _ (fun l hl =>
      support_subdivideWord_length vertexAverage (n+1) _ _ (standardPoints_length _) hl),
      del_subdivideWord _ _ _ (standardPoints_length _), realize_subdivided_faces,
      boundary_simplexChain, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, extendChainLinear_simplex]
    rfl
  exact LinearMap.congr_fun h c

theorem boundary_singularSubdivisionHomotopy {X : TopCat.{0}} {n : ℕ} (c : Chain X (n+1)) :
    boundary (singularSubdivisionHomotopy X (n+1) c) +
      singularSubdivisionHomotopy X n (boundary c) = singularSubdivision X (n+1) c - c := by
  have h : (boundaryLinear X (n+1)).comp (singularSubdivisionHomotopy X (n+1)) +
      (singularSubdivisionHomotopy X n).comp (boundaryLinear X n) =
      singularSubdivision X (n+1) - LinearMap.id := by
    apply chainLinear_ext
    intro σ
    change boundary (singularSubdivisionHomotopy X (n+1) (simplexChain σ)) +
      singularSubdivisionHomotopy X n (boundary (simplexChain σ)) =
        singularSubdivision X (n+1) (simplexChain σ) - simplexChain σ
    simp only [singularSubdivision, singularSubdivisionHomotopy, extendChainLinear_simplex]
    rw [boundary_realizeAffine σ _ (fun l hl =>
      support_subdivideHomotopyWord_length vertexAverage (n+1) _ _ (standardPoints_length _) hl),
      del_subdivideHomotopyWord _ _ _ (standardPoints_length _),
      map_sub, map_sub, realizeAffine_standard, realize_homotopy_faces, boundary_simplexChain, map_sum]
    have hf : (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        realizeAffine (face i ≫ σ) (n+1) (subdivideHomotopyWord vertexAverage n (standardPoints n))) =
        ∑ i : Fin (n+2), extendChainLinear
            (fun σ : Simplex X n =>
              realizeAffine σ (n+1) (subdivideHomotopyWord vertexAverage n (standardPoints n)))
          ((-1 : ℤ)^i.val • simplexChain (face i ≫ σ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, extendChainLinear_simplex]
    change _ - _ - _ + (∑ i : Fin (n+2), extendChainLinear _ (_ • simplexChain (face i ≫ σ))) = _
    rw [← hf, sub_add_cancel]
  exact LinearMap.congr_fun h c

private theorem standardPoints_map_affine {m n : ℕ} (l : List ⦋m⦌.toTopObj)
    (hl : l.length = n+1) :
    (standardPoints n).map (affineSimplex (wordVertex l hl)) = l := by
  apply List.ext_getElem
  · simp [standardPoints_length, hl]
  · intro i hi hi'
    let j : Fin (n+1) := ⟨i, by simpa using hi⟩
    rw [List.getElem_map]
    change affineSimplex (wordVertex l hl) (wordVertex (standardPoints n)
      (standardPoints_length n) j) = wordVertex l hl j
    rw [standardPoints_regular, affineSimplex_vertex]

/-- Realization commutes with subdivision of any affine chain of the
proper dimension. -/
theorem singularSubdivision_realizeAffine {X : TopCat.{0}} {m n : ℕ}
    (σ : Simplex X m) (c : Words ⦋m⦌.toTopObj) (hc : ∀ l ∈ c.support, l.length = n+1) :
    singularSubdivision X n (realizeAffine σ n c) =
      realizeAffine σ n (extend (subdivideWord vertexAverage n) c) := by
  change ((singularSubdivision X n).comp (realizeAffine σ n)) c =
    ((realizeAffine σ n).comp (extend (subdivideWord vertexAverage n))) c
  apply on_support_linear
  intro l hl
  have he := hc l hl
  simp only [LinearMap.comp_apply, realizeAffine_basis, affineWordChain, dif_pos he, extend_basis,
    singularSubdivision, extendChainLinear_simplex]
  rw [← realizeAffine_map]
  congr 1
  have h := map_subdivideWord (fun x : ⦋n⦌.toTopObj => affineSimplex (wordVertex l he) x)
    vertexAverage vertexAverage (affineSimplex_average (wordVertex l he)) n _
      (standardPoints_length n)
  exact h.trans (congrArg (subdivideWord vertexAverage n) (standardPoints_map_affine l he))

end

end KKM.CellularComparison
