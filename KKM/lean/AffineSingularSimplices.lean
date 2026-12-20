import SingularShuffleBoundary
import AffineSubdivisionWords

/-! # Affine simplices in a standard simplex -/

open CategoryTheory KKM.ShuffleWords KKM.FoldedAnnulus
open scoped Simplicial BigOperators

namespace KKM.CellularComparison

noncomputable section

private abbrev Δ (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌

/-- The standard vertex with all weight at the given index. -/
def standardVertex {n : ℕ} (i : Fin (n+1)) : ⦋n⦌.toTopObj :=
  ⟨Pi.single i 1, (show ∑ j : Fin (n+1), Pi.single i (1 : NNReal) j = 1 by simp)⟩

/-- Map a simplex affinely to the given list of vertices in a standard simplex. -/
def affineSimplex {n m : ℕ} (v : Fin (n+1) → ⦋m⦌.toTopObj) : Δ n ⟶ Δ m := by
  let g (x : ⦋n⦌.toTopObj) : ⦋m⦌.toTopObj :=
    ⟨fun j => ∑ i, x i * v i j, by
      change (∑ j : Fin (m+1), ∑ i : Fin (n+1), x i * v i j) = 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, show ∀ i, (∑ j : Fin (m+1), v i j) = 1 from
        fun i => (v i).property, mul_one]
      exact x.property⟩
  refine TopCat.ofHom ⟨g, ?_⟩
  apply Continuous.subtype_mk
  exact continuous_pi fun j => continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

theorem affineSimplex_vertex {n m : ℕ} (v : Fin (n+1) → ⦋m⦌.toTopObj) (i : Fin (n+1)) :
    affineSimplex v (standardVertex i) = v i := by
  apply SimplexCategory.toTopObj.ext
  funext j
  change (∑ k : Fin (n+1), (standardVertex i).val k * v k j) = v i j
  simp [standardVertex, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

theorem affineSimplex_comp {n m k : ℕ} (v : Fin (n+1) → ⦋m⦌.toTopObj)
    (w : Fin (m+1) → ⦋k⦌.toTopObj) :
    affineSimplex v ≫ affineSimplex w = affineSimplex (fun i => affineSimplex w (v i)) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  let y : ⦋n⦌.toTopObj := x
  apply SimplexCategory.toTopObj.ext
  funext j
  change (∑ l : Fin (m+1), (∑ i : Fin (n+1), y i * v i l) * w l j) =
    ∑ i : Fin (n+1), y i * ∑ l : Fin (m+1), v i l * w l j
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem affineSimplex_standard {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) :
    affineSimplex (fun i => standardVertex (f i)) = vertexMap f := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  let y : ⦋n⦌.toTopObj := x
  apply SimplexCategory.toTopObj.ext
  funext j
  change (∑ i : Fin (n+1), y i * (standardVertex (f i)).val j) =
    ∑ i ∈ Finset.univ.filter (fun i => f i = j), y i
  simp [standardVertex, Pi.single_apply, mul_ite, Finset.sum_filter, eq_comm]

/-- The equal-weight point of a standard simplex. -/
def simplexCentre (n : ℕ) : ⦋n⦌.toTopObj :=
  ⟨fun _ => (n + 1 : NNReal)⁻¹, by
    change (∑ _ : Fin (n+1), (n + 1 : NNReal)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
    exact mul_inv_cancel₀ (by positivity)⟩

/-- The affine average of a nonempty vertex list. The default for the empty
list is unused by the subdivision. -/
def vertexAverage {m : ℕ} : List ⦋m⦌.toTopObj → ⦋m⦌.toTopObj
  | [] => standardVertex 0
  | a :: l => affineSimplex (wordVertex (a :: l) rfl) (simplexCentre l.length)

theorem vertexAverage_eq_affine {m n : ℕ} (l : List ⦋m⦌.toTopObj)
    (hl : l.length = n+1) :
    vertexAverage l = affineSimplex (wordVertex l hl) (simplexCentre n) := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    have h : l.length = n := Nat.succ.inj hl
    subst n
    rfl

theorem affineSimplex_average {m k : ℕ} (w : Fin (m+1) → ⦋k⦌.toTopObj)
    (l : List ⦋m⦌.toTopObj) (hl : l ≠ []) :
    affineSimplex w (vertexAverage l) = vertexAverage (l.map (affineSimplex w)) := by
  have h : l.length = (l.length-1)+1 := by
    have := List.length_pos_iff.mpr hl
    omega
  have hm : (l.map (affineSimplex w)).length = (l.length-1)+1 := by
    rw [List.length_map, h]
    omega
  rw [vertexAverage_eq_affine l h, vertexAverage_eq_affine _ hm]
  change (affineSimplex (wordVertex l h) ≫ affineSimplex w) (simplexCentre _) = _
  rw [affineSimplex_comp]
  congr 3
  funext i
  unfold wordVertex
  exact (List.getElem_map (f := affineSimplex w) (l := l)).symm

theorem vertexMap_average {m k : ℕ} (f : Fin (m+1) → Fin (k+1))
    (l : List ⦋m⦌.toTopObj) (hl : l ≠ []) :
    vertexMap f (vertexAverage l) = vertexAverage (l.map (vertexMap f)) := by
  rw [← affineSimplex_standard]
  exact affineSimplex_average _ l hl

end

end KKM.CellularComparison
