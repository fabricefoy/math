import CircleWindingCocycle
import FoldedAnnulusProductChains

/-! # The normalized front/back cochain on the two-disk frontier -/

open CategoryTheory KKM.CellularComparison KKM.RelativeSingular
open scoped Simplicial

namespace KKM.FoldedAnnulus

noncomputable section

set_option maxHeartbeats 1800000

private abbrev D := TopCat.of Disk
private abbrev P := TopCat.of (productDisk (Fin 2))
private abbrev B := TopCat.of (targetBoundary (Fin 2))

/-- Read a disk coordinate of the packed product. -/
def diskProductCoordinate (n : ℕ) (i : Fin n) :
    TopCat.of (productDisk (Fin n)) ⟶ D := by
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  refine TopCat.ofHom ⟨fun x => ⟨coords x.val i, ?_⟩, ?_⟩
  · have h : coords x.val ∈ Metric.closedBall 0 1 := x.property
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact (pi_norm_le_iff_of_nonneg zero_le_one).1 h i
  · exact ((continuous_apply i).comp (coords.continuous.comp continuous_subtype_val)).subtype_mk _

theorem diskProductCoordinate_pack (n : ℕ) (x : Fin n → Disk) (i : Fin n) :
    diskProductCoordinate n i (packDisks n x) = x i := by
  apply Subtype.ext
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  change coords (coords.symm (fun j => (x j : ℂ))) i = (x i : ℂ)
  rw [coords.apply_symm_apply]

private abbrev frontierInclusion : B ⟶ P :=
  inclusion P (targetBoundary (Fin 2))

/-- The restriction of the Alexander–Whitney product of a disk cochain with
its coboundary to the actual two-disk frontier. -/
def diskSquareFrontierCochain (v : Cochains D 1) : Cochains B 3 :=
  pull frontierInclusion 3
    (frontBack (diskProductCoordinate 2 0) (diskProductCoordinate 2 1) v (d D 1 v))

private def factors (n : ℕ) : Fin n → TopCat := fun _ => D

private abbrev EmptyTuple := TopCat.of (Fin 0 → Disk)

private def emptyTuple : EmptyTuple := fun i => Fin.elim0 i

private def singletonDisk : D ⟶ TopCat.of (Fin 1 → Disk) :=
  insertRight (Y := EmptyTuple) emptyTuple ≫ consProduct (factors 1)

private def packTwoDisks : TopCat.of (D × D) ⟶ P :=
  productMap (𝟙 D) singletonDisk ≫ consProduct (factors 2) ≫ packDisks 2

private theorem packTwo_fst : packTwoDisks ≫ diskProductCoordinate 2 0 = productFst D D := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change diskProductCoordinate 2 0 (packDisks 2 (Fin.cons x.1 (singletonDisk x.2))) = x.1
  rw [diskProductCoordinate_pack]
  rfl

private theorem packTwo_snd : packTwoDisks ≫ diskProductCoordinate 2 1 = productSnd D D := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change diskProductCoordinate 2 1 (packDisks 2 (Fin.cons x.1 (singletonDisk x.2))) = x.2
  rw [diskProductCoordinate_pack]
  rfl

private theorem push_comp_chain {X Y Z : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Chain X n) : push g (push f c) = push (f ≫ g) c := by
  simp [push, Category.assoc]

private theorem single_top :
    productTwoChains (factors 1) (fun _ => diskTopChain) = push singletonDisk diskTopChain := by
  change push (consProduct (factors 1)) (cross diskTopChain (pointChain (X := EmptyTuple) emptyTuple)) = _
  rw [cross_point_right, push_comp_chain]
  rfl

private theorem single_boundary (e : Chain D 1) :
    productBoundaryTerms (factors 1) (fun _ => diskTopChain) (fun _ => e) =
      push singletonDisk e := by
  change push (consProduct (factors 1)) (cross e (pointChain (X := EmptyTuple) emptyTuple)) = _
  rw [cross_point_right, push_comp_chain]
  rfl

private theorem push_pack_two {p q : ℕ} (c : Chain D p) (e : Chain D q) :
    push (packDisks 2) (push (consProduct (factors 2)) (cross c (push singletonDisk e))) =
      push packTwoDisks (cross c e) := by
  have h : push (𝟙 D) c = c := by simp [push]
  have hc : cross c (push singletonDisk e) =
      push (productMap (𝟙 D) singletonDisk) (cross c e) := by
    rw [cross_natural, h]
  rw [hc, push_comp_chain, push_comp_chain]
  simp only [packTwoDisks, Category.assoc]

private theorem push_diskSquareFrontier :
    push frontierInclusion (diskProductFrontierChain 2) =
      push packTwoDisks (cross (boundary diskTopChain) diskTopChain) +
      push packTwoDisks (cross diskTopChain (boundary diskTopChain)) := by
  rw [← boundary_diskProductTopChain 1, diskProductTopChain, boundary_push_chain,
    boundary_productTwoChains]
  change push (packDisks 2)
    (push (consProduct (factors 2)) (cross (boundary diskTopChain)
      (productTwoChains (factors 1) (fun _ => diskTopChain))) +
     push (consProduct (factors 2)) (cross diskTopChain
      (productBoundaryTerms (factors 1) (fun _ => diskTopChain)
        (fun _ => boundary diskTopChain)))) = _
  rw [single_top, single_boundary (boundary diskTopChain), push_add_chain,
    push_pack_two, push_pack_two]

private abbrev diskBoundaryInclusion : TopCat.of diskBoundary ⟶ D :=
  inclusion D diskBoundary

private abbrev boundaryLoop : Chain (TopCat.of diskBoundary) 1 :=
  push diskBoundaryCircle (circleLoopChain 1)

private theorem disk_boundary_eq : boundary diskTopChain = push diskBoundaryInclusion boundaryLoop := by
  rw [boundary_diskTopChain, push_comp_chain]
  rfl

private theorem eval_right_boundary_face (v : Cochains D 1)
    (hv : pull diskBoundaryInclusion 1 v = diskFrontierWindingCocycle) :
    eval (cross diskTopChain (boundary diskTopChain))
      (frontBack (p := 1) (q := 2) (productFst D D) (productSnd D D) v (d D 1 v)) = 0 := by
  have hz : pull diskBoundaryInclusion 2 (d D 1 v) = 0 := by
    rw [← d_pull, hv, d_diskFrontierWinding]
  have hc : cross diskTopChain (push diskBoundaryInclusion boundaryLoop) =
      push (productMap (𝟙 D) diskBoundaryInclusion) (cross diskTopChain boundaryLoop) := by
    rw [cross_natural, show push (𝟙 D) diskTopChain = diskTopChain by simp [push]]
  rw [disk_boundary_eq, hc, ← eval_pull, pull_frontBack (p := 1) (q := 2)]
  have leftProj : productMap (𝟙 D) diskBoundaryInclusion ≫ productFst D D =
      productFst D (TopCat.of diskBoundary) := rfl
  have rightProj : productMap (𝟙 D) diskBoundaryInclusion ≫ productSnd D D =
      productSnd D (TopCat.of diskBoundary) ≫ diskBoundaryInclusion := rfl
  rw [leftProj, rightProj, frontBack_comp_right, hz, frontBack_zero_right, map_zero]

/-- The actual oriented frontier chain has pairing \(+1\) with the
front/back product. Only the positive LRR term of the loop-times-disk
face contributes. -/
theorem eval_diskSquareFrontierCochain (v : Cochains D 1)
    (hv : pull diskBoundaryInclusion 1 v = diskFrontierWindingCocycle)
    (hconst : ∀ x : Disk, eval (simplexChain
      (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex D 1)) v = 0) :
    eval (diskProductFrontierChain 2) (diskSquareFrontierCochain v) = 1 := by
  have hloop : eval (boundary diskTopChain) v = 1 := by
    rw [disk_boundary_eq, ← eval_pull, hv, eval_diskFrontierWinding]
  rw [diskSquareFrontierCochain, eval_pull, push_diskSquareFrontier, eval_add_chain,
    ← eval_pull, ← eval_pull, pull_frontBack (p := 1) (q := 2), packTwo_fst, packTwo_snd,
    eval_cross_frontBack_one_two _ _ _ _ hconst, eval_boundary, hloop,
    eval_right_boundary_face v hv]
  norm_num

private def constantSimplex (X : TopCat.{0}) (n : ℕ) (x : X) : Simplex X n :=
  TopCat.ofHom ⟨fun _ => x, continuous_const⟩

private theorem winding_constant_edge (x : diskBoundary) :
    eval (simplexChain (constantSimplex (TopCat.of diskBoundary) 1 x)) diskFrontierWindingCocycle = 0 := by
  have hb : boundary (simplexChain (constantSimplex (TopCat.of diskBoundary) 2 x)) =
      simplexChain (constantSimplex (TopCat.of diskBoundary) 1 x) := by
    rw [boundary_simplexChain]
    have hf (i : Fin 3) : SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
        constantSimplex (TopCat.of diskBoundary) 2 x = constantSimplex (TopCat.of diskBoundary) 1 x := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro t
      rfl
    rw [Fin.sum_univ_three]
    change (-1 : ℤ)^0 • simplexChain
        (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 3)) ≫
          constantSimplex (TopCat.of diskBoundary) 2 x) +
      (-1 : ℤ)^1 • simplexChain
        (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 3)) ≫
          constantSimplex (TopCat.of diskBoundary) 2 x) +
      (-1 : ℤ)^2 • simplexChain
        (SimplexCategory.toTop.map (SimplexCategory.δ (2 : Fin 3)) ≫
          constantSimplex (TopCat.of diskBoundary) 2 x) = _
    rw [hf 0, hf 1, hf 2]
    simp
  rw [← hb, ← eval_boundary, d_diskFrontierWinding, map_zero]

/-- The integral winding cochain, extended from the circle by zero. -/
def diskWindingExtension : Cochains D 1 :=
  extendByZero (X := D) diskBoundary 1 diskFrontierWindingCocycle

theorem diskWindingExtension_constant (x : Disk) :
    eval (simplexChain (constantSimplex D 1 x)) diskWindingExtension = 0 := by
  by_cases hx : x ∈ diskBoundary
  · let y : diskBoundary := ⟨x, hx⟩
    have h : push diskBoundaryInclusion (simplexChain (constantSimplex (TopCat.of diskBoundary) 1 y)) =
        simplexChain (constantSimplex D 1 x) := by
      rw [push_simplexChain]
      rfl
    rw [← h, ← eval_pull, diskWindingExtension, diskBoundaryInclusion, pull_extendByZero]
    exact winding_constant_edge y
  · let t : ⦋1⦌.toTopObj := ⟨Pi.single (0 : Fin 2) 1, by
      change (∑ i : Fin 2, Pi.single (0 : Fin 2) (1 : NNReal) i) = 1
      simp⟩
    have hnot : ¬ ∃ σ : Simplex (TopCat.of diskBoundary) 1,
        σ ≫ inclusion D diskBoundary = constantSimplex D 1 x := by
      rintro ⟨σ, hσ⟩
      have h := congrArg (fun f : Simplex D 1 => f t) hσ
      change (σ t).val = x at h
      exact hx (h ▸ (σ t).property)
    have hz : simplexChain (constantSimplex D 1 x) ≫ diskWindingExtension = 0 :=
      extendByZero_off_subspace (X := D) diskBoundary 1 diskFrontierWindingCocycle
        (constantSimplex D 1 x) hnot
    change (simplexChain (constantSimplex D 1 x) ≫ diskWindingExtension).hom 1 = 0
    rw [hz]
    rfl

/-- The explicit degree-three singular cochain used to normalize the
oriented frontier of the two-disk product. -/
def diskSquareWindingCochain : Cochains B 3 :=
  diskSquareFrontierCochain diskWindingExtension

theorem eval_diskSquareWindingCochain :
    eval (diskProductFrontierChain 2) diskSquareWindingCochain = 1 :=
  eval_diskSquareFrontierCochain diskWindingExtension
    (pull_extendByZero (X := D) diskBoundary 1 diskFrontierWindingCocycle)
    diskWindingExtension_constant

#print axioms eval_diskSquareWindingCochain

end

end KKM.FoldedAnnulus
