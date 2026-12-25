import FoldedAnnulusCollarCochain
import SmallChainRetraction

/-! # The integral orientation cocycle on the actual two-disk frontier -/

open CategoryTheory KKM.RelativeSingular KKM.CellularComparison
open scoped Simplicial

namespace KKM.FoldedAnnulus

noncomputable section

set_option maxHeartbeats 1800000

private abbrev Frontier := TopCat.of (targetBoundary (Fin 2))
private abbrev Product := TopCat.of (productDisk (Fin 2))
private abbrev factors : Fin 2 → TopCat := fun _ => TopCat.of Disk
private abbrev boundaries : ∀ i, Set (factors i) := fun _ => diskBoundary

private def packFrontier : TopCat.of (coordinateFrontier factors boundaries) ⟶ Frontier :=
  TopCat.ofHom ⟨fun x => ⟨packDisks 2 x.val, packDisks_mem_frontier x.val x.property⟩,
    ((TopCat.Hom.hom (packDisks 2)).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem coordinate_packFrontier (i : Fin 2)
    (x : coordinateFrontier factors boundaries) :
    frontierCoordinate i (packFrontier x) = x.val i :=
  diskProductCoordinate_pack 2 x.val i

private theorem packed_head_mem_collar (x : diskBoundary × (Fin 1 → Disk)) :
    (packFrontier (headFrontier (X := factors) boundaries x)) ∈ diskSquareCollar 0 := by
  change (1 / 2 : ℝ) < ‖(frontierCoordinate 0 (packFrontier (headFrontier boundaries x)) : ℂ)‖
  rw [coordinate_packFrontier]
  change (1 / 2 : ℝ) < ‖(x.1.val : ℂ)‖
  rw [show ‖(x.1.val : ℂ)‖ = 1 from x.1.property]
  norm_num

private theorem packed_tail_mem_collar
    (x : Disk × coordinateFrontier (fun _ : Fin 1 => TopCat.of Disk) (fun _ => diskBoundary)) :
    (packFrontier (tailFrontier (X := factors) boundaries x)) ∈ diskSquareCollar 1 := by
  obtain ⟨i, hi⟩ := x.2.property
  have h0 : i = 0 := Subsingleton.elim _ _
  subst i
  change (1 / 2 : ℝ) < ‖(frontierCoordinate 1 (packFrontier (tailFrontier boundaries x)) : ℂ)‖
  rw [coordinate_packFrontier]
  change (1 / 2 : ℝ) < ‖(x.2.val 0 : ℂ)‖
  rw [show ‖(x.2.val 0 : ℂ)‖ = 1 from hi]
  norm_num

private theorem push_mem_smallChains {Y : TopCat.{0}} {n : ℕ} (f : Y ⟶ Frontier)
    (i : Fin 2) (hf : ∀ x, f x ∈ diskSquareCollar i) (c : Chain Y n) :
    push f c ∈ smallChains diskSquareCollar n := by
  let S := smallChains diskSquareCollar n
  have h : S.mkQ.comp (pushLinear f n) = 0 := by
    apply chainLinear_ext
    intro σ
    change S.mkQ (push f (simplexChain σ)) = 0
    rw [push_simplexChain]
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (simplexChain_mem_smallChains diskSquareCollar ⟨i, fun x => hf (σ x)⟩)
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h c)

/-- Each geometric summand of the oriented frontier lies in its own collar. -/
theorem diskProductFrontierChain_two_mem_small :
    diskProductFrontierChain 2 ∈ smallChains diskSquareCollar 3 := by
  let c := fun _ : Fin 2 => diskTopChain
  let e := fun _ : Fin 2 => push diskBoundaryCircle (circleLoopChain 1)
  change push packFrontier (productFrontierChains factors boundaries c e) ∈ _
  change push packFrontier
    (push (headFrontier boundaries) (cross (p := 1) (q := 2) (e 0)
      (productTwoChains (fun i : Fin 1 => factors i.succ) (fun i => c i.succ))) +
     push (tailFrontier boundaries) (cross (p := 2) (q := 1) (c 0)
      (productFrontierChains (fun i : Fin 1 => factors i.succ) (fun i => boundaries i.succ)
        (fun i => c i.succ) (fun i => e i.succ)))) ∈ _
  rw [push_add_chain]
  apply Submodule.add_mem
  · rw [show ∀ z : Chain _ 3, push packFrontier (push (headFrontier boundaries) z) =
        push (headFrontier boundaries ≫ packFrontier) z from fun _ => by simp [push, Category.assoc]]
    exact push_mem_smallChains _ 0 packed_head_mem_collar _
  · rw [show ∀ z : Chain _ 3, push packFrontier (push (tailFrontier boundaries) z) =
        push (tailFrontier boundaries ≫ packFrontier) z from fun _ => by simp [push, Category.assoc]]
    exact push_mem_smallChains _ 1 packed_tail_mem_collar _

private def evaluationMap {n : ℕ} (v : Cochains Frontier n) : Chain Frontier n →ₗ[ℤ] ℤ where
  toFun c := eval c v
  map_add' c e := eval_add_chain c e v
  map_smul' _ _ := eval_smul_chain _ _ _

private theorem collar_coboundary_zero_on_small (c : Chain Frontier 4)
    (hc : c ∈ smallChains diskSquareCollar 4) :
    eval c (d Frontier 3 diskSquareCollarCochain) = 0 := by
  let R := evaluationMap (d Frontier 3 diskSquareCollarCochain)
  have hle : smallChains diskSquareCollar 4 ≤ LinearMap.ker R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨i, hi⟩, rfl⟩
    let τ : Simplex (TopCat.of (diskSquareCollar i)) 4 :=
      TopCat.ofHom ⟨fun x => ⟨σ x, hi x⟩, (TopCat.Hom.hom σ).continuous.subtype_mk _⟩
    have he : τ ≫ inclusion Frontier (diskSquareCollar i) = σ := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      rfl
    change eval (simplexChain σ) (d Frontier 3 diskSquareCollarCochain) = 0
    rw [← he, ← push_simplexChain, ← eval_pull, diskSquareCollarCochain_closed_on_collar, map_zero]
  exact LinearMap.mem_ker.mp (hle hc)

private abbrev frontierRetraction (n : ℕ) : Chain Frontier n →ₗ[ℤ] Chain Frontier n :=
  smallChainRetraction diskSquareCollar isOpen_diskSquareCollar diskSquareCollar_covers n

/-- A normalized integral orientation cocycle on the geometric frontier of
the product of two disks. -/
def diskSquareOrientationCocycle : Cochains Frontier 3 :=
  cochainOfEvaluation ((evaluationMap diskSquareCollarCochain).comp (frontierRetraction 3))

theorem d_diskSquareOrientationCocycle : d Frontier 3 diskSquareOrientationCocycle = 0 := by
  apply cochain_ext
  intro σ
  rw [map_zero, eval_boundary, diskSquareOrientationCocycle, eval_cochainOfEvaluation]
  change eval (frontierRetraction 3 (boundary (simplexChain σ)))
    (diskSquareCollarCochain) = 0
  rw [← smallChainRetraction_comm diskSquareCollar isOpen_diskSquareCollar diskSquareCollar_covers,
    ← eval_boundary]
  exact collar_coboundary_zero_on_small _
    (smallChainRetraction_mem diskSquareCollar isOpen_diskSquareCollar diskSquareCollar_covers _)

theorem eval_diskSquareOrientationCocycle :
    eval (diskProductFrontierChain 2) diskSquareOrientationCocycle = 1 := by
  rw [diskSquareOrientationCocycle, eval_cochainOfEvaluation, LinearMap.comp_apply]
  change eval (frontierRetraction 3 (diskProductFrontierChain 2)) diskSquareCollarCochain = 1
  rw [smallChainRetraction_fixes diskSquareCollar isOpen_diskSquareCollar diskSquareCollar_covers _
    diskProductFrontierChain_two_mem_small, eval_diskSquareCollarCochain]

#print axioms d_diskSquareOrientationCocycle
#print axioms eval_diskSquareOrientationCocycle

end

end KKM.FoldedAnnulus
