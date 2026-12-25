import SingularShuffleProduct

/-! # The actual degree equation for one folded annulus -/

open CategoryTheory CategoryTheory.Preadditive Set
open KKM.RelativeSingular KKM.CellularComparison
open scoped Simplicial

namespace KKM.FoldedAnnulus

noncomputable section

private abbrev Interval := Set.Icc (0 : ℝ) 1
private abbrev DiskObj := TopCat.of Disk
private abbrev IntervalObj := TopCat.of Interval

private def segment : Simplex IntervalObj 1 :=
  TopCat.ofHom ⟨param, continuous_param⟩

private theorem boundary_segment :
    boundary (n := 0) (simplexChain segment) = pointChain (X := IntervalObj) (1 : Interval) - pointChain (X := IntervalObj) (0 : Interval) := by
  rw [boundary_simplexChain, Fin.sum_univ_two]
  have h0 : SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)) ≫ segment =
      (TopCat.ofHom ⟨fun _ => (1 : Interval), continuous_const⟩ : Simplex IntervalObj 0) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    let y : ⦋0⦌.toTopObj := x
    change (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 2)) y (1 : Fin 2) : ℝ) = 1
    rw [SimplexCategory.coe_toTopMap, Finset.sum_filter]
    change ((∑ a : Fin 1, if SimplexCategory.δ (0 : Fin 2) a = 1 then y a else 0) : ℝ) = 1
    rw [Fin.sum_univ_one]
    have hδ : SimplexCategory.δ (0 : Fin 2) (0 : Fin 1) = 1 := by decide
    have hx : y (0 : Fin 1) = 1 := by
      have hh := y.2
      change (∑ i : Fin 1, y i) = 1 at hh
      simpa only [Fin.sum_univ_one] using hh
    change ((if SimplexCategory.δ (0 : Fin 2) (0 : Fin 1) = 1 then y 0 else 0) : ℝ) = 1
    rw [hδ, if_pos rfl, hx]
    rfl
  have h1 : SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)) ≫ segment =
      (TopCat.ofHom ⟨fun _ => (0 : Interval), continuous_const⟩ : Simplex IntervalObj 0) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    let y : ⦋0⦌.toTopObj := x
    change (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 2)) y (1 : Fin 2) : ℝ) = 0
    rw [SimplexCategory.coe_toTopMap, Finset.sum_filter]
    change ((∑ a : Fin 1, if SimplexCategory.δ (1 : Fin 2) a = 1 then y a else 0) : ℝ) = 0
    rw [Fin.sum_univ_one]
    have hδ : SimplexCategory.δ (1 : Fin 2) (0 : Fin 1) = 0 := by decide
    change ((if SimplexCategory.δ (1 : Fin 2) (0 : Fin 1) = 1 then y 0 else 0) : ℝ) = 0
    rw [hδ, if_neg (by decide : (0 : Fin 2) ≠ 1)]
  change (-1 : ℤ) ^ (0 : ℕ) • simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)) ≫ segment) +
    (-1 : ℤ) ^ (1 : ℕ) • simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)) ≫ segment) = _
  rw [h0, h1]
  simp [pointChain, sub_eq_add_neg]

private def diskSweep : TopCat.of (Disk × Interval) ⟶ DiskObj := by
  have h (xt : Disk × Interval) : ‖(xt.2 : ℝ) • (xt.1 : ℂ)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg xt.2.2.1]
    exact mul_le_one₀ xt.2.2.2 (norm_nonneg _) xt.1.2
  have hc : Continuous (fun xt : Disk × Interval => (xt.2 : ℝ) • (xt.1 : ℂ)) :=
    (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  exact TopCat.ofHom ⟨fun xt => ⟨_, h xt⟩, hc.subtype_mk h⟩

private def forgetDisk : DiskObj ⟶ TopCat.of Unit :=
  TopCat.ofHom ⟨fun _ => (), continuous_const⟩

private def zeroDisk : TopCat.of Unit ⟶ DiskObj :=
  TopCat.ofHom ⟨fun _ => ⟨0, by simp⟩, continuous_const⟩

private theorem sweep_top : insertRight (X := DiskObj) (Y := IntervalObj) (1 : Interval) ≫ diskSweep = 𝟙 DiskObj := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact one_smul ℝ (x : ℂ)

private theorem sweep_bottom : insertRight (X := DiskObj) (Y := IntervalObj) (0 : Interval) ≫ diskSweep =
    forgetDisk ≫ zeroDisk := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact zero_smul ℝ (x : ℂ)

private theorem push_comp_chain {X Y Z : TopCat.{0}} {p : ℕ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (c : Chain X p) : push g (push f c) = push (f ≫ g) c := by
  simp [push, Category.assoc]

set_option maxHeartbeats 1700000 in
/-- Every singular two-cycle in the factor disk is the boundary of its radial prism. -/
theorem disk_two_cycle_bounds (c : Chain DiskObj 2) (hc : boundary (n := 1) c = 0) :
    ∃ w : Chain DiskObj 3, boundary (n := 2) w = c := by
  refine ⟨push diskSweep (cross (p := 2) (q := 1) c (simplexChain segment)), ?_⟩
  rw [boundary_push_chain, boundary_cross (p := 1) (q := 0), hc, cross_zero_left, regrade_rfl,
    zero_add, show (-1 : ℤ)^2 = 1 by decide, one_smul, boundary_segment]
  change push diskSweep (crossLinear (X := DiskObj) (Y := IntervalObj) (p := 2) (q := 0) c (pointChain (X := IntervalObj) (1 : Interval) - pointChain (X := IntervalObj) (0 : Interval))) = c
  rw [map_sub]
  change push diskSweep (cross (X := DiskObj) (Y := IntervalObj) (p := 2) (q := 0) c (pointChain (X := IntervalObj) (1 : Interval)) - cross (X := DiskObj) (Y := IntervalObj) (p := 2) (q := 0) c (pointChain (X := IntervalObj) (0 : Interval))) = c
  rw [push_sub_chain, cross_point_right, cross_point_right, push_comp_chain, push_comp_chain,
    sweep_top, sweep_bottom, ← push_comp_chain]
  have hz : push forgetDisk c = 0 :=
    unit_chain_two_eq_zero (by rw [boundary_push_chain, hc]; simp [push])
  rw [hz]
  simp [push]

set_option maxHeartbeats 1900000 in
/-- The reduced top chain maps to degree b modulo a disk boundary and a frontier chain. -/
theorem push_reducedFactor_top_degree (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ w : Chain DiskObj 3, ∃ e : Chain (TopCat.of diskBoundary) 2,
      push (diskMorphism a b) (reducedFactorTopChains a b ha).top =
        (b : ℤ) • diskTopChain + boundary (n := 2) w + push (inclusion DiskObj diskBoundary) e := by
  obtain ⟨u, hu⟩ := circleLoopChain_degree hb
  let e := push diskBoundaryCircle u
  have hinc : diskBoundaryCircle ≫ inclusion DiskObj diskBoundary = diskCircle := rfl
  let c := push (diskMorphism a b) (reducedFactorTopChains a b ha).top -
    (b : ℤ) • diskTopChain - push (inclusion DiskObj diskBoundary) e
  have hz : boundary (n := 1) c = 0 := by
    change boundary (n := 1) (push (diskMorphism a b) (reducedFactorTopChains a b ha).top -
      (b : ℤ) • diskTopChain - push (inclusion DiskObj diskBoundary) (push diskBoundaryCircle u)) = 0
    rw [boundary_sub_chain, boundary_sub_chain, boundary_push_reducedFactor_top,
      show boundary ((b : ℤ) • diskTopChain) = (b : ℤ) • boundary diskTopChain by simp [boundary, zsmul_comp],
      boundary_diskTopChain, push_comp_chain, hinc, hu, push_add_chain, push_zsmul_chain,
      ← boundary_push_chain]
    abel
  obtain ⟨w, hw⟩ := disk_two_cycle_bounds c hz
  refine ⟨w, e, ?_⟩
  rw [hw]
  dsimp only [c]
  abel

#print axioms disk_two_cycle_bounds
#print axioms push_reducedFactor_top_degree

end

end KKM.FoldedAnnulus
