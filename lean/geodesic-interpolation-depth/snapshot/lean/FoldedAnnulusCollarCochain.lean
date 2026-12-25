import FoldedAnnulusFrontierNormalization

/-! # A normalized cochain closed on the two coordinate collars -/

open CategoryTheory KKM.CellularComparison KKM.RelativeSingular
open scoped Simplicial

namespace KKM.FoldedAnnulus

noncomputable section

private abbrev DiskObj := TopCat.of Disk
private abbrev Frontier := TopCat.of (targetBoundary (Fin 2))
private abbrev Product := TopCat.of (productDisk (Fin 2))

private def radius (x : Disk) : ℝ := max (1 / 2) ‖(x : ℂ)‖

private theorem radius_pos (x : Disk) : 0 < radius x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem scaled_norm (x : Disk) :
    ‖(radius x)⁻¹ • (x : ℂ)‖ = ‖(x : ℂ)‖ / radius x := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos x).le), div_eq_mul_inv, mul_comm]

/-- Radially move the open outer half of the disk onto its circle. -/
def diskCollarCollapse : DiskObj ⟶ DiskObj := by
  refine TopCat.ofHom ⟨fun x => ⟨(radius x)⁻¹ • (x : ℂ), ?_⟩, ?_⟩
  · rw [scaled_norm, div_le_iff₀ (radius_pos x), one_mul]
    exact le_max_right _ _
  · apply Continuous.subtype_mk
    have hc : Continuous radius := continuous_const.max continuous_subtype_val.norm
    exact (hc.inv₀ fun x => (radius_pos x).ne').smul continuous_subtype_val

private theorem collapse_on_boundary (x : diskBoundary) :
    diskCollarCollapse x.val = x.val := by
  apply Subtype.ext
  change (radius x.val)⁻¹ • (x.val : ℂ) = (x.val : ℂ)
  have hx : ‖(x.val : ℂ)‖ = 1 := x.property
  rw [radius, hx, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), inv_one, one_smul]

theorem collapse_to_boundary (x : Disk) (hx : (1 / 2 : ℝ) < ‖(x : ℂ)‖) :
    diskCollarCollapse x ∈ diskBoundary := by
  change ‖(radius x)⁻¹ • (x : ℂ)‖ = 1
  rw [scaled_norm, radius, max_eq_right hx.le, div_self (ne_of_gt (by linarith))]

def collarWinding : Cochains DiskObj 1 :=
  pull diskCollarCollapse 1 diskWindingExtension

theorem collarWinding_boundary :
    pull (inclusion DiskObj diskBoundary) 1 collarWinding = diskFrontierWindingCocycle := by
  have h : inclusion DiskObj diskBoundary ≫ diskCollarCollapse =
      inclusion DiskObj diskBoundary := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact collapse_on_boundary
  unfold collarWinding
  rw [← pull_comp, h, diskWindingExtension, pull_extendByZero]

theorem collarWinding_constant (x : Disk) :
    eval (simplexChain (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex DiskObj 1))
      collarWinding = 0 := by
  rw [collarWinding, eval_pull, push_simplexChain]
  exact diskWindingExtension_constant (diskCollarCollapse x)

/-- The normalized Alexander–Whitney cochain built from the collar pullback. -/
def diskSquareCollarCochain : Cochains Frontier 3 :=
  diskSquareFrontierCochain collarWinding

theorem eval_diskSquareCollarCochain :
    eval (diskProductFrontierChain 2) diskSquareCollarCochain = 1 :=
  eval_diskSquareFrontierCochain collarWinding collarWinding_boundary collarWinding_constant

def frontierCoordinate (i : Fin 2) : Frontier ⟶ DiskObj :=
  inclusion Product (targetBoundary (Fin 2)) ≫ diskProductCoordinate 2 i

/-- Coordinate collars on the geometric frontier. -/
def diskSquareCollar (i : Fin 2) : Set Frontier :=
  {x | (1 / 2 : ℝ) < ‖(frontierCoordinate i x : ℂ)‖}

theorem isOpen_diskSquareCollar (i : Fin 2) : IsOpen (diskSquareCollar i) :=
  isOpen_lt continuous_const
    (continuous_subtype_val.comp (TopCat.Hom.hom (frontierCoordinate i)).continuous).norm

theorem diskSquareCollar_covers (x : Frontier) : ∃ i, x ∈ diskSquareCollar i := by
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)
  have hx : (x.val : ComplexProduct (Fin 2)) ∈
      frontier (coords.toHomeomorph ⁻¹' Metric.closedBall 0 1) := x.property
  rw [← coords.toHomeomorph.preimage_frontier, frontier_closedBall 0 one_ne_zero] at hx
  change coords x.val.val ∈ Metric.sphere 0 1 at hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  by_contra! h
  have hi : ∀ i, ‖coords x.val.val i‖ ≤ (1 / 2 : ℝ) :=
    fun i => le_of_not_gt (h i)
  have hle := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hi
  linarith

private def collapsedCoordinate (i : Fin 2) : TopCat.of (diskSquareCollar i) ⟶ TopCat.of diskBoundary :=
  TopCat.ofHom ⟨fun x => ⟨diskCollarCollapse (frontierCoordinate i x.val),
    collapse_to_boundary _ x.property⟩, by
      apply Continuous.subtype_mk
      exact (TopCat.Hom.hom diskCollarCollapse).continuous.comp
        ((TopCat.Hom.hom (frontierCoordinate i)).continuous.comp continuous_subtype_val)⟩

theorem d_diskWindingExtension_on_boundary :
    pull (inclusion DiskObj diskBoundary) 2 (d DiskObj 1 diskWindingExtension) = 0 := by
  rw [← d_pull, diskWindingExtension, pull_extendByZero, d_diskFrontierWinding]

private theorem d_collarWinding_on_coordinate (i : Fin 2) :
    pull (inclusion Frontier (diskSquareCollar i) ≫ frontierCoordinate i) 2
      (d DiskObj 1 collarWinding) = 0 := by
  have h : (inclusion Frontier (diskSquareCollar i) ≫ frontierCoordinate i) ≫ diskCollarCollapse =
      collapsedCoordinate i ≫ inclusion DiskObj diskBoundary := rfl
  rw [collarWinding, d_pull, ← pull_comp, h, pull_comp,
    d_diskWindingExtension_on_boundary, map_zero]

/-- The coboundary of the normalized cochain restricts to zero on each collar. -/
theorem diskSquareCollarCochain_closed_on_collar (i : Fin 2) :
    pull (inclusion Frontier (diskSquareCollar i)) 4 (d Frontier 3 diskSquareCollarCochain) = 0 := by
  rw [diskSquareCollarCochain, diskSquareFrontierCochain, d_pull,
    d_frontBack_one_two, d_d, frontBack_zero_right, sub_zero, ← pull_comp,
    pull_frontBack (p := 2) (q := 2)]
  simp only [Category.assoc]
  change frontBack (p := 2) (q := 2)
    (inclusion Frontier (diskSquareCollar i) ≫ frontierCoordinate 0)
    (inclusion Frontier (diskSquareCollar i) ≫ frontierCoordinate 1)
    (d DiskObj 1 collarWinding) (d DiskObj 1 collarWinding) = 0
  fin_cases i
  · let S := TopCat.of (diskSquareCollar 0)
    let inc := inclusion Frontier (diskSquareCollar 0)
    have h := frontBack_comp_left (p := 2) (q := 2) (𝟙 S) (inc ≫ frontierCoordinate 1)
      (inc ≫ frontierCoordinate 0) (d DiskObj 1 collarWinding) (d DiskObj 1 collarWinding)
    simpa only [S, inc, Category.id_comp, d_collarWinding_on_coordinate 0,
      frontBack_zero_left] using h
  · let S := TopCat.of (diskSquareCollar 1)
    let inc := inclusion Frontier (diskSquareCollar 1)
    have h := frontBack_comp_right (p := 2) (q := 2) (inc ≫ frontierCoordinate 0) (𝟙 S)
      (inc ≫ frontierCoordinate 1) (d DiskObj 1 collarWinding) (d DiskObj 1 collarWinding)
    simpa only [S, inc, Category.id_comp, d_collarWinding_on_coordinate 1,
      frontBack_zero_right] using h

#print axioms diskSquareCollarCochain_closed_on_collar

end

end KKM.FoldedAnnulus
