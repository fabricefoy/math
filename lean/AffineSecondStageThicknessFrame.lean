import AffineSecondStageThicknessBox
import CubicHullHeightLimit

noncomputable section
set_option maxHeartbeats 2000000
open Set
namespace KKM.AffineSecondStageThickness
open CubicHullHeightLimit QuarticFinslerThickness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Barycentric coordinates for any ordering of the three generators. -/
theorem exists_edge_projection (c : Coordinates E) (a b x y z : E)
    (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hxyz : ({x,y,z} : Set E) = {0,a,b}) :
    ∃ p : E →L[ℝ] Plane, p (x-z) = (1,0) ∧ p (y-z) = (0,1) := by
  have ha : a ≠ 0 := by intro h; rw [h, map_zero] at hxa; norm_num at hxa
  have hb : b ≠ 0 := by intro h; rw [h, map_zero] at hyb; norm_num at hyb
  have hab : a ≠ b := by intro h; rw [h, hxb] at hxa; norm_num at hxa
  have hx : x = 0 ∨ x = a ∨ x = b := by simpa [hxyz] using (show x ∈ ({x,y,z} : Set E) by simp)
  have hy : y = 0 ∨ y = a ∨ y = b := by simpa [hxyz] using (show y ∈ ({x,y,z} : Set E) by simp)
  have hz : z = 0 ∨ z = a ∨ z = b := by simpa [hxyz] using (show z ∈ ({x,y,z} : Set E) by simp)
  have h0 : (0 : E) = x ∨ 0 = y ∨ 0 = z := by
    have : (0 : E) ∈ ({x,y,z} : Set E) := by rw [hxyz]; simp
    simpa using this
  have ha' : a = x ∨ a = y ∨ a = z := by
    have : a ∈ ({x,y,z} : Set E) := by rw [hxyz]; simp
    simpa using this
  have hb' : b = x ∨ b = y ∨ b = z := by
    have : b ∈ ({x,y,z} : Set E) := by rw [hxyz]; simp
    simpa using this
  let A := c.x (x-z)
  let B := c.x (y-z)
  let C := c.y (x-z)
  let D := c.y (y-z)
  let Δ := A*D-B*C
  have hΔ : Δ ≠ 0 := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      simp_all [Δ,A,B,C,D, map_sub, Ne.symm ha, Ne.symm hb, Ne.symm hab]
  let p := (((D/Δ) • c.x - (B/Δ) • c.y).prod
    ((A/Δ) • c.y - (C/Δ) • c.x))
  refine ⟨p, ?_, ?_⟩
  · apply Prod.ext <;> dsimp [p] <;> field_simp [hΔ] <;>
      simp only [Δ,A,B,C,D,map_sub] <;> ring
  · apply Prod.ext <;> dsimp [p] <;> field_simp [hΔ] <;>
      simp only [Δ,A,B,C,D,map_sub] <;> ring

#print axioms exists_edge_projection
end KKM.AffineSecondStageThickness
