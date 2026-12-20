import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecificLimits.Normed

/-! Projection identities for a polar cone transported along a chord whose
rank-one Jacobi axis varies. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace KKM.EinsteinPolarRepeated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection away from a unit axis. -/
def remove (a x : E) : E := x - ⟪a, x⟫_ℝ • a

theorem inner_remove_self {a : E} (ha : ⟪a, a⟫_ℝ = 1) (x : E) :
    ⟪a, remove a x⟫_ℝ = 0 := by
  simp [remove, inner_sub_right, real_inner_smul_right, ha]

theorem remove_eq_self {a x : E} (hx : ⟪a, x⟫_ℝ = 0) : remove a x = x := by
  simp [remove, hx]

/-- The product of the three projections, restricted to the first wall. -/
theorem sandwich {a b x : E} (hx : ⟪a, x⟫_ℝ = 0) :
    remove a (remove b (remove a x)) = remove (remove a b) x := by
  rw [remove_eq_self hx]
  have h : ⟪remove a b, x⟫_ℝ = ⟪b, x⟫_ℝ := by
    simp [remove, inner_sub_left, real_inner_smul_left, hx]
  rw [show remove (remove a b) x = x - ⟪b, x⟫_ℝ • remove a b by rw [remove, h]]
  simp only [remove, inner_sub_right, real_inner_smul_right, hx, zero_sub]
  module

/-- A closed invariant set contains the surviving component of a geometric
contraction along a fixed direction. -/
theorem mem_of_contraction {C : Set E} (hC : IsClosed C) {q : ℝ} (hq : |q| < 1)
    {z y : E} (hx : z + y ∈ C)
    (hstep : ∀ t : ℝ, z + t • y ∈ C → z + (q * t) • y ∈ C) :
    z ∈ C := by
  have hm (n : ℕ) : z + q ^ n • y ∈ C := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa only [pow_succ'] using hstep (q ^ n) ih
  have hlim : Tendsto (fun n : ℕ => z + q ^ n • y) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).smul
        (tendsto_const_nhds (x := y)))
  exact hC.mem_of_tendsto hlim (Eventually.of_forall hm)

/-- If two projections preserve the cone, the projection onto their common
wall also preserves the cone, starting with any vector on the first wall. -/
theorem intersection_projection_mem {C : Set E} (hC : IsClosed C)
    {a b x : E} (ha : ⟪a, a⟫_ℝ = 1)
    (hpa : MapsTo (remove a) C C) (hpb : MapsTo (remove b) C C)
    (hx : x ∈ C) (hax : ⟪a, x⟫_ℝ = 0)
    (hv : 0 < ⟪remove a b, remove a b⟫_ℝ)
    (hv' : ⟪remove a b, remove a b⟫_ℝ < 1) :
    x - (⟪remove a b, x⟫_ℝ / ⟪remove a b, remove a b⟫_ℝ) • remove a b ∈ C := by
  let v := remove a b
  let c := ⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ
  let z := x - c • v
  have hac : ⟪a, v⟫_ℝ = 0 := inner_remove_self ha b
  have haz : ⟪a, z⟫_ℝ = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hac, hax]
  have hvz : ⟪v, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, c]
    rw [div_mul_cancel₀ _ (ne_of_gt hv), sub_self]
  have hq : |1 - ⟪v, v⟫_ℝ| < 1 :=
    abs_lt.mpr ⟨by linarith only [hv'], by linarith only [hv]⟩
  change z ∈ C
  refine mem_of_contraction hC hq (y := c • v) ?_ ?_
  · have he : z + c • v = x := sub_add_cancel _ _
    rwa [he]
  · intro t ht
    have h := hpa (hpb (hpa ht))
    have haw : ⟪a, z + t • (c • v)⟫_ℝ = 0 := by
      simp [inner_add_right, real_inner_smul_right, haz, hac]
    rw [sandwich haw] at h
    change remove v (z + t • (c • v)) ∈ C at h
    have he : remove v (z + t • (c • v)) = z + ((1 - ⟪v, v⟫_ℝ) * t) • (c • v) := by
      simp only [remove, inner_add_right, real_inner_smul_right, hvz, zero_add, smul_smul]
      module
    rwa [he] at h

/-- The leading spectral projection when the axis eigenvalue is larger. -/
theorem dominant_axis_mem {C : Set E} (hC : IsClosed C)
    {a x : E} (ha : ⟪a, a⟫_ℝ = 1) {q : ℝ} (hq : |q| < 1)
    (hmap : MapsTo (fun w : E => ⟪a, w⟫_ℝ • a + q • remove a w) C C)
    (hx : x ∈ C) : ⟪a, x⟫_ℝ • a ∈ C := by
  let z := ⟪a, x⟫_ℝ • a
  let y := remove a x
  have hz : ⟪a, z⟫_ℝ • a = z := by simp [z, real_inner_smul_right, ha]
  have hy : ⟪a, y⟫_ℝ = 0 := inner_remove_self ha x
  have hsum : z + y = x := by simp [z, y, remove]
  change z ∈ C
  refine mem_of_contraction hC hq (y := y) (hsum ▸ hx) ?_
  intro t ht
  have hcoord : ⟪a, z + t • y⟫_ℝ • a = z := by
    simp [inner_add_right, real_inner_smul_right, hy, hz]
  have himage := hmap ht
  change ⟪a, z + t • y⟫_ℝ • a + q • remove a (z + t • y) ∈ C at himage
  rw [hcoord, show remove a (z + t • y) = t • y by simp [remove, hcoord],
    smul_smul] at himage
  exact himage

/-- The leading spectral projection when the repeated wall eigenvalue is larger. -/
theorem dominant_wall_mem {C : Set E} (hC : IsClosed C)
    {a x : E} (ha : ⟪a, a⟫_ℝ = 1) {q : ℝ} (hq : |q| < 1)
    (hmap : MapsTo (fun w : E => remove a w + q • (⟪a, w⟫_ℝ • a)) C C)
    (hx : x ∈ C) : remove a x ∈ C := by
  let z := remove a x
  let y := ⟪a, x⟫_ℝ • a
  have hz := inner_remove_self ha x
  have hsum : z + y = x := sub_add_cancel _ _
  change z ∈ C
  refine mem_of_contraction hC hq (y := y) (hsum ▸ hx) ?_
  intro t ht
  have hcoord : ⟪a, z + t • y⟫_ℝ • a = t • y := by
    simp [z, y, inner_add_right, real_inner_smul_right, ha, hz, smul_smul]
  have himage := hmap ht
  change remove a (z + t • y) + q • (⟪a, z + t • y⟫_ℝ • a) ∈ C at himage
  rw [show remove a (z + t • y) = z by simp [remove, hcoord], hcoord, smul_smul] at himage
  exact himage

end KKM.EinsteinPolarRepeated

#print axioms KKM.EinsteinPolarRepeated.intersection_projection_mem
#print axioms KKM.EinsteinPolarRepeated.dominant_axis_mem
#print axioms KKM.EinsteinPolarRepeated.dominant_wall_mem
