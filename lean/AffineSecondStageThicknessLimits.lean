import AffineSecondStageThicknessBox
import CubicHullCentroid

/-! Cubic limits for joins of points on two actual affine edges. -/

open Filter Set
open scoped Topology

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart CubicHullHeightLimit CubicHullChordAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem vertex_limits (l : E →L[ℝ] ℝ) (x : E) (hx : l x = 0) :
    Tendsto (fun r : ℝ => r⁻¹ • (r • x)) (𝓝[>] 0) (𝓝 x) ∧
      Tendsto (fun r : ℝ => cubicHeight l r (r⁻¹ • (r • x))) (𝓝[>] 0) (𝓝 0) := by
  have he : (fun r : ℝ => r⁻¹ • (r • x)) =ᶠ[𝓝[>] 0] fun _ => x := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
  refine ⟨tendsto_const_nhds.congr' he.symm, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he] with r hr
  symm
  change cubicHeight l r (r⁻¹ • (r • x)) = 0
  rw [hr, cubicHeight, hx, mul_zero]

/-- Both the position and the cubic height of a join are determined by
the fixed edge fractions and the first Christoffel derivative. -/
theorem edgeJoin_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0)
    (l : E →L[ℝ] ℝ) (x y z : E) (hx : l x = 0) (hy : l y = 0) (hz : l z = 0)
    {s u t : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    let P := z + s • (x - z)
    let Q := z + u • (y - z)
    let J := fderiv ℝ Γ 0
    Tendsto (fun r : ℝ => r⁻¹ • edgeJoin g (r • x) (r • y) (r • z) s u t)
      (𝓝[>] 0) (𝓝 (P + t • (Q - P))) ∧
    Tendsto (fun r : ℝ => cubicHeight l r
      (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z) s u t)) (𝓝[>] 0)
      (𝓝 ((1 - t) * (s * (1 - s) * l (J z (x-z) (x-z)) / 2) +
        t * (u * (1-u) * l (J z (y-z) (y-z)) / 2) +
        t * (1-t) * l (J P (Q-P) (Q-P)) / 2)) := by
  intro P Q J
  obtain ⟨hxP, hxH⟩ := vertex_limits l x hx
  obtain ⟨hyP, hyH⟩ := vertex_limits l y hy
  obtain ⟨hzP, hzH⟩ := vertex_limits l z hz
  have hr : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨hp, hp'⟩ := chord_limits g hΓ hzero hRad l hr hs hzP hxP hzH hxH
  obtain ⟨hq, hq'⟩ := chord_limits g hΓ hzero hRad l hr hu hzP hyP hzH hyH
  have hp'' : Tendsto (fun r : ℝ => r⁻¹ • g.segment (r • z, r • x) s)
      (𝓝[>] 0) (𝓝 P) := hp
  have hq'' : Tendsto (fun r : ℝ => r⁻¹ • g.segment (r • z, r • y) u)
      (𝓝[>] 0) (𝓝 Q) := hq
  have hpH : Tendsto (fun r : ℝ => cubicHeight l r (r⁻¹ • g.segment (r • z, r • x) s))
      (𝓝[>] 0) (𝓝 (s * (1-s) * l (J z (x-z) (x-z)) / 2)) := by
    simpa only [mul_zero, zero_add, add_zero] using hp'
  have hqH : Tendsto (fun r : ℝ => cubicHeight l r (r⁻¹ • g.segment (r • z, r • y) u))
      (𝓝[>] 0) (𝓝 (u * (1-u) * l (J z (y-z) (y-z)) / 2)) := by
    simpa only [mul_zero, zero_add, add_zero] using hq'
  exact chord_limits g hΓ hzero hRad l hr ht hp'' hq'' hpH hqH

/-- Subtracting a common quadratic correction preserves the limiting height
at a fixed projected point. -/
theorem edgeJoin_corrected_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0)
    (c : Coordinates E) (U V : ℝ) (x y z : E)
    (hx : c.height x = 0) (hy : c.height y = 0) (hz : c.height z = 0)
    {s u t : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    let P := z + s • (x - z)
    let Q := z + u • (y - z)
    let W := P + t • (Q - P)
    let J := fderiv ℝ Γ 0
    Tendsto (fun r : ℝ => c.correctedHeight r U V
      (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z) s u t)) (𝓝[>] 0)
      (𝓝 ((1 - t) * (s * (1-s) * c.height (J z (x-z) (x-z)) / 2) +
        t * (u * (1-u) * c.height (J z (y-z) (y-z)) / 2) +
        t * (1-t) * c.height (J P (Q-P) (Q-P)) / 2 -
        (V-U) * c.x W * c.y W)) := by
  intro P Q W J
  obtain ⟨hp, hh⟩ := edgeJoin_limits g hΓ hzero hRad c.height x y z hx hy hz hs hu ht
  have hx' : Tendsto (fun r : ℝ => c.x (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z) s u t))
      (𝓝[>] 0) (𝓝 (c.x W)) := c.x.continuous.tendsto _ |>.comp hp
  have hy' : Tendsto (fun r : ℝ => c.y (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z) s u t))
      (𝓝[>] 0) (𝓝 (c.y W)) := c.y.continuous.tendsto _ |>.comp hp
  exact hh.sub ((tendsto_const_nhds.mul hx').mul hy')

end KKM.AffineSecondStageThickness
