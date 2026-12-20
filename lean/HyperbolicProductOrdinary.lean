import HyperbolicProductSheetEquiv
import HyperbolicProductUnique

/-! The companion theorem for actual minimizing segments in the hyperbolic product. -/

open Set
open scoped unitInterval
open KKM.MatrixPowerMeanChord

namespace KKM.HyperbolicProduct

noncomputable section

/-- The product of the curvature `-κ` upper half-plane model and the real line.
The sheet and the upper half-plane are isometric at scale one via `toUpper`. -/
def curvatureProductMetric (κ : ℝ) (hκ : 0 < κ) : MetricSpace Product :=
  scaledProductMetric (Real.sqrt κ)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hκ))

theorem curvatureProductMetric_dist (κ : ℝ) (hκ : 0 < κ) (P Q : Product) :
    @dist Product (curvatureProductMetric κ hκ).toDist P Q =
      scaledDistance (Real.sqrt κ)⁻¹ P Q := by
  rw [curvatureProductMetric, scaledProductMetric_dist, scaledDistance, Real.dist_eq, sq_abs]

/-- The ordinary geodesic hull is the smallest set closed under all points on ambient
minimizing segments for this metric. -/
theorem ordinaryProductHull_eq_metricHull (κ : ℝ) (hκ : 0 < κ) (S : Set Product) :
    ordinaryProductHull (Real.sqrt κ)⁻¹ S =
      ⋂₀ {Q | S ⊆ Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, ∀ z,
        @dist Product (curvatureProductMetric κ hκ).toDist a z +
          @dist Product (curvatureProductMetric κ hκ).toDist z b =
          @dist Product (curvatureProductMetric κ hκ).toDist a b → z ∈ Q} := by
  simp only [ordinaryProductHull, curvatureProductMetric_dist]

/-- In the hyperbolic plane of curvature `-κ` times the real line, an isosceles
base triangle with a distinct apex height and equal heights at the base endpoints
has a nonclosed ordinary geodesic hull with compact closure. -/
theorem isosceles_ordinary_product_hull (κ : ℝ) (hκ : 0 < κ) (A B C : Sheet) {u v : ℝ}
    (hBC : B ≠ C) (hIso : dist A B = dist A C)
    (hNondegenerate : A ≠ sheetChord B C (1/2)) (huv : u ≠ v) :
    letI : MetricSpace Product := curvatureProductMetric κ hκ
    let S : Set Product := {((A,u) : Product), ((B,v) : Product), ((C,v) : Product)}
    let H := ordinaryProductHull (Real.sqrt κ)⁻¹ S
    ¬ IsClosed H ∧ IsCompact (closure H) := by
  dsimp only
  rw [ordinaryProductHull_eq_stageHull (inv_pos.mpr (Real.sqrt_pos.mpr hκ))]
  have hIso' : chordLength A.val C.val = chordLength A.val B.val := by
    simpa only [sheet_dist] using hIso.symm
  have hNondegenerate' : A.val ≠ baseChord B.val C.val (1/2) :=
    fun h => hNondegenerate (Subtype.ext h)
  exact isosceles_scaled_product_hull _ (inv_pos.mpr (Real.sqrt_pos.mpr hκ))
    A B C hBC hIso' hNondegenerate' huv

end
end KKM.HyperbolicProduct
