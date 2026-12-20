import HyperbolicProductResult
import InterpolationDepthSharp

open Set
open scoped unitInterval
open KKM.InterpolationTreeClipping KKM.HullStageDescent

namespace KKM.HyperbolicProduct
noncomputable section

/-- Scale the hyperbolic factor, leaving the height metric unchanged. -/
def scaledProductMetric (scale : ℝ) (hs : 0 < scale) : MetricSpace Product :=
  letI : MetricSpace Sheet := @depthRescaledMetric Sheet inferInstance scale hs
  inferInstanceAs (MetricSpace (WithLp 2 (Sheet × ℝ)))

theorem scaledProductMetric_topology (scale : ℝ) (hs : 0 < scale) :
    (scaledProductMetric scale hs).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace Product) := rfl

theorem scaledProductMetric_dist (scale : ℝ) (hs : 0 < scale) (P Q : Product) :
    @dist Product (scaledProductMetric scale hs).toDist P Q =
      Real.sqrt ((scale * dist P.1 Q.1)^2 + (P.2-Q.2)^2) := by
  let d : MetricSpace Sheet := inferInstance
  letI : MetricSpace Sheet := @depthRescaledMetric Sheet d scale hs
  have hd (x y : Sheet) : dist x y = scale * @dist Sheet d.toDist x y := rfl
  change dist (show WithLp 2 (Sheet × ℝ) from P) Q = _
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hd, Real.dist_eq, sq_abs]
  rw [Real.sqrt_eq_rpow]

/-- With the hyperbolic factor scaled, every subarc of the synchronized chord
realizes its distance. -/
theorem scaled_productChord_dist (scale : ℝ) (hs : 0 < scale) (P Q : Product) (t u : ℝ) :
    @dist Product (scaledProductMetric scale hs).toDist
      (productChord P Q t) (productChord P Q u) =
      |t-u| * @dist Product (scaledProductMetric scale hs).toDist P Q := by
  rw [scaledProductMetric_dist, scaledProductMetric_dist]
  change Real.sqrt ((scale * dist (sheetChord P.1 Q.1 t) (sheetChord P.1 Q.1 u))^2 +
    (((1-t)*P.2+t*Q.2)-((1-u)*P.2+u*Q.2))^2) = _
  rw [sheetChord_dist]
  have he : ((1-t)*P.2+t*Q.2)-((1-u)*P.2+u*Q.2) = (t-u)*(Q.2-P.2) := by ring
  rw [he, show (scale * (|t-u| * dist P.1 Q.1))^2 + ((t-u)*(Q.2-P.2))^2 =
    (t-u)^2 * ((scale*dist P.1 Q.1)^2 + (P.2-Q.2)^2) by
      simp only [mul_pow, sq_abs]
      ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The nonclosedness and compactness statements hold with the scaled
product metric. Taking scale = 1/√κ gives curvature -κ in the base. -/
theorem isosceles_scaled_product_hull (scale : ℝ) (hs : 0 < scale)
    (A B C : Sheet) {u v : ℝ}
    (hBC : B ≠ C) (hIso : KKM.MatrixPowerMeanChord.chordLength A.val C.val =
      KKM.MatrixPowerMeanChord.chordLength A.val B.val)
    (hNondegenerate : A.val ≠ KKM.MatrixPowerMeanChord.baseChord B.val C.val (1/2))
    (huv : u ≠ v) :
    letI : MetricSpace Product := scaledProductMetric scale hs
    let S : Set Product := {((A,u) : Product), ((B,v) : Product), ((C,v) : Product)}
    ¬ IsClosed (hull (fun P Q (t : I) => productChord P Q t) S) ∧
      IsCompact (closure (hull (fun P Q (t : I) => productChord P Q t) S)) := by
  have hh := isosceles_product_hull A B C hBC hIso hNondegenerate huv
  change ¬ @IsClosed Product (scaledProductMetric scale hs).toUniformSpace.toTopologicalSpace _ ∧
    @IsCompact Product (scaledProductMetric scale hs).toUniformSpace.toTopologicalSpace
      (@closure Product (scaledProductMetric scale hs).toUniformSpace.toTopologicalSpace _)
  rw [scaledProductMetric_topology]
  exact hh

#print axioms scaledProductMetric_dist
#print axioms scaled_productChord_dist
#print axioms isosceles_scaled_product_hull

end
end KKM.HyperbolicProduct
