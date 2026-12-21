import HarmonicCoordinateChart
import HarmonicRicci

open KKM.CoordinateMetricJet KKM.ShortGeodesicChart
open KKM.HarmonicCoordinateChart
open scoped Matrix BigOperators

namespace KKM.HarmonicCoordinateChart

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Agreement with the contraction used in the reduced Einstein equation. -/
theorem contractedChristoffel_eq (g : Coords I → Matrix I I ℝ) (x : Coords I)
    (hg : (g x).PosDef) (k : I) :
    contractedChristoffel (g x) (metricChristoffel g x) k =
      HarmonicRicci.contractedChristoffel g x k := by
  have hs (i j : I) : (g x)⁻¹ i j = (g x)⁻¹ j i := by
    simpa using (hg.inv.isHermitian.apply j i)
  have he (i j : I) : bilinMat (component (metricChristoffel g x) k) i j =
      christoffelEntry g k i j x := by
    change metricChristoffel g x (axis i) (axis j) k = _
    exact christoffel_basis g x i j k
  unfold contractedChristoffel contract HarmonicRicci.contractedChristoffel
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]

end KKM.HarmonicCoordinateChart
