import KerrQuotientLineElement

open Set
open KKM KKM.Kerr KKM.ShortGeodesicChart

namespace KKM.KerrQuotient

private noncomputable def pullBilinear {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : E →L[ℝ] X) (k : G →L[ℝ] H) :
    (X →L[ℝ] X →L[ℝ] G) →L[ℝ] E →L[ℝ] E →L[ℝ] H :=
  let pre := (ContinuousLinearMap.compL ℝ E X G).flip e
  let post := (ContinuousLinearMap.compL ℝ E G H k).comp pre
  (ContinuousLinearMap.compL ℝ E (X →L[ℝ] G) (E →L[ℝ] H) post).comp
    ((ContinuousLinearMap.compL ℝ E X (X →L[ℝ] G)).flip e)

private theorem pairing_smooth {q : X} (hq : Exterior q) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (metricPairing metric) q := by
  unfold metricPairing
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (metric_smooth hq i j n).smul contDiffAt_const

/-- Smoothness of the metric germ in the actual Euclidean quotient chart,
including its full continuous bilinear form. -/
theorem connection_metric_smooth {y : E} (hy : y ∈ chart.target) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n connection.g y := by
  let e : E →L[ℝ] X := contactCoordinates.symm
  let L := pullBilinear e (ContinuousLinearMap.id ℝ ℝ)
  have h : ContDiffAt ℝ n (fun z => metricPairing metric (contactCoordinates.symm z)) y :=
    (pairing_smooth (chart_target_exterior hy) n).comp y contactCoordinates.symm.contDiff.contDiffAt
  have hL : ContDiff ℝ n (fun B : X →L[ℝ] X →L[ℝ] ℝ => L B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := X →L[ℝ] X →L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) L
  exact hL.contDiffAt.comp y h

/-- The chart connection is smooth as well, with coefficients obtained from
the same Kerr metric rather than an independently supplied spray. -/
theorem connection_symbols_smooth {y : E} (hy : y ∈ chart.target) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n connection.Γ y := by
  let e : E →L[ℝ] X := contactCoordinates.symm
  let L := pullBilinear e (contactCoordinates : X →L[ℝ] E)
  have h : ContDiffAt ℝ n (fun z => metricChristoffel metric (contactCoordinates.symm z)) y :=
    ((metricChristoffel_contDiffAt_succ
      (metric_posDef (chart_target_exterior hy))
      (fun i j => metric_smooth (chart_target_exterior hy) i j (n + 1))).comp
        y contactCoordinates.symm.contDiff.contDiffAt)
  have hL : ContDiff ℝ n (fun B : X →L[ℝ] X →L[ℝ] X => L B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := X →L[ℝ] X →L[ℝ] X) (F := E →L[ℝ] E →L[ℝ] E) L
  exact hL.contDiffAt.comp y h

theorem marked_coordinates :
    testPoint 0 = 0 ∧ testPoint 1 = 4 ∧ testPoint 2 = Real.cos (Real.pi / 3) ∧
      testPoint 3 = 0 ∧ Expr.eval testPoint spin = 1 / 2 :=
  kerr_test_coordinates

#print axioms connection_symbols_smooth
#print axioms connection_metric_smooth
#print axioms marked_coordinates
end KKM.KerrQuotient
