import KerrLengthCompletion
import PathScalarSpeed

open Set Filter
open scoped Topology Matrix
open KKM.Kerr KKM.Kerr.Expr KKM.KerrQuotient
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.RegularMetricCompletion

namespace KKM.KerrQuotient

noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric

private theorem eval_div_local (x : X) (a b : Expr) : eval x (a / b) = eval x a / eval x b := by
  change eval x (a * b⁻¹) = _
  simp [div_eq_mul_inv]

/-- The Kerr radial direction controls the change in Boyer–Lindquist radius. -/
theorem radius_sq_le_metric {x : X} (hx : x ∈ exteriorRectangle) (v : X) :
    (v 1)^2 ≤ dotProduct v (metric x *ᵥ v) := by
  have h := exteriorRectangle_subset_exterior hx
  have hr : 0 < eval x radius := by
    change 0 < x 1
    have h₀ : 0 < rPlus := by unfold rPlus; positivity
    exact h₀.trans hx.1
  have hsig : eval x radialBlock ≤ eval x sigma := by
    simp only [sigma,eval_add,eval_mul]
    exact le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg _) h.2.2.le)
  have hδ : eval x delta ≤ eval x radialBlock := by
    rw [delta,eval_sub,eval_mul]
    have htwo : eval x 2 = 2 := by rfl
    rw [htwo]
    linarith
  have hratio : 1 ≤ eval x sigma / eval x delta := (le_div_iff₀ h.2.1).mpr (by
    rw [one_mul]; exact hδ.trans hsig)
  have he : dotProduct v (metric x *ᵥ v) =
      eval x delta / eval x sigma * (v 0 - eval x spin * eval x KKM.Kerr.band * v 3)^2 +
      eval x KKM.Kerr.band / eval x sigma * (eval x spin * v 0 + eval x radialBlock * v 3)^2 +
      eval x sigma / eval x delta * (v 1)^2 + eval x sigma / eval x KKM.Kerr.band * (v 2)^2 := by
    simp (disch := decide) [dotProduct, Matrix.mulVec, Fin.sum_univ_four, metric, metricExpr,
      eval_div_local, div_eq_mul_inv, eval_mul, eval_inv,eval_add,eval_sub]
    ring
  rw [he]
  have hrad := mul_le_mul_of_nonneg_right hratio (sq_nonneg (v 1))
  linarith only [hrad,
    mul_nonneg (div_nonneg h.2.1.le h.1.le) (sq_nonneg (v 0 - eval x spin * eval x KKM.Kerr.band * v 3)),
    mul_nonneg (div_nonneg h.2.2.le h.1.le) (sq_nonneg (eval x spin * v 0 + eval x radialBlock * v 3)),
    mul_nonneg (div_nonneg h.1.le h.2.2.le) (sq_nonneg (v 2))]

def radiusOnRegular (p : RegularOrbit) : ℝ := (p : KerrOrbit).2.1

set_option maxHeartbeats 1000000 in
theorem radiusOnRegular_dist_le_length {p q : RegularOrbit} (P : PiecewisePath regularAtlas p q) :
    dist (radiusOnRegular p) (radiusOnRegular q) ≤ P.length := by
  rw [← one_mul P.length]
  apply dist_le_path_length_mul (A := regularAtlas)
  intro i x hx
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).comp
    contactCoordinates.symm.toContinuousLinearMap
  refine ⟨L,L.hasFDerivAt.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [(atlasChart i).open_target.mem_nhds hx] with y hy
    change radiusOnRegular ((atlasChart i).symm y) = (contactCoordinates.symm y) 1
    rw [radiusOnRegular,atlasChart_symm_projectKerr i hy]
    rfl
  · intro v
    have hr := radius_sq_le_metric (patchAt_source_regular i (atlasChart_raw_source i hx)) (contactCoordinates.symm v)
    have hg : (atlasConnection i).g x v v =
        dotProduct (contactCoordinates.symm v) (metric (contactCoordinates.symm x) *ᵥ contactCoordinates.symm v) := by
      change metricPairing metric (contactCoordinates.symm x) (contactCoordinates.symm v)
        (contactCoordinates.symm v) = _
      rw [metricPairing_eq_dotProduct]
    rw [← hg] at hr
    simpa only [Real.sqrt_sq_eq_abs,one_mul] using Real.sqrt_le_sqrt hr

#print axioms radius_sq_le_metric
#print axioms radiusOnRegular_dist_le_length

end KKM.KerrQuotient
