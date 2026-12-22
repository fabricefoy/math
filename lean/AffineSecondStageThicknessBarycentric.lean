import AffineSecondStageThicknessTimes
import AffineSecondStageThicknessTwoJoin

noncomputable section
open Set Metric Filter
open scoped Topology
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart SprayChordDefect QuarticFinslerThickness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem affine_twoJoin (x y z : E) (s u t : ℝ) :
    twoJoin affine (z,x) (z,y) ![s,u,t] =
      z + ((1-t)*s) • (x-z) + (t*u) • (y-z) := by
  change (z + s • (x-z)) + t • ((z + u • (y-z)) - (z + s • (x-z))) = _
  module

omit [CompleteSpace E] in
/-- Flat joins with barycentric edge times have the prescribed horizontal
coordinates, independent of join time. -/
theorem affine_twoJoin_edgeTimes (p : E →L[ℝ] Plane) (x y z : E)
    (hx : p (x-z) = (1,0)) (hy : p (y-z) = (0,1))
    (w : Plane) {t r : ℝ} (ht : t ≠ 0) (ht' : 1-t ≠ 0) :
    p (twoJoin affine (r • z,r • x) (r • z,r • y) (edgeTimes w t)) =
      r • (p z + w) := by
  have h₁ : (1-t)*(w.1/(1-t)) = w.1 := by field_simp
  have h₂ : t*(w.2/t) = w.2 := by field_simp
  have he : twoJoin affine (r • z,r • x) (r • z,r • y) (edgeTimes w t) =
      r • (z + w.1 • (x-z) + w.2 • (y-z)) := by
    change twoJoin affine (r • z,r • x) (r • z,r • y) ![w.1/(1-t),w.2/t,t] = _
    rw [affine_twoJoin, h₁, h₂]
    module
  rw [he, map_smul, map_add, map_add, map_smul, map_smul, hx, hy]
  congr 1
  ext <;> simp

theorem horizontal_error_eq {A : E × E → E} (g : ShortExponential A 0)
    (p : E →L[ℝ] Plane) (x y z : E)
    (hx : p (x-z) = (1,0)) (hy : p (y-z) = (0,1))
    (w : Plane) {t r : ℝ} (ht : t ≠ 0) (ht' : 1-t ≠ 0) (hr : r ≠ 0) :
    r⁻¹ • p (edgeJoin g (r • x) (r • y) (r • z)
      (w.1/(1-t)) (w.2/t) t) - (p z + w) =
      p (scaledJoinError g x y z r (edgeTimes w t)) := by
  have he := affine_twoJoin_edgeTimes p x y z hx hy w ht ht' (r := r)
  have ha : twoJoin g.segment (r • z,r • x) (r • z,r • y) (edgeTimes w t) =
      edgeJoin g (r • x) (r • y) (r • z) (w.1/(1-t)) (w.2/t) t := rfl
  rw [scaledJoinError, map_smul, map_sub, ha, he, smul_sub, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

#print axioms affine_twoJoin_edgeTimes
#print axioms horizontal_error_eq
end KKM.AffineSecondStageThickness
