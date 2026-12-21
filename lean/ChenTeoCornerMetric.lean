import ChenTeoCornerCartesian
import ChenTeoCornerRadial

open Filter
open scoped Topology
namespace ChenTeo.CornerAngular
noncomputable section

theorem cartesian_analytic_near (v w : Z) :
    ∀ᶠ z in 𝓝 (0 : Z), AnalyticAt ℝ (fun p => cartesian p v w) z :=
  (cartesian_analytic v w).eventually_analyticAt

set_option maxHeartbeats 4000000 in
/-- On the regular polar overlap, the Cartesian form is the original metric
    evaluated on the two radial and two rod-angle velocities. -/
theorem metric_overlap (r c s t d e dr da dt db : ℝ)
    (hc : c^2+s^2=1) (hd : d^2+e^2=1) (hr : r ≠ 0) (ht : t ≠ 0)
    (hf : ChenTeo.PolarExtension.F (xx (r^2)) (yy (t^2)) ≠ 0)
    (hh : ChenTeo.PolarExtension.H (xx (r^2)) (yy (t^2)) ≠ 0)
    (hs : xx (r^2) - yy (t^2) ≠ 0)
    (hl : ChenTeo.PolarExtension.L (xx (r^2)) ≠ 0) (hy : R (yy (t^2)) ≠ 0) :
    let x := xx (r^2)
    let y := yy (t^2)
    cartesian (polarPoint r c s t d e) (polarVel r c s t d e dr da dt db)
      (polarVel r c s t d e dr da dt db) =
    ChenTeo.PolarExtension.H x y / ((x-y)^3*((x+1)*ChenTeo.PolarExtension.L x)) *
        (2*r*dr)^2 +
      ChenTeo.PolarExtension.D x y * (2*t*dt)^2 +
      (ChenTeo.PolarExtension.fiber x y *
        (((-114588/1225)*da+(-6372/637)*db) +
          ChenTeo.PolarExtension.G x y / ChenTeo.PolarExtension.F x y *
            ((1800/49)*da+(45000/8281)*db))^2 +
        (x+1)*ChenTeo.PolarExtension.transverseFactor x y *
          ((1800/49)*da+(45000/8281)*db)^2) := by
  dsimp only
  rw [cartesian_polar_block _ _ _ _ _ _ _ _ _ _ hc hd hh hs hl hy,
    ← rod_angular_pullback hf hh hs da db]
  obtain ⟨h0,h1⟩ := ChenTeo.CornerRadial.radial_pullback hr ht
  change _ = _ at h0 h1
  have h0' : plane0 (xx (r^2)) (yy (t^2)) =
      ChenTeo.PolarExtension.H (xx (r^2)) (yy (t^2)) /
        (((xx (r^2))-(yy (t^2)))^3 * ((xx (r^2)+1)*ChenTeo.PolarExtension.L (xx (r^2)))) *
          (2*r)^2 := h0.symm
  have h1' : plane1 (xx (r^2)) (yy (t^2)) =
      ChenTeo.PolarExtension.D (xx (r^2)) (yy (t^2)) * (2*t)^2 := h1.symm
  rw [h0', h1']
  ring

#print axioms cartesian_analytic_near
#print axioms metric_overlap
end
end ChenTeo.CornerAngular
