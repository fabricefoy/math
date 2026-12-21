import ChenTeoCornerQuotients

namespace ChenTeo.CornerAngular
noncomputable section

set_option maxHeartbeats 30000000 in
theorem axis_0 (y : ℝ) :
    q00 (-1) y * ChenTeo.PolarExtension.L (-1) =
      4*(ChenTeo.PolarExtension.H (-1) y)^2*((-1)-y) := by
  unfold q00 ChenTeo.PolarExtension.H ChenTeo.PolarExtension.L
    ChenTeo.PolarExtension.M ChenTeo.PolarExtension.n
    ChenTeo.PolarExtension.a₁ ChenTeo.PolarExtension.a₃
  ring

set_option maxHeartbeats 30000000 in
theorem axis_1 (x : ℝ) :
    q11 x (-39/25) * (((-39/25)+1)*((-39/25)+65/72)*(-39/25)) =
      -4*(ChenTeo.PolarExtension.H x (-39/25))^2*(x-(-39/25)) := by
  unfold q11 ChenTeo.PolarExtension.H ChenTeo.PolarExtension.n
    ChenTeo.PolarExtension.a₁ ChenTeo.PolarExtension.a₃
  ring

set_option maxHeartbeats 30000000 in
theorem corner_matching :
    q00 (-1) (-39/25) / (ChenTeo.PolarExtension.H (-1) (-39/25) * ((-1)-(-39/25))^4) =
      4*ChenTeo.PolarExtension.H (-1) (-39/25) / (((-1)-(-39/25))^3 * ChenTeo.PolarExtension.L (-1)) ∧
    q11 (-1) (-39/25) / (ChenTeo.PolarExtension.H (-1) (-39/25) * ((-1)-(-39/25))^4) =
      -4*ChenTeo.PolarExtension.H (-1) (-39/25) /
        (((-1)-(-39/25))^3 * (((-39/25)+1)*((-39/25)+65/72)*(-39/25))) := by
  norm_num [q00, q11, ChenTeo.PolarExtension.H, ChenTeo.PolarExtension.L,
    ChenTeo.PolarExtension.M, ChenTeo.PolarExtension.n,
    ChenTeo.PolarExtension.a₁, ChenTeo.PolarExtension.a₃]

#print axioms corner_matching
#print axioms axis_0
#print axioms axis_1
end
end ChenTeo.CornerAngular
