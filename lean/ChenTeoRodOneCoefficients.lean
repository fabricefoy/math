import ChenTeoPolarExtension

noncomputable section

namespace ChenTeo.PolarExtension.RodOne

def ly (y : ℝ) := (y+1)*(y+65/72)*y
def p (y : ℝ) := 2*a₃*n*y^3+(2*n-1)*y^4
def q (x : ℝ) := 2*a₁*n*x+n^2*x^4
def quotientAngular (y : ℝ) := -900*y^2*(122*y+59)/8281
def quotientRadial (y : ℝ) :=
  25*y^2*(1800*y+617)*(45000*y^2+85625*y+57187)/68574961

theorem angular_division (y : ℝ) :
    b*y^2+d*p y = (y+39/25)*quotientAngular y := by
  unfold b d p a₃ n quotientAngular
  ring

theorem radial_division (y : ℝ) :
    (ly y)^2*d^2-4*y^2 = (y+39/25)*quotientRadial y := by
  unfold ly d quotientRadial
  ring

theorem angular_factor (x y : ℝ) :
    b*F x y+d*G x y = (y+39/25)*
      (((x+1)*L x)*quotientAngular y-ly y*(b*x^2+d*q x)) := by
  have hy : Y y = (y+39/25)*ly y := by unfold Y ly; ring
  unfold F G
  rw [hy]
  rw [show (x+1)*L x*y^2-x^2*((y+39/25)*ly y) =
    ((x+1)*L x)*y^2-x^2*((y+39/25)*ly y) from rfl]
  have h := angular_division y
  unfold p at h
  unfold q
  linear_combination ((x+1)*L x)*h

theorem radial_factor (x y : ℝ) :
    -4*F x y+((x+1)*L x)*(ly y)^2*d^2 =
      (y+39/25)*(((x+1)*L x)*quotientRadial y+4*x^2*ly y) := by
  have hy : Y y = (y+39/25)*ly y := by unfold Y ly; ring
  unfold F
  rw [hy]
  linear_combination ((x+1)*L x)*(radial_division y)

#print axioms angular_factor
#print axioms radial_factor
end ChenTeo.PolarExtension.RodOne
