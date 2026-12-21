import ChenTeoPolarExtension

namespace ChenTeo.PolarExtension

noncomputable section

def edgeTwo (x : ℝ) : ℝ := -(65/72) - x
def edgeThree (y : ℝ) : ℝ := -1 - y
def xResidual (x : ℝ) : ℝ := -(x+1)*(x+39/25)*x
def yResidual (y : ℝ) : ℝ := -(y+39/25)*(y+65/72)*y

private def angularX (x : ℝ) : ℝ := 2*a₁*n*x+n^2*x^4
private def angularY (y : ℝ) : ℝ := 2*a₃*n*y^3+(2*n-1)*y^4

def edgeTwoAngular (x : ℝ) : ℝ := -46656*x*(72*x^2-65*x-312)/207025
def edgeTwoRadial (x : ℝ) : ℝ :=
  -288*x^2*(1800*x+2983)*(129600*x^2+331776*x+210457)/68574961

def edgeThreeAngular (y : ℝ) : ℝ := 36*y^2*(3050*y+3183)/1225
def edgeThreeRadial (y : ℝ) : ℝ :=
  -y^2*(1800*y+2633)*(1800*y^2+4433*y+2437)/2401

theorem edgeTwo_base (x : ℝ) : (x+1)*L x = edgeTwo x * xResidual x := by
  unfold L M edgeTwo xResidual
  ring

theorem edgeThree_base (y : ℝ) : Y y = edgeThree y * yResidual y := by
  unfold Y edgeThree yResidual
  ring

theorem rodTwo_coordinates :
    (RodChart.rod₂.1 : ℝ) = a-b ∧ (RodChart.rod₂.2 : ℝ) = c-d := by
  rcases rod0_coordinates with ⟨ha,hc,hb,hd⟩
  simp [RodChart.rod_relations.1,← ha,← hb,← hc,← hd]

theorem rodThree_coordinates :
    (RodChart.rod₃.1 : ℝ) = a ∧ (RodChart.rod₃.2 : ℝ) = c := by
  rcases rod0_coordinates with ⟨ha,hc,-,-⟩
  simp [RodChart.rod_relations.2.1,ha,hc]

theorem edgeTwo_angular_factor (x y : ℝ) :
    (a-b)*F x y+(c-d)*G x y =
      edgeTwo x * (xResidual x*((a-b)*y^2+(c-d)*angularY y)-Y y*edgeTwoAngular x) := by
  unfold F G
  rw [edgeTwo_base]
  have h : (a-b)*x^2+(c-d)*angularX x = edgeTwo x * edgeTwoAngular x := by
    unfold a b c d angularX a₁ n edgeTwo edgeTwoAngular
    ring
  unfold angularY
  unfold angularX at h
  linear_combination -Y y*h

theorem edgeTwo_radial_factor (x y : ℝ) :
    4*F x y+(xResidual x)^2*(c-d)^2*Y y =
      edgeTwo x * (4*xResidual x*y^2+Y y*edgeTwoRadial x) := by
  unfold F
  rw [edgeTwo_base]
  have h : (xResidual x)^2*(c-d)^2-4*x^2 = edgeTwo x * edgeTwoRadial x := by
    unfold xResidual c d edgeTwo edgeTwoRadial
    ring
  linear_combination Y y*h

theorem edgeThree_angular_factor (x y : ℝ) :
    a*F x y+c*G x y =
      edgeThree y * ((x+1)*L x*edgeThreeAngular y-yResidual y*(a*x^2+c*angularX x)) := by
  unfold F G
  rw [edgeThree_base]
  have h : a*y^2+c*angularY y = edgeThree y * edgeThreeAngular y := by
    unfold a c angularY a₃ n edgeThree edgeThreeAngular
    ring
  unfold angularX
  unfold angularY at h
  linear_combination ((x+1)*L x)*h

theorem edgeThree_radial_factor (x y : ℝ) :
    -4*F x y+((x+1)*L x)*(yResidual y)^2*c^2 =
      edgeThree y * (((x+1)*L x)*edgeThreeRadial y+4*x^2*yResidual y) := by
  unfold F
  rw [edgeThree_base]
  have h : (yResidual y)^2*c^2-4*y^2 = edgeThree y * edgeThreeRadial y := by
    unfold yResidual c edgeThree edgeThreeRadial
    ring
  linear_combination ((x+1)*L x)*h

#print axioms rodTwo_coordinates
#print axioms rodThree_coordinates
#print axioms edgeTwo_angular_factor
#print axioms edgeTwo_radial_factor
#print axioms edgeThree_angular_factor
#print axioms edgeThree_radial_factor

end

end ChenTeo.PolarExtension
