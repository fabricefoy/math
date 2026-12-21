import ChenTeoDiskPolar

open Set Filter
open scoped Topology
open ChenTeo.CollapsedOrbit ChenTeo.RodChart
namespace ChenTeo.DiskGluing
noncomputable section
set_option maxHeartbeats 2000000

theorem circle_add (a b : AddCircle circumference) :
    circumferenceCircle (a+b) = circumferenceCircle a * circumferenceCircle b := by
  simp only [circumferenceCircle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

theorem circle_neg (a : AddCircle circumference) :
    circumferenceCircle (-a) = (circumferenceCircle a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← circle_add, neg_add_cancel]
  simp only [circumferenceCircle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

def rx (c : Cell) (p : CutOrbit) := radialX c (radial (project p)).1
def ry (c : Cell) (p : CutOrbit) := radialY c (radial (project p)).2
def a0 (p : CutOrbit) := circumferenceCircle p.val.1
def a1 (p : CutOrbit) := circumferenceCircle p.val.2.2.2

def diskRead (c : Cell) (p : CutOrbit) : ℂ × ℂ :=
  (diskPoint ((polarRead c p).1.1 : ℝ) (polarRead c p).1.2,
   diskPoint ((polarRead c p).2.1 : ℝ) (polarRead c p).2.2)

theorem diskRead_left (p : CutOrbit) : diskRead .lowerLeft p =
    (diskPoint (Real.sqrt (rx .lowerLeft p)) (a0 p),
     diskPoint (Real.sqrt (ry .lowerLeft p)) (a1 p)) := rfl

theorem diskRead_right (p : CutOrbit) : diskRead .lowerRight p =
    (diskPoint (Real.sqrt (rx .lowerRight p)) (a0 p),
     diskPoint (Real.sqrt (ry .lowerRight p)) (a0 p*a1 p)) := by
  change (_, diskPoint _ (circumferenceCircle (p.val.1 + p.val.2.2.2))) = _
  rw [circle_add]
  rfl

theorem diskRead_upper (p : CutOrbit) : diskRead .upperRight p =
    (diskPoint (Real.sqrt (rx .upperRight p)) ((a1 p)⁻¹),
     diskPoint (Real.sqrt (ry .upperRight p)) (a0 p*a1 p)) := by
  change (diskPoint _ (circumferenceCircle (-p.val.2.2.2)),
    diskPoint _ (circumferenceCircle (p.val.1 + p.val.2.2.2))) = _
  rw [circle_neg, circle_add]
  rfl

theorem rx_right (p : CutOrbit) : rx .lowerRight p = widthX - rx .lowerLeft p := by
  norm_num [rx, radialX, signX, x₀, widthX]
  ring
theorem rx_upper (p : CutOrbit) : rx .upperRight p = rx .lowerRight p := rfl
theorem ry_right (p : CutOrbit) : ry .lowerRight p = ry .lowerLeft p := rfl
theorem ry_upper (p : CutOrbit) : ry .upperRight p = widthY - ry .lowerRight p := by
  norm_num [ry, radialY, signY, y₀, widthY]
  ring

theorem rx_nonneg (c : Cell) (p : CutOrbit) : 0 ≤ rx c p := by
  obtain ⟨⟨h₀,h₁⟩,_,_⟩ := radial_mem (project p)
  cases c <;> simp only [rx, radialX, signX, x₀] <;> linarith

theorem ry_nonneg (c : Cell) (p : CutOrbit) : 0 ≤ ry c p := by
  obtain ⟨_,⟨h₀,h₁⟩,_⟩ := radial_mem (project p)
  cases c <;> simp only [ry, radialY, signY, y₀] <;> linarith

theorem rx_left_pos {p : CutOrbit} (hp : p ∈ CellPreimage .lowerRight) :
    0 < rx .lowerLeft p := by
  have h : rx .lowerRight p < widthX := hp.1
  rw [rx_right] at h
  linarith

theorem rx_right_pos {p : CutOrbit} (hp : p ∈ CellPreimage .lowerLeft) :
    0 < rx .lowerRight p := by
  have h : rx .lowerLeft p < widthX := hp.1
  rw [rx_right]
  linarith

theorem ry_right_pos {p : CutOrbit} (hp : p ∈ CellPreimage .upperRight) :
    0 < ry .lowerRight p := by
  have h : ry .upperRight p < widthY := hp.2
  rw [ry_upper] at h
  linarith

theorem ry_upper_pos {p : CutOrbit} (hp : p ∈ CellPreimage .lowerRight) :
    0 < ry .upperRight p := by
  have h : ry .lowerRight p < widthY := hp.2
  rw [ry_upper]
  linarith

theorem middle_of_left_upper {p : CutOrbit} (hl : p ∈ CellPreimage .lowerLeft)
    (hu : p ∈ CellPreimage .upperRight) : p ∈ CellPreimage .lowerRight := by
  have hx : rx .upperRight p < widthX := hu.1
  have hy : ry .lowerLeft p < widthY := hl.2
  change rx .lowerRight p < widthX ∧ ry .lowerRight p < widthY
  rw [← rx_upper, ry_right]
  exact ⟨hx,hy⟩

theorem diskRead_leftRight (p : CutOrbit) (hp : p ∈ CellPreimage .lowerRight) :
    leftRight (diskRead .lowerLeft p) = diskRead .lowerRight p := by
  rw [diskRead_left, diskRead_right, leftRight_polar
    (Real.sqrt_pos.2 (rx_left_pos hp)), rx_right, ry_right]
  rw [Real.sq_sqrt (rx_nonneg _ _)]

theorem diskRead_rightLeft (p : CutOrbit) (hp : p ∈ CellPreimage .lowerLeft) :
    rightLeft (diskRead .lowerRight p) = diskRead .lowerLeft p := by
  have hr := Real.sqrt_pos.2 (rx_right_pos hp)
  rw [diskRead_right, diskRead_left, rightLeft_polar hr]
  have he : Real.sqrt (widthX - (Real.sqrt (rx .lowerRight p))^2) =
      Real.sqrt (rx .lowerLeft p) := by
    rw [Real.sq_sqrt (rx_nonneg _ _), rx_right]
    congr 1
    ring
  rw [he, ry_right]
  simp

theorem diskRead_rightUpper (p : CutOrbit) (hp : p ∈ CellPreimage .upperRight) :
    rightUpper (diskRead .lowerRight p) = diskRead .upperRight p := by
  rw [diskRead_right, diskRead_upper, rightUpper_polar
    (Real.sqrt_pos.2 (ry_right_pos hp)), rx_upper, ry_upper]
  rw [Real.sq_sqrt (ry_nonneg _ _)]
  simp

theorem diskRead_upperRight (p : CutOrbit) (hp : p ∈ CellPreimage .lowerRight) :
    upperRight (diskRead .upperRight p) = diskRead .lowerRight p := by
  have hr := Real.sqrt_pos.2 (ry_upper_pos hp)
  rw [diskRead_upper, diskRead_right, upperRight_polar hr, rx_upper]
  have he : Real.sqrt (widthY - (Real.sqrt (ry .upperRight p))^2) =
      Real.sqrt (ry .lowerRight p) := by
    rw [Real.sq_sqrt (ry_nonneg _ _), ry_upper]
    congr 1
    ring
  rw [he]
  simp

theorem diskRead_leftUpper (p : CutOrbit) (hl : p ∈ CellPreimage .lowerLeft)
    (hu : p ∈ CellPreimage .upperRight) :
    leftUpper (diskRead .lowerLeft p) = diskRead .upperRight p := by
  change rightUpper (leftRight (diskRead .lowerLeft p)) = _
  have hr := middle_of_left_upper hl hu
  rw [diskRead_leftRight p hr, diskRead_rightUpper p hu]

theorem diskRead_upperLeft (p : CutOrbit) (hl : p ∈ CellPreimage .lowerLeft)
    (hu : p ∈ CellPreimage .upperRight) :
    upperLeft (diskRead .upperRight p) = diskRead .lowerLeft p := by
  change rightLeft (upperRight (diskRead .upperRight p)) = _
  have hr := middle_of_left_upper hl hu
  rw [diskRead_upperRight p hr, diskRead_rightLeft p hl]

#print axioms diskRead_leftRight
#print axioms diskRead_rightUpper
#print axioms diskRead_leftUpper
#print axioms diskRead_upperLeft
end
end ChenTeo.DiskGluing
