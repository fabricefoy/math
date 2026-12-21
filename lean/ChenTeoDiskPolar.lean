import ChenTeoDiskAnalytic

open Set Filter
open scoped Topology
open ChenTeo.CollapsedOrbit
namespace ChenTeo.DiskGluing
noncomputable section

def diskPoint (r : ℝ) (a : Circle) : ℂ := (r : ℂ)*(a : ℂ)

theorem norm_diskPoint {r : ℝ} (hr : 0 ≤ r) (a : Circle) : ‖diskPoint r a‖ = r := by
  simp [diskPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Circle.norm_coe]

theorem unit_diskPoint {r : ℝ} (hr : 0 < r) (a : Circle) :
    unit (diskPoint r a) = (a : ℂ) ∧ unitInv (diskPoint r a) = (↑a : ℂ)⁻¹ := by
  have hn := norm_diskPoint hr.le a
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · unfold unit
    rw [hn]
    unfold diskPoint
    field_simp [hr']
  · unfold unitInv
    rw [hn]
    unfold diskPoint
    field_simp [hr', Circle.coe_ne_zero]

theorem flip_diskPoint (d : ℝ) {r : ℝ} (hr : 0 < r) (a : Circle) :
    flip d (diskPoint r a) = diskPoint (Real.sqrt (d-r^2)) a := by
  unfold flip
  rw [norm_diskPoint hr.le, (unit_diskPoint hr a).1]
  rfl

theorem leftRight_polar {r s : ℝ} (hr : 0 < r) (a b : Circle) :
    leftRight (diskPoint r a, diskPoint s b) =
      (diskPoint (Real.sqrt (widthX-r^2)) a, diskPoint s (a*b)) := by
  apply Prod.ext
  · exact flip_diskPoint _ hr _
  · change unit (diskPoint r a) * diskPoint s b = _
    rw [(unit_diskPoint hr a).1]
    simp only [diskPoint, Circle.coe_mul]
    ring

theorem rightLeft_polar {r s : ℝ} (hr : 0 < r) (a b : Circle) :
    rightLeft (diskPoint r a, diskPoint s b) =
      (diskPoint (Real.sqrt (widthX-r^2)) a, diskPoint s (a⁻¹*b)) := by
  apply Prod.ext
  · exact flip_diskPoint _ hr _
  · change unitInv (diskPoint r a) * diskPoint s b = _
    rw [(unit_diskPoint hr a).2]
    simp only [diskPoint, Circle.coe_mul, Circle.coe_inv]
    ring

theorem rightUpper_polar {r s : ℝ} (hs : 0 < s) (a b : Circle) :
    rightUpper (diskPoint r a, diskPoint s b) =
      (diskPoint r (b⁻¹*a), diskPoint (Real.sqrt (widthY-s^2)) b) := by
  apply Prod.ext
  · change unitInv (diskPoint s b) * diskPoint r a = _
    rw [(unit_diskPoint hs b).2]
    simp only [diskPoint, Circle.coe_mul, Circle.coe_inv]
    ring
  · exact flip_diskPoint _ hs _

theorem upperRight_polar {r s : ℝ} (hs : 0 < s) (a b : Circle) :
    upperRight (diskPoint r a, diskPoint s b) =
      (diskPoint r (b*a), diskPoint (Real.sqrt (widthY-s^2)) b) := by
  apply Prod.ext
  · change unit (diskPoint s b) * diskPoint r a = _
    rw [(unit_diskPoint hs b).1]
    simp only [diskPoint, Circle.coe_mul]
    ring
  · exact flip_diskPoint _ hs _

def leftUpper : ℂ × ℂ → ℂ × ℂ := rightUpper ∘ leftRight
def upperLeft : ℂ × ℂ → ℂ × ℂ := rightLeft ∘ upperRight

theorem leftUpper_polar {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (a b : Circle) :
    leftUpper (diskPoint r a, diskPoint s b) =
      (diskPoint (Real.sqrt (widthX-r^2)) b⁻¹,
       diskPoint (Real.sqrt (widthY-s^2)) (a*b)) := by
  unfold leftUpper
  rw [Function.comp_apply, leftRight_polar hr, rightUpper_polar hs]
  have he : (a*b)⁻¹*a = b⁻¹ := by simp [mul_comm, mul_left_comm, mul_assoc]
  rw [he]

theorem upperLeft_polar {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (a b : Circle) :
    upperLeft (diskPoint r a, diskPoint s b) =
      (diskPoint (Real.sqrt (widthX-r^2)) (a*b),
       diskPoint (Real.sqrt (widthY-s^2)) a⁻¹) := by
  unfold upperLeft
  rw [Function.comp_apply, upperRight_polar hs, rightLeft_polar hr]
  have he : (b*a)⁻¹*b = a⁻¹ := by simp [mul_comm, mul_left_comm, mul_assoc]
  rw [he, mul_comm b a]

theorem upperLeft_leftUpper (p : ℂ × ℂ)
    (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) (hX : ‖p.1‖^2 < widthX) (hY : ‖p.2‖^2 < widthY) :
    upperLeft (leftUpper p) = p := by
  have hn : unit p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm hx]; norm_num)
  have hy' : (leftRight p).2 ≠ 0 := mul_ne_zero hn hy
  have hY' : ‖(leftRight p).2‖^2 < widthY := by
    simpa [leftRight, norm_mul, unit_norm hx] using hY
  change rightLeft (upperRight (rightUpper (leftRight p))) = p
  rw [upperRight_rightUpper _ hy' hY', rightLeft_leftRight p hx hX]

theorem leftUpper_upperLeft (p : ℂ × ℂ)
    (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) (hX : ‖p.1‖^2 < widthX) (hY : ‖p.2‖^2 < widthY) :
    leftUpper (upperLeft p) = p := by
  have hn : unit p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm hy]; norm_num)
  have hx' : (upperRight p).1 ≠ 0 := mul_ne_zero hn hx
  have hX' : ‖(upperRight p).1‖^2 < widthX := by
    simpa [upperRight, norm_mul, unit_norm hy] using hX
  change rightUpper (leftRight (rightLeft (upperRight p))) = p
  rw [leftRight_rightLeft _ hx' hX', rightUpper_upperRight p hy hY]

#print axioms leftRight_polar
#print axioms rightUpper_polar
#print axioms leftUpper_polar
#print axioms upperLeft_leftUpper
#print axioms leftUpper_upperLeft
end
end ChenTeo.DiskGluing
