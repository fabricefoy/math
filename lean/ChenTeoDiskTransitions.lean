import ChenTeoRodChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped Topology
namespace ChenTeo.DiskTransitions
noncomputable section
open ChenTeo.RodChart

abbrev L := ℤ × ℤ
def r0 : L := (1,0)
def r1 : L := (0,1)
def r2 : L := (1,-1)
def r3 : L := r0
def det (a b : L) := a.1*b.2-a.2*b.1

theorem determinants : det r0 r1 = 1 ∧ det r2 r1 = 1 ∧ det r2 r3 = 1 ∧
    det r0 r3 = 0 := by decide

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def basis01 : Mat := !![1,0; 0,1]
def basis21 : Mat := !![1,0; -1,1]
def basis23 : Mat := !![1,1; -1,0]
def change21 : Mat := !![1,0; 1,1]
def undo21 : Mat := !![1,0; -1,1]
def change23 : Mat := !![1,-1; 0,1]
def undo23 : Mat := !![1,1; 0,1]

theorem basis_matrices :
    basis21 * change21 = basis01 ∧ basis23 * change23 = basis21 ∧
    undo21 * change21 = 1 ∧ change21 * undo21 = 1 ∧
    undo23 * change23 = 1 ∧ change23 * undo23 = 1 := by decide

-- Coordinate changes for the ordered bases (r0,r1), (r2,r1), (r2,r3).
def to21 (p : ℝ × ℝ) : ℝ × ℝ := (p.1,p.1+p.2)
def to23 (p : ℝ × ℝ) : ℝ × ℝ := (p.1-p.2,p.2)
def from21 (p : ℝ × ℝ) : ℝ × ℝ := (p.1,p.2-p.1)
def from23 (p : ℝ × ℝ) : ℝ × ℝ := (p.1+p.2,p.2)

theorem inverse_changes (p : ℝ × ℝ) :
    from21 (to21 p) = p ∧ to21 (from21 p) = p ∧
    from23 (to23 p) = p ∧ to23 (from23 p) = p := by
  rcases p with ⟨a,b⟩
  simp only [from21,to21,from23,to23,Prod.mk.injEq]
  constructor
  · constructor <;> ring
  constructor
  · constructor <;> ring
  constructor <;> constructor <;> ring

theorem composed_lift (a b : ℝ) :
    to23 (to21 (a,b)) = (-b,a+b) := by
  simp [to23,to21]

/-- Recenter the positive radial coordinate on the shared edge. -/
noncomputable def recenter (width r : ℝ) : ℝ := Real.sqrt (width-r^2)

theorem recenter_square {w r : ℝ} (h : r^2 ≤ w) :
    (recenter w r)^2 = w-r^2 := Real.sq_sqrt (sub_nonneg.mpr h)

theorem recenter_smooth {w r : ℝ} (h : r^2 < w) :
    ContDiffAt ℝ ⊤ (recenter w) r := by
  exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
    (ne_of_gt (sub_pos.mpr h))

theorem shared_widths :
    ((-65/72 : ℝ)-(-1)) = 7/72 ∧ ((-1 : ℝ)-(-39/25)) = 14/25 := by norm_num

def physical (p : ℝ × ℝ) : ℝ × ℝ :=
  ((rod₀.1 : ℝ)*p.1+(rod₁.1 : ℝ)*p.2,
   (rod₀.2 : ℝ)*p.1+(rod₁.2 : ℝ)*p.2)
def physical21 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((rod₂.1 : ℝ)*p.1+(rod₁.1 : ℝ)*p.2,
   (rod₂.2 : ℝ)*p.1+(rod₁.2 : ℝ)*p.2)
def physical23 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((rod₂.1 : ℝ)*p.1+(rod₃.1 : ℝ)*p.2,
   (rod₂.2 : ℝ)*p.1+(rod₃.2 : ℝ)*p.2)

theorem physical_changes (p : ℝ × ℝ) :
    physical21 (to21 p) = physical p ∧ physical23 (to23 p) = physical21 p := by
  obtain ⟨h2,h3,_⟩ := rod_relations
  simp only [physical21,physical23,physical,to21,to23,h2,h3,
    Rat.cast_sub,Prod.mk.injEq]
  constructor <;> constructor <;> ring

def circle21 (p : Circle × Circle) : Circle × Circle := (p.1,p.1*p.2)
def circle23 (p : Circle × Circle) : Circle × Circle := (p.1/p.2,p.2)

theorem lifts (a b : ℝ) :
    circle21 (Circle.exp a, Circle.exp b) = (Circle.exp a, Circle.exp (a+b)) ∧
    circle23 (Circle.exp a, Circle.exp b) = (Circle.exp (a-b), Circle.exp b) := by
  simp [circle21,circle23, Circle.exp_add, sub_eq_add_neg, Circle.exp_neg, div_eq_mul_inv]

theorem period_lift (a : ℝ) (n : ℤ) :
    Circle.exp (a+(n : ℝ)*(2*Real.pi)) = Circle.exp a := by
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The common r1 disk changes its angle by the surviving r0 angle. -/
noncomputable def twistSecond : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (p.1, (p.1 : ℂ)*p.2)
  invFun p := (p.1, ((p.1⁻¹ : Circle) : ℂ)*p.2)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The common r2 disk changes its angle by minus the surviving r1 angle. -/
noncomputable def twistFirst : ℂ × Circle ≃ₜ ℂ × Circle where
  toFun p := (((p.2⁻¹ : Circle) : ℂ)*p.1,p.2)
  invFun p := ((p.2 : ℂ)*p.1,p.2)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem twistSecond_lift (a b : ℝ) (z : ℂ) :
    twistSecond (Circle.exp a, (Circle.exp b : ℂ)*z) =
      (Circle.exp a, (Circle.exp (a+b) : ℂ)*z) := by
  simp [twistSecond, Circle.exp_add, mul_assoc]

theorem twistFirst_lift (a b : ℝ) (z : ℂ) :
    twistFirst ((Circle.exp a : ℂ)*z, Circle.exp b) =
      ((Circle.exp (a-b) : ℂ)*z, Circle.exp b) := by
  simp [twistFirst, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, mul_assoc,
    mul_comm, mul_left_comm]

-- Smooth in Cartesian disk coordinates and in any real angle lift,
-- including at the center of the disk.
theorem smooth_second_lift :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ => ((Circle.exp p.1 : ℂ)*p.2,p.1)) := by
  simp only [Circle.coe_exp]
  have h : ContDiff ℝ ⊤ (fun p : ℝ × ℂ => (p.1 : ℂ)*Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  exact ((h.cexp.mul contDiff_snd).prodMk contDiff_fst)

theorem smooth_first_lift :
    ContDiff ℝ ⊤ (fun p : ℂ × ℝ => (((Circle.exp (-p.2) : Circle) : ℂ)*p.1,p.2)) := by
  simp only [Circle.coe_exp]
  have h : ContDiff ℝ ⊤ (fun p : ℂ × ℝ => ((-p.2 : ℝ) : ℂ)*Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd.neg).mul contDiff_const
  exact ((h.cexp.mul contDiff_fst).prodMk contDiff_snd)

theorem smooth_second_inverse_lift :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ => (((Circle.exp (-p.1)) : ℂ)*p.2,p.1)) := by
  have h : ContDiff ℝ ⊤ (fun p : ℝ × ℂ => ((-p.1 : ℝ) : ℂ)*Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg).mul contDiff_const
  simp only [Circle.coe_exp]
  exact ((h.cexp.mul contDiff_snd).prodMk contDiff_fst)

theorem smooth_first_inverse_lift :
    ContDiff ℝ ⊤ (fun p : ℂ × ℝ => (((Circle.exp p.2) : ℂ)*p.1,p.2)) := by
  have h : ContDiff ℝ ⊤ (fun p : ℂ × ℝ => (p.2 : ℂ)*Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
  simp only [Circle.coe_exp]
  exact ((h.cexp.mul contDiff_fst).prodMk contDiff_snd)

theorem axis_fixed (u : Circle) :
    twistSecond (u,0) = (u,0) ∧ twistFirst (0,u) = (0,u) := by
  simp [twistSecond,twistFirst]

#print axioms determinants
#print axioms basis_matrices
#print axioms composed_lift
#print axioms recenter_square
#print axioms recenter_smooth
#print axioms shared_widths
#print axioms inverse_changes
#print axioms physical_changes
#print axioms lifts
#print axioms period_lift
#print axioms twistSecond_lift
#print axioms twistFirst_lift
#print axioms smooth_second_lift
#print axioms smooth_first_lift
#print axioms smooth_second_inverse_lift
#print axioms smooth_first_inverse_lift
#print axioms axis_fixed
end
end ChenTeo.DiskTransitions
