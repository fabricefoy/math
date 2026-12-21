import ChenTeoRodOneCoefficients

noncomputable section
namespace ChenTeo.PolarExtension.RodOne

def xx (x : ℝ) := (x+1)*L x
def k (y : ℝ) := y+39/25
def T (x y : ℝ) := -(H x y * xx x * ly y) / ((x-y)^3 * F x y)
def fV (x y : ℝ) :=
  (xx x * quotientAngular y - ly y*(b*x^2+d*q x)) / F x y
def fU (x y : ℝ) := a+c*(G x y/F x y)
def AA (x y : ℝ) := k y * fiber x y * (fV x y)^2 + T x y*d^2
def CC (x y : ℝ) := fiber x y*fV x y*fU x y + T x y*d*c
def EE (x y : ℝ) := fiber x y*(fU x y)^2+k y*T x y*c^2
def DD (x y : ℝ) := H x y / ((x-y)^3 * xx x)
def RR (x y : ℝ) := -4*H x y / ((x-y)^3 * ly y)
def BB (x y : ℝ) :=
  H x y / ((x-y)^3 * ly y * F x y) *
    (xx x * quotientRadial y + 4*x^2*ly y) - fiber x y*(fV x y)^2

theorem angular_identity {x y : ℝ} (hf : F x y ≠ 0) :
    b+d*(G x y/F x y) = k y*fV x y := by
  calc
    _ = (b*F x y+d*G x y) / F x y := by field_simp <;> ring
    _ = _ := by rw [angular_factor]; unfold fV k xx; ring


theorem radial_identity {x y : ℝ} (hs : x-y ≠ 0)
    (hl : ly y ≠ 0) (hf : F x y ≠ 0) :
    AA x y+k y*BB x y = RR x y := by
  have h := radial_factor x y
  have he : RR x y - T x y*d^2 =
      H x y / ((x-y)^3 * ly y * F x y) *
        (-4*F x y+xx x*(ly y)^2*d^2) := by
    unfold RR T
    field_simp [hs,hl,hf]
    ring
  have h' : -4*F x y+xx x*(ly y)^2*d^2 =
      k y*(xx x*quotientRadial y+4*x^2*ly y) := h
  rw [h'] at he
  unfold AA BB
  calc
    _ = T x y*d^2 + H x y / ((x-y)^3 * ly y * F x y) *
      (k y*(xx x*quotientRadial y+4*x^2*ly y)) := by ring
    _ = RR x y := by rw [← he]; ring

theorem axis_positive {x : ℝ} (hy : k (-39/25) = 0)
    (hh : 0 < H x (-39/25)) (hs : 0 < x-(-39/25))
    (hx : 0 < xx x) (hf : 0 < F x (-39/25))
    (hl : ly (-39/25) < 0) (hu : fU x (-39/25) ≠ 0) :
    0 < AA x (-39/25) ∧ 0 < DD x (-39/25) ∧ 0 < EE x (-39/25) := by
  have ht : 0 < T x (-39/25) := by
    unfold T
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hh hx) hl))
      (mul_pos (pow_pos hs _) hf)
  have hfi : 0 < fiber x (-39/25) := div_pos hf (mul_pos hh hs)
  have hd : d ≠ 0 := by norm_num [d]
  refine ⟨?_, ?_, ?_⟩
  · unfold AA
    rw [hy]
    simpa using mul_pos ht (sq_pos_of_ne_zero hd)
  · exact div_pos hh (mul_pos (pow_pos hs _) hx)
  · unfold EE
    rw [hy]
    simpa using mul_pos hfi (sq_pos_of_ne_zero hu)

def xyOne (z : KKM.Kerr.X) : ℝ × ℝ := (z 2, -39/25+z 0^2+z 1^2)

def pairOne (z v w : KKM.Kerr.X) : ℝ :=
  let x := (xyOne z).1
  let y := (xyOne z).2
  AA x y * (v 0*w 0+v 1*w 1) +
    BB x y * (z 0*v 0+z 1*v 1)*(z 0*w 0+z 1*w 1) +
    CC x y * ((z 0*v 1-z 1*v 0)*w 3+(z 0*w 1-z 1*w 0)*v 3) +
    DD x y*v 2*w 2 + EE x y*v 3*w 3

theorem pairOne_positive {z v : KKM.Kerr.X}
    (ha : 0 < AA (xyOne z).1 (xyOne z).2)
    (hd : 0 < DD (xyOne z).1 (xyOne z).2)
    (he : 0 < EE (xyOne z).1 (xyOne z).2)
    (hr : 0 < AA (xyOne z).1 (xyOne z).2 +
      (z 0^2+z 1^2)*BB (xyOne z).1 (xyOne z).2)
    (hs : 0 < AA (xyOne z).1 (xyOne z).2 * EE (xyOne z).1 (xyOne z).2 -
      (z 0^2+z 1^2)*CC (xyOne z).1 (xyOne z).2 ^ 2)
    (hv : v ≠ 0) : 0 < pairOne z v v := by
  have hn : ¬ (v 0=0 ∧ v 1=0 ∧ v 2=0 ∧ v 3=0) := by
    rintro ⟨h₀,h₁,h₂,h₃⟩
    apply hv
    funext i
    fin_cases i <;> assumption
  have h := form_positive ha hd he hr hs hn
  unfold form at h
  unfold pairOne
  convert h using 1
  ring

#print axioms pairOne_positive
#print axioms axis_positive
#print axioms angular_identity
#print axioms radial_identity
end ChenTeo.PolarExtension.RodOne
