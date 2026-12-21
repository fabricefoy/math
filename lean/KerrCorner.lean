import KerrBoltOverlap

open KKM KKM.Kerr

namespace KKM.KerrBolt

set_option maxHeartbeats 8000000

/-- Coefficients for Cartesian coordinates in the second collapsing plane.
Here b=U²+V², and ψ is its polar angle. -/
noncomputable def J (z b : ℝ) : ℝ :=
  (z*(gap+z)*(a*a)*b + (Q z)^2) / S z b
noncomputable def K (z b : ℝ) : ℝ :=
  ((Q z)^2 + (a*a)*(2*Q z-z*(gap+z)) +
    b*(a*a)*((a*a)+z*(gap+z))) / ((1-b)*S z b)
noncomputable def L (z b : ℝ) : ℝ :=
  -2*a*((gap+z)*S0 b + slope z*Q z) / (S z b * gap)

theorem E_eq (z b : ℝ) : E z b = b * J z b := by
  unfold E J
  ring

theorem D_eq (z b : ℝ) : D z b = b * L z b := by
  unfold D L
  ring

theorem second_radial_identity (z b : ℝ) (hs : S z b ≠ 0) (hb : 1-b ≠ 0) :
    J z b + b*K z b = S z b/(1-b) := by
  unfold J K
  field_simp [hs, hb]
  unfold S
  ring

def bSq (p : X) : ℝ := p 2*p 2 + p 3*p 3
def rDot (p m : X) : ℝ := p 2*m 2 + p 3*m 3
def rWedge (p m : X) : ℝ := p 2*m 3 - p 3*m 2
def tDot (p m : X) : ℝ := p 0*m 0 + p 1*m 1
def tWedge (p m : X) : ℝ := p 0*m 1 - p 1*m 0

/-- Polar singularities have been cancelled in both planes. -/
noncomputable def cornerPair (p m n : X) : ℝ :=
  let z := radiusSq p
  let b := bSq p
  C z b * (m 0*n 0 + m 1*n 1) +
  G z b * tDot p m * tDot p n +
  L z b * (tWedge p m * rWedge p n + rWedge p m * tWedge p n) +
  J z b * (m 2*n 2 + m 3*n 3) +
  K z b * rDot p m * rDot p n

theorem second_lagrange (p m n : X) :
    bSq p * (m 2*n 2 + m 3*n 3) =
      rDot p m*rDot p n + rWedge p m*rWedge p n := by
  unfold bSq rDot rWedge
  ring

def cornerLift (p : X) (x ψ : ℝ) : X := ![p 0, p 1, x, ψ]
noncomputable def cornerTangent (p m : X) (x : ℝ) : X :=
  ![m 0, m 1, -(rDot p m)/x, rWedge p m / bSq p]

/-- The two-dimensional radial/angular decomposition at the second axis. -/
theorem second_pair_identity (p m n : X) (x : ℝ) (hx : x ≠ 0)
    (hb : bSq p ≠ 0) (hxb : x*x = 1-bSq p) (hs : S (radiusSq p) (bSq p) ≠ 0) :
    E (radiusSq p) (bSq p) * (rWedge p m / bSq p) * (rWedge p n / bSq p) +
      F (radiusSq p) (bSq p) * (-(rDot p m)/x) * (-(rDot p n)/x) =
      J (radiusSq p) (bSq p) * (m 2*n 2 + m 3*n 3) +
        K (radiusSq p) (bSq p) * rDot p m * rDot p n := by
  let b := bSq p
  let z := radiusSq p
  have he : E z b = b * J z b := E_eq z b
  have hf : F z b = S z b / b := rfl
  have hk : J z b + b*K z b = S z b/(1-b) :=
    second_radial_identity z b hs (by rw [← hxb]; exact mul_ne_zero hx hx)
  have hk' : (J z b + b*K z b)*(x*x) = S z b := by
    rw [hxb, hk]
    exact div_mul_cancel₀ _ (by rw [← hxb]; exact mul_ne_zero hx hx)
  change E z b * (rWedge p m / b) * (rWedge p n / b) +
    F z b * (-(rDot p m)/x) * (-(rDot p n)/x) =
    J z b * (m 2*n 2 + m 3*n 3) + K z b * rDot p m * rDot p n
  have hb' : b ≠ 0 := hb
  calc
    _ = (J z b * (rWedge p m) * (rWedge p n) +
        (J z b + b*K z b) * rDot p m * rDot p n) / b := by
          rw [he, hf, ← hk']
          field_simp [hb', hx]
          ring
    _ = _ := by
      have hl := second_lagrange p m n
      change b * (m 2*n 2 + m 3*n 3) = _ at hl
      field_simp [hb']
      linear_combination -(J z b) * hl

/-- The double Cartesian expression agrees with the bolt expression on
the punctured axis overlap, for both tangent arguments. -/
theorem corner_agrees (p m n : X) (x ψ : ℝ) (hx : x ≠ 0) (hb : bSq p ≠ 0)
    (hxb : x*x = 1-bSq p) (hs : S (radiusSq p) (bSq p) ≠ 0) :
    cartPair (cornerLift p x ψ) (cornerTangent p m x) (cornerTangent p n x) =
      cornerPair p m n := by
  have hz : radiusSq (cornerLift p x ψ) = radiusSq p := rfl
  have hband : band (cornerLift p x ψ) = bSq p := by
    change 1-x*x = bSq p
    linarith
  have hD := D_eq (radiusSq p) (bSq p)
  have hsecond := second_pair_identity p m n x hx hb hxb hs
  unfold cartPair
  rw [hz, hband]
  change C _ _ * _ + G _ _ * _ * _ + D _ _ *
    ((p 0*m 1-p 1*m 0)*(rWedge p n / bSq p) +
      (rWedge p m / bSq p)*(p 0*n 1-p 1*n 0)) +
      E _ _ * (rWedge p m / bSq p) * (rWedge p n / bSq p) +
      F _ _ * (-(rDot p m)/x) * (-(rDot p n)/x) = _
  have hcross : D (radiusSq p) (bSq p) *
      ((p 0*m 1-p 1*m 0)*(rWedge p n / bSq p) +
        (rWedge p m / bSq p)*(p 0*n 1-p 1*n 0)) =
      L (radiusSq p) (bSq p) *
        ((p 0*m 1-p 1*m 0)*rWedge p n + rWedge p m*(p 0*n 1-p 1*n 0)) := by
    rw [hD]
    field_simp [hb]
    ring
  rw [hcross]
  unfold cornerPair tDot tWedge
  simp only [cornerLift, cornerTangent, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hsecond

#print axioms second_radial_identity
#print axioms second_pair_identity
#print axioms corner_agrees

end KKM.KerrBolt
