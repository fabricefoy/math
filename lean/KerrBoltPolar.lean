import KerrBoltAnalytic

open KKM KKM.Kerr KKM.KerrQuotient
open scoped Topology

namespace KKM.KerrBolt

set_option maxHeartbeats 8000000

def polarPoint (ρ c s x ψ : ℝ) : X := ![ρ*c, ρ*s, x, ψ]
def polarVel (ρ c s dρ dτ dx dψ : ℝ) : X :=
  ![c*dρ-ρ*s*dτ, s*dρ+ρ*c*dτ, dx, dψ]

theorem polar_point_radius (ρ c s x ψ : ℝ) (h : c*c+s*s=1) :
    radiusSq (polarPoint ρ c s x ψ) = ρ^2 := by
  unfold radiusSq polarPoint
  simp
  nlinarith only [h]

theorem polar_pair (ρ c s x ψ dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (h : c*c+s*s=1) :
    cartPair (polarPoint ρ c s x ψ) (polarVel ρ c s dρ dτ dx dψ)
      (polarVel ρ c s eρ eτ ex eψ) =
      (C (ρ^2) (1-x*x) + ρ^2 * G (ρ^2) (1-x*x)) * dρ * eρ +
      ρ^2 * C (ρ^2) (1-x*x) * dτ * eτ +
      ρ^2 * D (ρ^2) (1-x*x) * (dτ*eψ+dψ*eτ) +
      E (ρ^2) (1-x*x) * dψ * eψ + F (ρ^2) (1-x*x) * dx * ex := by
  have hz := polar_point_radius ρ c s x ψ h
  have hb : band (polarPoint ρ c s x ψ) = 1-x*x := rfl
  have hu (dρ dτ dx dψ : ℝ) :
      (polarPoint ρ c s x ψ) 0 * (polarVel ρ c s dρ dτ dx dψ) 0 +
        (polarPoint ρ c s x ψ) 1 * (polarVel ρ c s dρ dτ dx dψ) 1 = ρ*dρ := by
    simp [polarPoint, polarVel]
    linear_combination ρ*dρ*h
  have hw (dρ dτ dx dψ : ℝ) :
      (polarPoint ρ c s x ψ) 0 * (polarVel ρ c s dρ dτ dx dψ) 1 -
        (polarPoint ρ c s x ψ) 1 * (polarVel ρ c s dρ dτ dx dψ) 0 = ρ^2*dτ := by
    simp [polarPoint, polarVel]
    linear_combination ρ^2*dτ*h
  have hd : (polarVel ρ c s dρ dτ dx dψ) 0 * (polarVel ρ c s eρ eτ ex eψ) 0 +
      (polarVel ρ c s dρ dτ dx dψ) 1 * (polarVel ρ c s eρ eτ ex eψ) 1 =
        dρ*eρ + ρ^2*dτ*eτ := by
    simp [polarVel]
    linear_combination (dρ*eρ+ρ^2*dτ*eτ)*h
  unfold cartPair
  rw [hz, hb, hd, hu, hu, hw, hw]
  simp [polarVel, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three]
  <;> ring

/-- The same coordinate change in the punctured normal plane. -/
noncomputable def blPoint (ρ τ x ψ : ℝ) : X :=
  ![τ/rate, rPlus+ρ^2, x, ψ-twist*(τ/rate)]
noncomputable def blVel (ρ dρ dτ dx dψ : ℝ) : X :=
  ![dτ/rate, 2*ρ*dρ, dx, dψ-twist*(dτ/rate)]

theorem Q_radial (z : ℝ) : Q z = (rPlus+z)*(rPlus+z)-a*a := by
  unfold Q slope boltQ a
  ring

theorem delta_radial (z : ℝ) :
    Q z - 2*(rPlus+z) = z*(gap+z) := by
  unfold Q slope gap
  rw [boltQ_eq]
  ring

theorem twist_eq : twist = a / boltQ := rfl

theorem first_form (z b dτ dψ : ℝ) :
    dτ/rate - a*b*(dψ-twist*(dτ/rate)) = (2*S0 b/gap)*dτ - a*b*dψ := by
  rw [rate_eq, twist_eq]
  unfold S0
  field_simp [q_pos.ne', gap_pos.ne']
  ring

theorem second_form (z dτ dψ : ℝ) :
    a*(dτ/rate) + Q z * (dψ-twist*(dτ/rate)) =
      -(2*a*z*slope z/gap)*dτ + Q z*dψ := by
  rw [rate_eq, twist_eq]
  unfold Q
  field_simp [q_pos.ne', gap_pos.ne']
  ring

theorem angular_polar (z b dτ dψ eτ eψ : ℝ) (hs : S z b ≠ 0) :
    (z*(gap+z) / S z b) * ((2*S0 b/gap)*dτ - a*b*dψ) *
        ((2*S0 b/gap)*eτ - a*b*eψ) +
      (b / S z b) * (-(2*a*z*slope z/gap)*dτ + Q z*dψ) *
        (-(2*a*z*slope z/gap)*eτ + Q z*eψ) =
      z*C z b*dτ*eτ + z*D z b*(dτ*eψ+dψ*eτ) + E z b*dψ*eψ := by
  unfold C D E
  field_simp [hs, gap_pos.ne']
  ring

theorem polar_algebra (ρ b dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (hρ : ρ ≠ 0) (hb : b ≠ 0) (hs : S (ρ^2) b ≠ 0) (hh : gap+ρ^2 ≠ 0) :
    let z := ρ^2
    (z*(gap+z) / S z b) * ((2*S0 b/gap)*dτ - a*b*dψ) *
        ((2*S0 b/gap)*eτ - a*b*eψ) +
      (b / S z b) * (-(2*a*z*slope z/gap)*dτ + Q z*dψ) *
        (-(2*a*z*slope z/gap)*eτ + Q z*eψ) +
      (S z b / (z*(gap+z))) * (2*ρ*dρ) * (2*ρ*eρ) + (S z b/b)*dx*ex =
    (4*S z b/(gap+z))*dρ*eρ + z*C z b*dτ*eτ +
      z*D z b*(dτ*eψ+dψ*eτ) + E z b*dψ*eψ + F z b*dx*ex := by
  dsimp only
  have hr : S (ρ^2) b / (ρ^2*(gap+ρ^2)) * (2*ρ*dρ) * (2*ρ*eρ) =
      (4*S (ρ^2) b/(gap+ρ^2))*dρ*eρ := by
    field_simp [hs, hh, hρ]
    ring
  have ha := angular_polar (ρ^2) b dτ dψ eτ eψ hs
  unfold F
  linear_combination ha + hr

theorem blPair_polar (ρ τ x ψ dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (hρ : ρ ≠ 0) (hb : 1-x*x ≠ 0) (hs : S (ρ^2) (1-x*x) ≠ 0)
    (hh : gap+ρ^2 ≠ 0) :
    blPair (blPoint ρ τ x ψ) (blVel ρ dρ dτ dx dψ) (blVel ρ eρ eτ ex eψ) =
      (4*S (ρ^2) (1-x*x)/(gap+ρ^2))*dρ*eρ + ρ^2*C (ρ^2) (1-x*x)*dτ*eτ +
      ρ^2*D (ρ^2) (1-x*x)*(dτ*eψ+dψ*eτ) + E (ρ^2) (1-x*x)*dψ*eψ +
      F (ρ^2) (1-x*x)*dx*ex := by
  let b := 1-x*x
  let z := ρ^2
  have hq : (rPlus+z)*(rPlus+z)-a*a = Q z := (Q_radial z).symm
  have hd : Q z - 2*(rPlus+z) = z*(gap+z) := delta_radial z
  change (let q := (rPlus+z)*(rPlus+z)-a*a
          let d := q-2*(rPlus+z)
          let s := q+a*a*b
          d/s * (dτ/rate-a*b*(dψ-twist*(dτ/rate))) *
            (eτ/rate-a*b*(eψ-twist*(eτ/rate))) +
          b/s * (a*(dτ/rate)+q*(dψ-twist*(dτ/rate))) *
            (a*(eτ/rate)+q*(eψ-twist*(eτ/rate))) +
          s/d * (2*ρ*dρ) * (2*ρ*eρ) + s/b * dx * ex) = _
  dsimp only
  rw [hq, hd, first_form z b dτ dψ, first_form z b eτ eψ,
    second_form z dτ dψ, second_form z eτ eψ]
  change _ = (4*S z b/(gap+z))*dρ*eρ + z*C z b*dτ*eτ +
    z*D z b*(dτ*eψ+dψ*eτ) + E z b*dψ*eψ + F z b*dx*ex
  exact polar_algebra ρ b dρ dτ dx dψ eρ eτ ex eψ hρ hb hs hh

/-- Equality of the extended metric and the exterior Kerr metric on the
polar overlap, including mixed tangent directions. -/
theorem cartesian_extension_agrees (ρ τ x ψ dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (hρ : ρ ≠ 0) (hb : 1-x*x ≠ 0)
    (hs : S (ρ^2) (1-x*x) ≠ 0) (hh : gap+ρ^2 ≠ 0) :
    cartPair (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) eρ eτ ex eψ) =
      blPair (blPoint ρ τ x ψ) (blVel ρ dρ dτ dx dψ) (blVel ρ eρ eτ ex eψ) := by
  have ht : Real.cos τ * Real.cos τ + Real.sin τ * Real.sin τ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq τ]
  rw [polar_pair _ _ _ _ _ _ _ _ _ _ _ _ _ ht, blPair_polar _ _ _ _ _ _ _ _ _ _ _ _
    hρ hb hs hh, radial_identity _ _ hs hh]

#print axioms polar_pair
#print axioms angular_polar
#print axioms polar_algebra
#print axioms cartesian_extension_agrees
end KKM.KerrBolt
