import KerrBoltMetric

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

set_option maxHeartbeats 8000000

/-- The two sides of the polar coordinate change, parametrized by an affine
line in the polar variables. -/
noncomputable def cartCurve (ρ τ x ψ dρ dτ dx dψ t : ℝ) : X :=
  polarPoint (ρ+t*dρ) (Real.cos (τ+t*dτ)) (Real.sin (τ+t*dτ))
    (x+t*dx) (ψ+t*dψ)

noncomputable def blCurve (ρ τ x ψ dρ dτ dx dψ t : ℝ) : X :=
  blPoint (ρ+t*dρ) (τ+t*dτ) (x+t*dx) (ψ+t*dψ)

theorem cartCurve_deriv (ρ τ x ψ dρ dτ dx dψ : ℝ) :
    HasDerivAt (cartCurve ρ τ x ψ dρ dτ dx dψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ) 0 := by
  have hρ : HasDerivAt (fun t : ℝ => ρ+t*dρ) dρ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dρ |>.const_add ρ
  have hτ : HasDerivAt (fun t : ℝ => τ+t*dτ) dτ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dτ |>.const_add τ
  have hx : HasDerivAt (fun t : ℝ => x+t*dx) dx 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dx |>.const_add x
  have hp : HasDerivAt (fun t : ℝ => ψ+t*dψ) dψ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dψ |>.const_add ψ
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [cartCurve, polarPoint, polarVel, sub_eq_add_neg, mul_assoc, mul_comm,
      mul_left_comm, add_comm] using hρ.mul hτ.cos
  · simpa [cartCurve, polarPoint, polarVel, mul_assoc, mul_comm, mul_left_comm,
      add_comm] using hρ.mul hτ.sin
  · simpa [cartCurve, polarPoint, polarVel] using hx
  · simpa [cartCurve, polarPoint, polarVel] using hp

theorem blCurve_deriv (ρ τ x ψ dρ dτ dx dψ : ℝ) :
    HasDerivAt (blCurve ρ τ x ψ dρ dτ dx dψ) (blVel ρ dρ dτ dx dψ) 0 := by
  have hρ : HasDerivAt (fun t : ℝ => ρ+t*dρ) dρ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dρ |>.const_add ρ
  have hτ : HasDerivAt (fun t : ℝ => τ+t*dτ) dτ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dτ |>.const_add τ
  have hx : HasDerivAt (fun t : ℝ => x+t*dx) dx 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dx |>.const_add x
  have hp : HasDerivAt (fun t : ℝ => ψ+t*dψ) dψ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dψ |>.const_add ψ
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [blCurve, blPoint, blVel] using hτ.div_const rate
  · have hs : HasDerivAt (fun t : ℝ => rPlus + (ρ+t*dρ)^2) (2*ρ*dρ) 0 := by
      have hh := (hρ.pow 2).const_add rPlus
      simpa only [Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub,
        pow_one] using hh
    simpa [blCurve, blPoint, blVel, mul_assoc] using hs
  · simpa [blCurve, blPoint, blVel] using hx
  · simpa [blCurve, blPoint, blVel, mul_assoc] using hp.sub ((hτ.div_const rate).const_mul twist)

theorem metric_on_overlap (ρ τ x ψ dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (hρ : ρ ≠ 0) (hb : 0 < 1-x*x) :
    cartConnection.g (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) eρ eτ ex eψ) =
    blPair (blPoint ρ τ x ψ) (blVel ρ dρ dτ dx dψ) (blVel ρ eρ eτ ex eψ) := by
  rw [cartConnection_pair]
  exact cartesian_extension_agrees _ _ _ _ _ _ _ _ _ _ _ _ hρ hb.ne'
    (S_pos _ _ (sq_nonneg _) hb).ne' (add_pos_of_pos_of_nonneg gap_pos (sq_nonneg _)).ne'

#print axioms cartCurve_deriv
#print axioms blCurve_deriv
#print axioms metric_on_overlap

end KKM.KerrBolt
