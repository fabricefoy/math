import KerrBoltQuotient

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

set_option maxHeartbeats 8000000

noncomputable def boltPush (t : ℝ) (m : X) : X :=
  ![Real.cos (rate*t)*m 0 - Real.sin (rate*t)*m 1,
    Real.sin (rate*t)*m 0 + Real.cos (rate*t)*m 1, m 2, m 3]

theorem boltAction_affine (t : ℝ) (p m : X) (s : ℝ) :
    boltAction t (p+s • m) = boltAction t p + s • boltPush t m := by
  funext i
  fin_cases i <;> simp [boltAction, boltPush, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] <;> ring

theorem boltAction_deriv_vector (t : ℝ) (p m : X) :
    HasDerivAt (fun s : ℝ => boltAction t (p+s • m)) (boltPush t m) 0 := by
  have h : HasDerivAt (fun s : ℝ => boltAction t p + s • boltPush t m)
      (boltPush t m) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (boltPush t m)).const_add (boltAction t p)
  simpa only [boltAction_affine] using h

/-- Stationarity of the actual extended metric, including at the bolt. -/
theorem boltAction_metric (t : ℝ) (p m n : X) :
    cartConnection.g (boltAction t p) (boltPush t m) (boltPush t n) =
      cartConnection.g p m n := by
  have htr := Real.sin_sq_add_cos_sq (rate*t)
  have hz : radiusSq (boltAction t p) = radiusSq p := by
    simp [radiusSq, boltAction]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * htr
  have hb : band (boltAction t p) = band p := rfl
  have hi : boltPush t m 0 * boltPush t n 0 + boltPush t m 1 * boltPush t n 1 =
      m 0 * n 0 + m 1 * n 1 := by
    simp [boltPush]
    linear_combination (m 0*n 0 + m 1*n 1) * htr
  have hd (v : X) : (boltAction t p) 0 * (boltPush t v) 0 +
      (boltAction t p) 1 * (boltPush t v) 1 = p 0*v 0+p 1*v 1 := by
    simp [boltPush, boltAction]
    linear_combination (p 0*v 0+p 1*v 1) * htr
  have hw (v : X) : (boltAction t p) 0 * (boltPush t v) 1 -
      (boltAction t p) 1 * (boltPush t v) 0 = p 0*v 1-p 1*v 0 := by
    simp [boltPush, boltAction]
    linear_combination (p 0*v 1-p 1*v 0) * htr
  rw [cartConnection_pair, cartConnection_pair]
  unfold cartPair
  rw [hz,hb,hi,hd,hd,hw,hw]
  simp [boltPush]

theorem stationaryVector_polar (ρ τ x ψ : ℝ) :
    stationaryVector (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ) =
      polarVel ρ (Real.cos τ) (Real.sin τ) 0 rate 0 twist := by
  funext i
  fin_cases i <;> simp [stationaryVector, polarPoint, polarVel] <;> ring

theorem blVel_stationary (ρ : ℝ) :
    blVel ρ 0 rate 0 twist = KKM.CoordinateMetricJet.axis (0 : Fin 4) := by
  funext i
  have hr := rate_pos.ne'
  fin_cases i <;> simp [blVel, KKM.CoordinateMetricJet.axis, hr]

theorem stationary_metric_overlap (ρ τ x ψ dρ dτ dx dψ : ℝ)
    (hρ : ρ ≠ 0) (hb : 0 < 1-x*x) :
    cartConnection.g (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ)
      (stationaryVector (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ))
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ) =
    blPair (blPoint ρ τ x ψ) (KKM.CoordinateMetricJet.axis (0 : Fin 4))
      (blVel ρ dρ dτ dx dψ) := by
  rw [stationaryVector_polar, ← blVel_stationary ρ]
  exact metric_on_overlap ρ τ x ψ 0 rate 0 twist dρ dτ dx dψ hρ hb

#print axioms boltAction_deriv_vector
#print axioms boltAction_metric
#print axioms stationary_metric_overlap

end KKM.KerrBolt
