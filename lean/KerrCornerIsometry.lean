import KerrCornerOverlap

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

set_option maxHeartbeats 8000000

noncomputable def cornerStationary (p : X) : X :=
  ![-rate*p 1, rate*p 0, -twist*p 3, twist*p 2]

noncomputable def cornerAction (t : ℝ) (p : X) : X :=
  ![Real.cos (rate*t)*p 0 - Real.sin (rate*t)*p 1,
    Real.sin (rate*t)*p 0 + Real.cos (rate*t)*p 1,
    Real.cos (twist*t)*p 2 - Real.sin (twist*t)*p 3,
    Real.sin (twist*t)*p 2 + Real.cos (twist*t)*p 3]

noncomputable def cornerPush (t : ℝ) (p : X) : X := cornerAction t p

theorem cornerAction_deriv (p : X) :
    HasDerivAt (fun t : ℝ => cornerAction t p) (cornerStationary p) 0 := by
  have hr : HasDerivAt (fun t : ℝ => rate*t) rate 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul rate
  have ht : HasDerivAt (fun t : ℝ => twist*t) twist 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul twist
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [cornerAction, cornerStationary, mul_comm, mul_left_comm, mul_assoc] using
      ((hr.cos.mul_const (p 0)).sub (hr.sin.mul_const (p 1)))
  · simpa [cornerAction, cornerStationary, mul_comm, mul_left_comm, mul_assoc] using
      ((hr.sin.mul_const (p 0)).add (hr.cos.mul_const (p 1)))
  · simpa [cornerAction, cornerStationary, mul_comm, mul_left_comm, mul_assoc] using
      ((ht.cos.mul_const (p 2)).sub (ht.sin.mul_const (p 3)))
  · simpa [cornerAction, cornerStationary, mul_comm, mul_left_comm, mul_assoc] using
      ((ht.sin.mul_const (p 2)).add (ht.cos.mul_const (p 3)))

theorem cornerAction_metric (t : ℝ) (p m n : X) :
    cornerConnection.g (cornerAction t p) (cornerPush t m) (cornerPush t n) =
      cornerConnection.g p m n := by
  have hr := Real.sin_sq_add_cos_sq (rate*t)
  have ht := Real.sin_sq_add_cos_sq (twist*t)
  have hz : radiusSq (cornerAction t p) = radiusSq p := by
    simp [radiusSq, cornerAction]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * hr
  have hb : bSq (cornerAction t p) = bSq p := by
    simp [bSq, cornerAction, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination (p 2 ^ 2 + p 3 ^ 2) * ht
  have hd (v : X) : tDot (cornerAction t p) (cornerPush t v) = tDot p v := by
    simp [tDot, cornerPush, cornerAction]
    linear_combination (p 0*v 0+p 1*v 1) * hr
  have hw (v : X) : tWedge (cornerAction t p) (cornerPush t v) = tWedge p v := by
    simp [tWedge, cornerPush, cornerAction]
    linear_combination (p 0*v 1-p 1*v 0) * hr
  have hd' (v : X) : rDot (cornerAction t p) (cornerPush t v) = rDot p v := by
    simp [rDot, cornerPush, cornerAction, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination (p 2*v 2+p 3*v 3) * ht
  have hw' (v : X) : rWedge (cornerAction t p) (cornerPush t v) = rWedge p v := by
    simp [rWedge, cornerPush, cornerAction, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination (p 2*v 3-p 3*v 2) * ht
  have hi (u v : X) :
      (cornerPush t u) 0 * (cornerPush t v) 0 + (cornerPush t u) 1 * (cornerPush t v) 1 =
        u 0*v 0+u 1*v 1 := by
    simp [cornerPush, cornerAction]
    linear_combination (u 0*v 0+u 1*v 1) * hr
  have hi' (u v : X) :
      (cornerPush t u) 2 * (cornerPush t v) 2 + (cornerPush t u) 3 * (cornerPush t v) 3 =
        u 2*v 2+u 3*v 3 := by
    simp [cornerPush, cornerAction, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination (u 2*v 2+u 3*v 3) * ht
  rw [cornerConnection_pair, cornerConnection_pair]
  unfold cornerPair
  rw [hz,hb,hd,hd,hw,hw,hd',hd',hw',hw',hi,hi']

theorem cornerStationary_overlap (p : X) (x ψ : ℝ) (hx : x ≠ 0) (hb : bSq p ≠ 0) :
    cornerTangent p (cornerStationary p) x = stationaryVector (cornerLift p x ψ) := by
  have hd : rDot p (cornerStationary p) = 0 := by
    simp [rDot, cornerStationary, Matrix.cons_val_two, Matrix.cons_val_three]
    <;> ring
  have hw : rWedge p (cornerStationary p) = twist*bSq p := by
    simp [rWedge, bSq, cornerStationary, Matrix.cons_val_two, Matrix.cons_val_three]
    <;> ring
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -rDot p (cornerStationary p)/x = 0
    rw [hd]
    simp
  · change rWedge p (cornerStationary p) / bSq p = twist
    rw [hw, mul_div_cancel_right₀ _ hb]

#print axioms cornerAction_deriv
#print axioms cornerAction_metric
#print axioms cornerStationary_overlap

end KKM.KerrBolt
