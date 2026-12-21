import KerrBoltIsometry

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

set_option maxHeartbeats 8000000

/-- Cartesian coordinates for the thermal and rotation-axis planes. -/
def doublePolarPoint (ρ c s σ d e : ℝ) : X := ![ρ*c, ρ*s, σ*d, σ*e]
def doublePolarVel (ρ c s σ d e dρ dτ dσ dθ : ℝ) : X :=
  ![c*dρ-ρ*s*dτ, s*dρ+ρ*c*dτ, d*dσ-σ*e*dθ, e*dσ+σ*d*dθ]

theorem doublePolar_bSq (ρ c s σ d e : ℝ) (h : d*d+e*e=1) :
    bSq (doublePolarPoint ρ c s σ d e) = σ^2 := by
  simp [bSq, doublePolarPoint, Matrix.cons_val_two, Matrix.cons_val_three]
  linear_combination σ^2*h

theorem doublePolar_tangent (ρ c s σ d e x dρ dτ dσ dθ : ℝ)
    (h : d*d+e*e=1) (hσ : σ ≠ 0) :
    cornerTangent (doublePolarPoint ρ c s σ d e)
      (doublePolarVel ρ c s σ d e dρ dτ dσ dθ) x =
      polarVel ρ c s dρ dτ (-(σ*dσ)/x) dθ := by
  have hd : rDot (doublePolarPoint ρ c s σ d e)
      (doublePolarVel ρ c s σ d e dρ dτ dσ dθ) = σ*dσ := by
    simp [rDot, doublePolarPoint, doublePolarVel, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination σ*dσ*h
  have hw : rWedge (doublePolarPoint ρ c s σ d e)
      (doublePolarVel ρ c s σ d e dρ dτ dσ dθ) = σ^2*dθ := by
    simp [rWedge, doublePolarPoint, doublePolarVel, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination σ^2*dθ*h
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(rDot _ _)/x = _
    rw [hd]
    rfl
  · change rWedge _ _ / bSq _ = _
    rw [hw, doublePolar_bSq _ _ _ _ _ _ h]
    simp [polarVel, hσ]

theorem doublePolar_lift (ρ c s σ d e x θ : ℝ) :
    cornerLift (doublePolarPoint ρ c s σ d e) x θ = polarPoint ρ c s x θ := rfl

/-- On the common punctured overlap the double Cartesian metric is the
Boyer–Lindquist metric, including both mixed tangent directions. -/
theorem corner_metric_overlap (ρ τ σ θ x dρ dτ dσ dθ eρ eτ eσ eθ : ℝ)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (hx : x ≠ 0) (hxs : x*x + σ^2 = 1) :
    let p := doublePolarPoint ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
    let m := doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
      dρ dτ dσ dθ
    let n := doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
      eρ eτ eσ eθ
    cornerConnection.g p m n =
      blPair (blPoint ρ τ x θ)
        (blVel ρ dρ dτ (-(σ*dσ)/x) dθ) (blVel ρ eρ eτ (-(σ*eσ)/x) eθ) := by
  dsimp only
  let p := doublePolarPoint ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
  let m := doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
      dρ dτ dσ dθ
  let n := doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
      eρ eτ eσ eθ
  have ht : Real.cos τ*Real.cos τ + Real.sin τ*Real.sin τ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq τ]
  have hh : Real.cos θ*Real.cos θ + Real.sin θ*Real.sin θ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hb : bSq p = σ^2 := doublePolar_bSq _ _ _ _ _ _ hh
  have hb' : 1-x*x = σ^2 := by linarith
  have hs : S (radiusSq p) (bSq p) ≠ 0 :=
    (S_pos_nonneg _ _ (radiusSq_nonneg p) (by rw [hb]; exact sq_nonneg _)).ne'
  have hxb : x*x = 1-bSq p := by rw [hb]; linarith
  change cornerConnection.g p m n = _
  rw [← cornerConnection_overlap p m n x θ hx (by rw [hb]; positivity) hxb hs]
  change cartConnection.g (cornerLift p x θ) (cornerTangent p m x) (cornerTangent p n x) = _
  rw [show cornerLift p x θ = _ from doublePolar_lift ..,
    show cornerTangent p m x = _ from doublePolar_tangent _ _ _ _ _ _ _ _ _ _ _ hh hσ,
    show cornerTangent p n x = _ from doublePolar_tangent _ _ _ _ _ _ _ _ _ _ _ hh hσ]
  exact metric_on_overlap ρ τ x θ dρ dτ (-(σ*dσ)/x) dθ
    eρ eτ (-(σ*eσ)/x) eθ hρ (by rw [hb']; positivity)

noncomputable def doublePolarCurve (ρ τ σ θ dρ dτ dσ dθ t : ℝ) : X :=
  doublePolarPoint (ρ+t*dρ) (Real.cos (τ+t*dτ)) (Real.sin (τ+t*dτ))
    (σ+t*dσ) (Real.cos (θ+t*dθ)) (Real.sin (θ+t*dθ))

theorem doublePolarCurve_deriv (ρ τ σ θ dρ dτ dσ dθ : ℝ) :
    HasDerivAt (doublePolarCurve ρ τ σ θ dρ dτ dσ dθ)
      (doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
        dρ dτ dσ dθ) 0 := by
  have hρ : HasDerivAt (fun t : ℝ => ρ+t*dρ) dρ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dρ |>.const_add ρ
  have hτ : HasDerivAt (fun t : ℝ => τ+t*dτ) dτ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dτ |>.const_add τ
  have hσ : HasDerivAt (fun t : ℝ => σ+t*dσ) dσ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dσ |>.const_add σ
  have hθ : HasDerivAt (fun t : ℝ => θ+t*dθ) dθ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dθ |>.const_add θ
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [doublePolarCurve, doublePolarPoint, doublePolarVel, sub_eq_add_neg,
      mul_assoc, mul_comm, mul_left_comm, add_comm] using hρ.mul hτ.cos
  · simpa [doublePolarCurve, doublePolarPoint, doublePolarVel, mul_assoc, mul_comm,
      mul_left_comm, add_comm] using hρ.mul hτ.sin
  · simpa [doublePolarCurve, doublePolarPoint, doublePolarVel, sub_eq_add_neg,
      mul_assoc, mul_comm, mul_left_comm, add_comm] using hσ.mul hθ.cos
  · simpa [doublePolarCurve, doublePolarPoint, doublePolarVel, mul_assoc, mul_comm,
      mul_left_comm, add_comm] using hσ.mul hθ.sin

#print axioms doublePolar_tangent
#print axioms corner_metric_overlap
#print axioms doublePolarCurve_deriv

end KKM.KerrBolt
