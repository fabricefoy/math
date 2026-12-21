import KerrAngularGluing
import KerrBoltFinal

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

noncomputable def angularRadius (x : ℝ) : ℝ := Real.sqrt (1-x*x)
noncomputable def angularRadiusVel (x dx : ℝ) : ℝ := -(x*dx)/angularRadius x

/-- The middle-to-pole coordinate change, including the unaltered
Cartesian thermal plane. The pole chart is valid at the bolt too. -/
noncomputable def polePoint (u v x ψ : ℝ) : X :=
  ![u,v,(diskFromMiddle x ψ).1,(diskFromMiddle x ψ).2]

noncomputable def poleVel (du dv x ψ dx dψ : ℝ) : X :=
  ![du,dv,
    angularRadiusVel x dx * Real.cos ψ - angularRadius x * Real.sin ψ * dψ,
    angularRadiusVel x dx * Real.sin ψ + angularRadius x * Real.cos ψ * dψ]

theorem angularRadius_sq (x : ℝ) (hx : x*x ≤ 1) :
    (angularRadius x)^2 = 1-x*x := Real.sq_sqrt (sub_nonneg.mpr hx)

theorem polePoint_bSq (u v x ψ : ℝ) (hx : x*x ≤ 1) :
    bSq (polePoint u v x ψ) = (angularRadius x)^2 := by
  change (diskFromMiddle x ψ).1 * (diskFromMiddle x ψ).1 +
    (diskFromMiddle x ψ).2 * (diskFromMiddle x ψ).2 = (angularRadius x)^2
  rw [angularRadius_sq x hx]
  nlinarith only [diskFromMiddle_norm x ψ hx]

theorem polePoint_tangent (u v du dv x ψ dx dψ : ℝ) (hx0 : x ≠ 0) (hx : x*x < 1) :
    cornerTangent (polePoint u v x ψ) (poleVel du dv x ψ dx dψ) x =
      ![du,dv,dx,dψ] := by
  have hr : 0 < angularRadius x := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hr2 := angularRadius_sq x hx.le
  have ht := Real.sin_sq_add_cos_sq ψ
  have hv : angularRadius x * angularRadiusVel x dx = -(x*dx) := by
    unfold angularRadiusVel
    field_simp [hr.ne']
    ring
  have hd : rDot (polePoint u v x ψ) (poleVel du dv x ψ dx dψ) = -(x*dx) := by
    change (angularRadius x * Real.cos ψ) *
      (angularRadiusVel x dx * Real.cos ψ - angularRadius x * Real.sin ψ * dψ) +
      (angularRadius x * Real.sin ψ) *
      (angularRadiusVel x dx * Real.sin ψ + angularRadius x * Real.cos ψ * dψ) = _
    linear_combination (angularRadius x * angularRadiusVel x dx) * ht + hv
  have hw : rWedge (polePoint u v x ψ) (poleVel du dv x ψ dx dψ) =
      (angularRadius x)^2*dψ := by
    change (angularRadius x * Real.cos ψ) *
      (angularRadiusVel x dx * Real.sin ψ + angularRadius x * Real.cos ψ * dψ) -
      (angularRadius x * Real.sin ψ) *
      (angularRadiusVel x dx * Real.cos ψ - angularRadius x * Real.sin ψ * dψ) = _
    linear_combination ((angularRadius x)^2*dψ) * ht
  have hb := polePoint_bSq u v x ψ hx.le
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(rDot _ _)/x = dx
    rw [hd]
    field_simp [hx0]
  · change rWedge _ _ / bSq _ = dψ
    rw [hw,hb]
    field_simp [hr.ne']

/-- Actual metric equality on each north/south to middle overlap. -/
theorem pole_metric_middle (u v du dv x ψ dx dψ eu ev ex eψ : ℝ)
    (hx : x ≠ 0) (hxx : x*x < 1) :
    cornerConnection.g (polePoint u v x ψ)
      (poleVel du dv x ψ dx dψ) (poleVel eu ev x ψ ex eψ) =
    cartConnection.g ![u,v,x,ψ] ![du,dv,dx,dψ] ![eu,ev,ex,eψ] := by
  have hb := polePoint_bSq u v x ψ hxx.le
  have hr : 0 < angularRadius x := Real.sqrt_pos.2 (sub_pos.mpr hxx)
  have hs : S (radiusSq (polePoint u v x ψ)) (bSq (polePoint u v x ψ)) ≠ 0 :=
    (S_pos _ _ (radiusSq_nonneg _) (by rw [hb]; positivity)).ne'
  rw [← cornerConnection_overlap (polePoint u v x ψ) (poleVel du dv x ψ dx dψ)
    (poleVel eu ev x ψ ex eψ) x ψ hx (by rw [hb]; positivity)
    (by rw [hb, angularRadius_sq x hxx.le]; ring) hs]
  rw [polePoint_tangent _ _ _ _ _ _ _ _ hx hxx, polePoint_tangent _ _ _ _ _ _ _ _ hx hxx]
  rfl

/-- The velocity used in the metric overlap is the derivative of the
coordinate transition, including the thermal Cartesian coordinates. -/
theorem polePoint_deriv (u v x ψ du dv dx dψ : ℝ) (hx : x*x < 1) :
    HasDerivAt (fun t : ℝ => polePoint (u+t*du) (v+t*dv) (x+t*dx) (ψ+t*dψ))
      (poleVel du dv x ψ dx dψ) 0 := by
  have hl (y dy : ℝ) : HasDerivAt (fun t : ℝ => y+t*dy) dy 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dy |>.const_add y
  have hb : HasDerivAt (fun t : ℝ => 1-(x+t*dx)*(x+t*dx)) (-(2*x*dx)) 0 := by
    convert ((hl x dx).mul (hl x dx)).const_sub 1 using 1 <;> simp <;> ring
  have hr : HasDerivAt (fun t : ℝ => angularRadius (x+t*dx))
      (angularRadiusVel x dx) 0 := by
    have hh := hb.sqrt (show 1-(x+0*dx)*(x+0*dx) ≠ 0 by
      simpa using (sub_pos.mpr hx).ne')
    have he : -(2*x*dx) / (2*Real.sqrt (1-x*x)) = angularRadiusVel x dx := by
      unfold angularRadiusVel angularRadius
      field_simp [(Real.sqrt_pos.2 (sub_pos.mpr hx)).ne']
      <;> ring
    simpa only [zero_mul, add_zero, he, angularRadius] using hh
  have hψ := hl ψ dψ
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [polePoint, poleVel] using hl u du
  · simpa [polePoint, poleVel] using hl v dv
  · simpa [polePoint, poleVel, diskFromMiddle, angularRadius, sub_eq_add_neg,
      mul_assoc, mul_comm, mul_left_comm, add_comm] using hr.mul hψ.cos
  · simpa [polePoint, poleVel, diskFromMiddle, angularRadius,
      mul_assoc, mul_comm, mul_left_comm, add_comm] using hr.mul hψ.sin

/-- The middle-to-pole change reads the same point of the named angular
quotient, including at the bolt and the axes. -/
theorem polePoint_bl (ρ τ x ψ : ℝ) (hρ : 0 ≤ ρ) (hx : x*x ≤ 1) :
    cornerRead (project period (2*Real.pi) twist (blPoint ρ τ x ψ)) =
      polePoint (ρ*Real.cos τ) (ρ*Real.sin τ) x ψ := by
  rw [cornerRead_blPoint ρ τ (angularRadius x) ψ x hρ
    (Real.sqrt_nonneg _) (by rw [angularRadius_sq x hx]; ring)]
  rfl

#print axioms middleFromDisk_from_middle
#print axioms diskFromMiddle_from_disk
#print axioms diskFromMiddle_smooth
#print axioms middleFromDisk_smooth
#print axioms pole_metric_middle
#print axioms polePoint_deriv
#print axioms polePoint_bl

end KKM.KerrBolt
