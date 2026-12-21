import KerrCornerConnection

open KKM KKM.Kerr KKM.KerrQuotient
open Set Filter
open scoped Topology

namespace KKM.KerrBolt

/-- The thermal angle is replaced by Cartesian coordinates. The remaining
co-rotating angle is still a circle. -/
abbrev BoltCoordinates := (ℝ × ℝ) × (ℝ × AddCircle (2 * Real.pi))

noncomputable def boltReadRaw (q : X) : BoltCoordinates :=
  ((Real.sqrt (q 1-rPlus)*Real.cos (rate*q 0),
    Real.sqrt (q 1-rPlus)*Real.sin (rate*q 0)),
    (q 2, ((q 3 + twist*q 0 : ℝ) : AddCircle (2 * Real.pi))))

theorem boltReadRaw_continuous : Continuous boltReadRaw := by
  unfold boltReadRaw
  fun_prop

theorem boltReadRaw_respects (q q' : X)
    (h : project period (2*Real.pi) twist q = project period (2*Real.pi) twist q') :
    boltReadRaw q = boltReadRaw q' := by
  obtain ⟨m,n,h0,h1,h2,h3⟩ := (project_eq_iff _ _ _ _ _).mp h
  have ht : rate*q 0 = rate*q' 0 + (m : ℝ)*(2*Real.pi) := by
    rw [h0, zsmul_eq_mul]
    calc
      _ = rate*q' 0 + (m : ℝ)*(period*rate) := by ring
      _ = _ := by rw [period_rate]
  have hp : q 3 + twist*q 0 = q' 3 + twist*q' 0 + n • (2*Real.pi) := by
    rw [h3,h0]
    ring
  have hc : ((q 3 + twist*q 0 : ℝ) : AddCircle (2*Real.pi)) =
      ((q' 3 + twist*q' 0 : ℝ) : AddCircle (2*Real.pi)) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by rw [hp]; abel⟩
  unfold boltReadRaw
  rw [h1,h2,ht,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,hc]

/-- Descent along the regular angular quotient. At the bolt this map collapses
an additional circle; it is not an embedding of the uncompleted quotient. -/
noncomputable def boltRead (z : KerrOrbit) : BoltCoordinates :=
  boltReadRaw (Classical.choose (project_surjective period (2*Real.pi) twist z))

theorem boltRead_project (q : X) :
    boltRead (project period (2*Real.pi) twist q) = boltReadRaw q :=
  boltReadRaw_respects _ _ (Classical.choose_spec
    (project_surjective period (2*Real.pi) twist (project period (2*Real.pi) twist q)))

theorem boltRead_continuous : Continuous boltRead := by
  have he : boltRead ∘ project period (2*Real.pi) twist = boltReadRaw := by
    funext q
    exact boltRead_project q
  exact ((project_quotient period (2*Real.pi) twist).isQuotientMap.continuous_iff).2
    (he ▸ boltReadRaw_continuous)

theorem boltRead_at_bolt (q : X) (hq : q 1 = rPlus) :
    boltRead (project period (2*Real.pi) twist q) =
      ((0,0), (q 2, ((q 3 + twist*q 0 : ℝ) : AddCircle (2*Real.pi)))) := by
  rw [boltRead_project]
  simp [boltReadRaw, hq]

/-- The actual stationary translation in the co-rotating chart. -/
noncomputable def boltAction (t : ℝ) (p : X) : X :=
  ![Real.cos (rate*t)*p 0 - Real.sin (rate*t)*p 1,
    Real.sin (rate*t)*p 0 + Real.cos (rate*t)*p 1, p 2, p 3 + twist*t]

noncomputable def stationaryVector (p : X) : X := ![-rate*p 1, rate*p 0, 0, twist]

theorem action_polar (ρ τ x ψ t : ℝ) :
    boltAction t (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ) =
      polarPoint ρ (Real.cos (τ+rate*t)) (Real.sin (τ+rate*t)) x (ψ+twist*t) := by
  funext i
  fin_cases i <;> simp [boltAction, polarPoint, Real.cos_add, Real.sin_add] <;> ring

theorem bl_stationary (ρ τ x ψ t : ℝ) :
    blPoint ρ (τ+rate*t) x (ψ+twist*t) =
      blPoint ρ τ x ψ + t • KKM.CoordinateMetricJet.axis (0 : Fin 4) := by
  funext i
  have hr := rate_pos.ne'
  fin_cases i <;> simp [blPoint, KKM.CoordinateMetricJet.axis] <;> field_simp <;> ring

theorem boltAction_deriv (p : X) :
    HasDerivAt (fun t : ℝ => boltAction t p) (stationaryVector p) 0 := by
  have ht : HasDerivAt (fun t : ℝ => rate*t) rate 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul rate
  have hp : HasDerivAt (fun t : ℝ => p 3 + twist*t) twist 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul twist).const_add (p 3)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [boltAction, stationaryVector, mul_comm, mul_left_comm, mul_assoc] using
      ((ht.cos.mul_const (p 0)).sub (ht.sin.mul_const (p 1)))
  · simpa [boltAction, stationaryVector, mul_comm, mul_left_comm, mul_assoc] using
      ((ht.sin.mul_const (p 0)).add (ht.cos.mul_const (p 1)))
  · simpa [boltAction, stationaryVector] using (hasDerivAt_const (0 : ℝ) (p 2))
  · simpa [boltAction, stationaryVector] using hp

theorem boltAction_rotation_period (p : X) :
    boltAction period p = ![p 0, p 1, p 2, p 3 + twist*period] := by
  have ht : rate*period = 2*Real.pi := by rw [mul_comm]; exact period_rate
  funext i
  fin_cases i <;> simp [boltAction, ht]

#print axioms boltReadRaw_respects
#print axioms boltRead_continuous
#print axioms boltRead_at_bolt
#print axioms action_polar
#print axioms bl_stationary
#print axioms boltAction_deriv
#print axioms boltAction_rotation_period

end KKM.KerrBolt
