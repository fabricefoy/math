import KerrDoubleBlowdown

open KKM KKM.Kerr KKM.KerrQuotient KKM.CoordinateMetricJet

namespace KKM.KerrBolt

/-- Stationary translations in the co-rotating Cartesian chart, with
the remaining angle taken modulo 2π. -/
noncomputable def boltCoordinateAction (t : ℝ) (p : BoltCoordinates) : BoltCoordinates :=
  ((Real.cos (rate*t)*p.1.1 - Real.sin (rate*t)*p.1.2,
    Real.sin (rate*t)*p.1.1 + Real.cos (rate*t)*p.1.2),
    (p.2.1, p.2.2 + ((twist*t : ℝ) : AddCircle (2*Real.pi))))

theorem boltReadRaw_stationary (q : X) (t : ℝ) :
    boltReadRaw (q+t • axis (0 : Fin 4)) = boltCoordinateAction t (boltReadRaw q) := by
  have h0 : (q+t • axis (0 : Fin 4)) 0 = q 0+t := by simp [axis]
  have h1 : (q+t • axis (0 : Fin 4)) 1 = q 1 := by simp [axis]
  have h2 : (q+t • axis (0 : Fin 4)) 2 = q 2 := by simp [axis]
  have h3 : (q+t • axis (0 : Fin 4)) 3 = q 3 := by simp [axis]
  have hr : rate*(q 0+t) = rate*q 0 + rate*t := by ring
  have hp : q 3+twist*(q 0+t) = (q 3+twist*q 0) + twist*t := by ring
  simp only [boltReadRaw, boltCoordinateAction, h0,h1,h2,h3, hr, hp,
    Real.cos_add, Real.sin_add, AddCircle.coe_add]
  apply Prod.ext
  · apply Prod.ext <;> dsimp <;> ring
  · rfl

theorem boltRead_stationary (z : KerrOrbit) (t : ℝ) :
    boltRead (stationary period (2*Real.pi) twist t z) =
      boltCoordinateAction t (boltRead z) := by
  obtain ⟨q,hq⟩ := project_surjective period (2*Real.pi) twist z
  rw [← hq, ← project_stationary, boltRead_project, boltRead_project,
    boltReadRaw_stationary]

/-- On the regular overlap the descended stationary action is the original
coordinate vector field, with the same normalization. -/
theorem localKerr_stationary_overlap (ρ τ x ψ dρ dτ dx dψ : ℝ)
    (hρ : ρ ≠ 0) (hb : 0 < 1-x*x) :
    cartConnection.g (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ)
      (stationaryVector (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ))
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ) =
    (atlas.metric ()).g (contactCoordinates (blPoint ρ τ x ψ))
      (contactCoordinates (axis (0 : Fin 4)))
      (contactCoordinates (blVel ρ dρ dτ dx dψ)) :=
  (stationary_metric_overlap ρ τ x ψ dρ dτ dx dψ hρ hb).trans
    (quotient_line_element _ _ _).symm

#print axioms boltReadRaw_stationary
#print axioms boltRead_stationary
#print axioms localKerr_stationary_overlap

end KKM.KerrBolt
