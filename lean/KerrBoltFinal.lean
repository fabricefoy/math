import KerrCornerIsometry

open KKM KKM.Kerr KKM.KerrQuotient
open scoped Topology

namespace KKM.KerrBolt

/-- Identification with the original project metric, on the regular overlap. -/
theorem localKerr_bolt_overlap (ρ τ x ψ dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (hρ : ρ ≠ 0) (hb : 0 < 1-x*x) :
    cartConnection.g (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) eρ eτ ex eψ) =
    (atlas.metric ()).g (contactCoordinates (blPoint ρ τ x ψ))
      (contactCoordinates (blVel ρ dρ dτ dx dψ))
      (contactCoordinates (blVel ρ eρ eτ ex eψ)) :=
  (metric_on_overlap ρ τ x ψ dρ dτ dx dψ eρ eτ ex eψ hρ hb).trans
    (quotient_line_element _ _ _).symm

theorem localKerr_corner_overlap (ρ τ σ θ x dρ dτ dσ dθ eρ eτ eσ eθ : ℝ)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (hx : x ≠ 0) (hxs : x*x+σ^2=1) :
    cornerConnection.g
      (doublePolarPoint ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ))
      (doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
        dρ dτ dσ dθ)
      (doublePolarVel ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ)
        eρ eτ eσ eθ) =
    (atlas.metric ()).g (contactCoordinates (blPoint ρ τ x θ))
      (contactCoordinates (blVel ρ dρ dτ (-(σ*dσ)/x) dθ))
      (contactCoordinates (blVel ρ eρ eτ (-(σ*eσ)/x) eθ)) :=
  (corner_metric_overlap ρ τ σ θ x dρ dτ dσ dθ eρ eτ eσ eθ hρ hσ hx hxs).trans
    (quotient_line_element _ _ _).symm

/-- The two collapsing polar planes. The sign of x is selected on a single
axis hemisphere when using this map as coordinates. -/
noncomputable def cornerReadRaw (q : X) : X :=
  ![Real.sqrt (q 1-rPlus)*Real.cos (rate*q 0),
    Real.sqrt (q 1-rPlus)*Real.sin (rate*q 0),
    Real.sqrt (1-q 2*q 2)*Real.cos (q 3+twist*q 0),
    Real.sqrt (1-q 2*q 2)*Real.sin (q 3+twist*q 0)]

theorem cornerReadRaw_continuous : Continuous cornerReadRaw := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cornerReadRaw, Matrix.cons_val_two, Matrix.cons_val_three] <;> fun_prop

theorem cornerReadRaw_respects (q q' : X)
    (h : project period (2*Real.pi) twist q = project period (2*Real.pi) twist q') :
    cornerReadRaw q = cornerReadRaw q' := by
  obtain ⟨m,n,h0,h1,h2,h3⟩ := (project_eq_iff _ _ _ _ _).mp h
  have ht : rate*q 0 = rate*q' 0 + (m : ℝ)*(2*Real.pi) := by
    rw [h0, zsmul_eq_mul]
    calc
      _ = rate*q' 0 + (m : ℝ)*(period*rate) := by ring
      _ = _ := by rw [period_rate]
  have hp : q 3 + twist*q 0 = q' 3 + twist*q' 0 + (n : ℝ)*(2*Real.pi) := by
    rw [h3,h0]
    simp only [zsmul_eq_mul]
    ring
  unfold cornerReadRaw
  rw [h1,h2,ht,hp,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

noncomputable def cornerRead (z : KerrOrbit) : X :=
  cornerReadRaw (Classical.choose (project_surjective period (2*Real.pi) twist z))

theorem cornerRead_project (q : X) :
    cornerRead (project period (2*Real.pi) twist q) = cornerReadRaw q :=
  cornerReadRaw_respects _ _ (Classical.choose_spec
    (project_surjective period (2*Real.pi) twist (project period (2*Real.pi) twist q)))

theorem cornerRead_continuous : Continuous cornerRead := by
  have he : cornerRead ∘ project period (2*Real.pi) twist = cornerReadRaw := by
    funext q
    exact cornerRead_project q
  exact ((project_quotient period (2*Real.pi) twist).isQuotientMap.continuous_iff).2
    (he ▸ cornerReadRaw_continuous)

/-- Both radial factors and both angular identifications agree on the overlap. -/
theorem cornerRead_blPoint (ρ τ σ θ x : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hxs : x*x+σ^2=1) :
    cornerRead (project period (2*Real.pi) twist (blPoint ρ τ x θ)) =
      doublePolarPoint ρ (Real.cos τ) (Real.sin τ) σ (Real.cos θ) (Real.sin θ) := by
  have hr : rate*(τ/rate) = τ := mul_div_cancel₀ _ rate_pos.ne'
  have hp : θ - twist*(τ/rate) + twist*(τ/rate) = θ := by ring
  have hs : 1-x*x = σ^2 := by linarith
  rw [cornerRead_project]
  simp [cornerReadRaw, blPoint, doublePolarPoint, hr, hp, hs, Real.sqrt_sq hρ,
    Real.sqrt_sq hσ]

theorem boltRead_bolt_fiber (q q' : X) (hq : q 1 = rPlus) (hq' : q' 1 = rPlus) :
    boltRead (project period (2*Real.pi) twist q) =
        boltRead (project period (2*Real.pi) twist q') ↔
      q 2 = q' 2 ∧ ((q 3+twist*q 0 : ℝ) : AddCircle (2*Real.pi)) =
        ((q' 3+twist*q' 0 : ℝ) : AddCircle (2*Real.pi)) := by
  rw [boltRead_at_bolt q hq, boltRead_at_bolt q' hq']
  simp

#print axioms localKerr_bolt_overlap
#print axioms localKerr_corner_overlap
#print axioms cornerReadRaw_respects
#print axioms cornerRead_continuous
#print axioms cornerRead_blPoint
#print axioms boltRead_bolt_fiber

end KKM.KerrBolt
