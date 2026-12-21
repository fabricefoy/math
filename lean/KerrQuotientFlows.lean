import KerrQuotientAtlas

open Set Filter
open scoped Topology Matrix
open KKM KKM.Kerr KKM.CoordinateMetricJet

namespace KKM.KerrQuotient

/-- Equality in the untwisted quotient is precisely the two-period lattice
in the original coordinates. -/
theorem project_eq_iff (b d ω : ℝ) (x y : Lift) :
    project b d ω x = project b d ω y ↔
      ∃ m n : ℤ, x 0 = y 0 + m • b ∧ x 1 = y 1 ∧ x 2 = y 2 ∧
        x 3 = y 3 - ω * (m • b) + n • d := by
  constructor
  · intro h
    have h0 : (x 0 : AddCircle b) = (y 0 : AddCircle b) := congrArg Prod.fst h
    have h1 : x 1 = y 1 := congrArg (fun z : Orbit b d => z.2.1) h
    have h2 : x 2 = y 2 := congrArg (fun z : Orbit b d => z.2.2.1) h
    have h3 : ((x 3 + ω * x 0 : ℝ) : AddCircle d) =
        ((y 3 + ω * y 0 : ℝ) : AddCircle d) := congrArg (fun z : Orbit b d => z.2.2.2) h
    have h0' : x 0 - y 0 ∈ AddSubgroup.zmultiples b :=
      QuotientAddGroup.eq_iff_sub_mem.mp h0
    have h3' : (x 3 + ω * x 0) - (y 3 + ω * y 0) ∈ AddSubgroup.zmultiples d :=
      QuotientAddGroup.eq_iff_sub_mem.mp h3
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h0'
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h3'
    refine ⟨m, n, by linarith, h1, h2, ?_⟩
    have he : x 0 = y 0 + m • b := by linarith
    rw [he] at hn
    linarith
  · rintro ⟨m, n, h0, h1, h2, h3⟩
    have h0' : (x 0 : AddCircle b) = (y 0 : AddCircle b) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change x 0 - y 0 ∈ AddSubgroup.zmultiples b
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [h0]; abel⟩
    have h3' : ((x 3 + ω * x 0 : ℝ) : AddCircle d) =
        ((y 3 + ω * y 0 : ℝ) : AddCircle d) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change (x 3 + ω * x 0) - (y 3 + ω * y 0) ∈ AddSubgroup.zmultiples d
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
      rw [h0, h3]
      ring
    exact Prod.ext h0' (Prod.ext h1 (Prod.ext h2 h3'))

theorem stationary_patch_lift (x : Lift) (hx : x ∈ patch.source) :
    (fun s => patch.symm (stationary period (2 * Real.pi) twist s (patch x))) =ᶠ[𝓝 0]
      (fun s => x + s • axis (0 : Fin 4)) := by
  have hc : ContinuousAt (fun s : ℝ => x + s • axis (0 : Fin 4)) 0 := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝 0, x + s • axis (0 : Fin 4) ∈ patch.source :=
    hc.eventually (patch.open_source.mem_nhds (by simpa using hx))
  filter_upwards [he] with s hs
  have hp : patch (x + s • axis (0 : Fin 4)) =
      stationary period (2 * Real.pi) twist s (patch x) :=
    project_stationary _ _ _ _ _
  rw [← hp]
  exact patch.left_inv hs

/-- The derivative of the stationary quotient action in the Kerr metric
coordinates, at every point of this regular chart. -/
theorem stationary_chart_deriv (z : Regular) :
    HasDerivAt (fun s => contactCoordinates
        (patch.symm (stationary period (2 * Real.pi) twist s (z : KerrOrbit))))
      (contactCoordinates (axis (0 : Fin 4))) 0 := by
  let x := patch.symm (z : KerrOrbit)
  have hx : x ∈ patch.source := patch.map_target z.property
  have hz : patch x = (z : KerrOrbit) := patch.right_inv z.property
  have hd : HasDerivAt (fun s : ℝ => x + s • axis (0 : Fin 4)) (axis (0 : Fin 4)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis (0 : Fin 4))).const_add x
  have he := stationary_patch_lift x hx
  rw [hz] at he
  have hl : HasDerivAt (fun s => patch.symm
      (stationary period (2 * Real.pi) twist s (z : KerrOrbit))) (axis (0 : Fin 4)) 0 :=
    hd.congr_of_eventuallyEq he
  exact contactCoordinates.hasFDerivAt.comp_hasDerivAt 0 hl

/-- Pairing in the actual local quotient chart agrees with the stationary
pairing used by the hull theorem. -/
theorem stationary_chart_pair (q n : X) (hq : contactCoordinates q ∈ chart.target) :
    (atlas.metric ()).g (chart (chart.symm (contactCoordinates q)))
      (contactCoordinates (carter q *ᵥ n)) (contactCoordinates (axis 0)) =
      stationaryPair q (carter q *ᵥ n) := by
  rw [chart.right_inv hq]
  change kerrLengthConnection.g (contactCoordinates q)
    (contactCoordinates (carter q *ᵥ n)) (contactCoordinates (axis 0)) = _
  rw [KerrAmbient.kerr_pairing]
  rfl

#print axioms project_eq_iff
#print axioms stationary_chart_deriv
#print axioms stationary_chart_pair
end KKM.KerrQuotient
