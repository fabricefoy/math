import KerrQuotientBolt

open Set Filter
open scoped Topology
open KKM KKM.Kerr

namespace KKM.KerrQuotient

noncomputable def wrap (b d : ℝ) : Product → Orbit b d :=
  Prod.map (fun t : ℝ => (t : AddCircle b))
    (Prod.map id (Prod.map id (fun p : ℝ => (p : AddCircle d))))

theorem project_factor (b d ω : ℝ) :
    project b d ω = wrap b d ∘ shear ω ∘ split := rfl

theorem project_continuous (b d ω : ℝ) : Continuous (project b d ω) := by
  rw [project_factor]
  exact (((AddCircle.continuous_mk' b).prodMap
    (continuous_id.prodMap (continuous_id.prodMap (AddCircle.continuous_mk' d)))).comp
      ((shear ω).continuous.comp split.continuous))

theorem project_open (b d ω : ℝ) : IsOpenMap (project b d ω) := by
  rw [project_factor]
  exact ((QuotientAddGroup.isOpenMap_coe.prodMap
    (IsOpenMap.id.prodMap (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe))).comp
      ((shear ω).isOpenMap.comp split.isOpenMap))

theorem project_surjective (b d ω : ℝ) : Function.Surjective (project b d ω) := by
  rw [project_factor]
  have hb : Function.Surjective (fun t : ℝ => (t : AddCircle b)) :=
    QuotientAddGroup.mk_surjective
  have hd : Function.Surjective (fun t : ℝ => (t : AddCircle d)) :=
    QuotientAddGroup.mk_surjective
  exact (hb.prodMap (Function.surjective_id.prodMap (Function.surjective_id.prodMap hd))).comp
    ((shear ω).surjective.comp split.surjective)

theorem project_quotient (b d ω : ℝ) : IsOpenQuotientMap (project b d ω) :=
  ⟨project_surjective b d ω, project_continuous b d ω, project_open b d ω⟩

theorem stationary_remains (z : Regular) :
    ∀ᶠ s : ℝ in 𝓝 0, stationary period (2 * Real.pi) twist s (z : KerrOrbit) ∈ patch.target := by
  let x := patch.symm (z : KerrOrbit)
  have hx : x ∈ patch.source := patch.map_target z.property
  have hz : patch x = (z : KerrOrbit) := patch.right_inv z.property
  have hc : ContinuousAt (fun s : ℝ => x + s • CoordinateMetricJet.axis (0 : Fin 4)) 0 :=
    by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝 0, x + s • CoordinateMetricJet.axis (0 : Fin 4) ∈ patch.source :=
    hc.eventually (patch.open_source.mem_nhds (by simpa using hx))
  filter_upwards [he] with s hs
  have hp : patch (x + s • CoordinateMetricJet.axis (0 : Fin 4)) =
      stationary period (2 * Real.pi) twist s (z : KerrOrbit) := by
    rw [← hz]
    exact project_stationary _ _ _ _ _
  rw [← hp]
  exact patch.map_source hs

/-- On the open orbit patch the chart derivative is the derivative of the
actual descended stationary action, not of an independently chosen vector. -/
theorem stationary_chart_eventually (z : Regular) :
    ∀ᶠ s : ℝ in 𝓝 0,
      contactCoordinates (patch.symm (stationary period (2 * Real.pi) twist s (z : KerrOrbit))) =
      chart z + s • contactCoordinates (CoordinateMetricJet.axis (0 : Fin 4)) := by
  let x := patch.symm (z : KerrOrbit)
  have hx : x ∈ patch.source := patch.map_target z.property
  have hz : patch x = (z : KerrOrbit) := patch.right_inv z.property
  have he := stationary_patch_lift x hx
  rw [hz] at he
  filter_upwards [he] with s hs
  rw [hs, map_add, map_smul, chart_apply]

#print axioms project_quotient
#print axioms stationary_remains
#print axioms stationary_chart_eventually
end KKM.KerrQuotient
