import KerrLengthCompletion
import KerrQuotientFlows

open Set Filter
open scoped Topology Matrix
open KKM.Kerr KKM.CoordinateMetricJet

namespace KKM.KerrQuotient

local notation "projectKerr" => project period (2 * Real.pi) twist

/-- The stationary action preserves the full regular quotient. -/
noncomputable def regularStationary (s : ℝ) (p : RegularOrbit) : RegularOrbit :=
  ⟨stationary period (2 * Real.pi) twist s p.1, by
    have hp : p.1 ∈ Set.image (projectKerr) exteriorRectangle := regularOrbits_eq_image ▸ p.2
    obtain ⟨x,hx,he⟩ := hp
    change _ ∈ (regularOrbits : Set KerrOrbit)
    rw [regularOrbits_eq_image, ← he, ← project_stationary]
    refine mem_image_of_mem _ ?_
    simpa [exteriorRectangle,axis,Pi.add_apply,Pi.smul_apply] using hx⟩

/-- The actual quotient flow, viewed in any surviving marked completion chart. -/
theorem stationary_completion_deriv
    (C : PartialHomeomorph LengthCompletion E)
    (ht : C.target = (atlasChart (0,0)).target)
    (hC : ∀ y ∈ (atlasChart (0,0)).target,
      C.symm y = intoCompletion ((atlasChart (0,0)).symm y))
    {x : X} (hx : contactCoordinates x ∈ (atlasChart (0,0)).target) :
    HasDerivAt (fun s => C (intoCompletion
      (regularStationary s ((atlasChart (0,0)).symm (contactCoordinates x)))))
      (contactCoordinates (axis (0 : Fin 4))) 0 := by
  have hnx : ∀ᶠ s : ℝ in 𝓝 0,
      contactCoordinates (x + s • axis (0 : Fin 4)) ∈ (atlasChart (0,0)).target := by
    have hc : ContinuousAt (fun s : ℝ => contactCoordinates (x + s • axis (0 : Fin 4))) 0 :=
      contactCoordinates.continuous.continuousAt.comp (by fun_prop :
        ContinuousAt (fun s : ℝ => x + s • axis (0 : Fin 4)) 0)
    simpa only [zero_smul,add_zero] using
      hc.eventually ((atlasChart (0,0)).open_target.mem_nhds
        (show contactCoordinates (x + (0 : ℝ) • axis 0) ∈ _ by simpa only [zero_smul,add_zero]))
  have hl : HasDerivAt (fun s : ℝ => x + s • axis (0 : Fin 4)) (axis 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis (0 : Fin 4))).const_add x
  refine (contactCoordinates.hasFDerivAt.comp_hasDerivAt 0 hl).congr_of_eventuallyEq ?_
  filter_upwards [hnx] with s hs
  have hpath : regularStationary s ((atlasChart (0,0)).symm (contactCoordinates x)) =
      (atlasChart (0,0)).symm (contactCoordinates (x + s • axis (0 : Fin 4))) := by
    apply Subtype.ext
    change stationary period (2 * Real.pi) twist s
        (((atlasChart (0,0)).symm (contactCoordinates x) : RegularOrbit) : KerrOrbit) = _
    rw [atlasChart_symm_projectKerr _ hx,atlasChart_symm_projectKerr _ hs]
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (project_stationary period (2 * Real.pi) twist x s).symm
  rw [hpath, ← hC _ hs, C.right_inv (ht.symm ▸ hs)]
  rfl

#print axioms stationary_completion_deriv
end KKM.KerrQuotient
