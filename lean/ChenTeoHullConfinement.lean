import ChenTeoNamedAmbient

open Set Filter Metric
open scoped Topology

namespace KKM.ChenTeoNamedAmbient

open KKM.ChenTeoAmbient KKM.ShortGeodesicChart KKM.HullInterpolation
  KKM.ShortHullTrapping KKM.ManifoldLength ChenTeo

variable {M ι : Type} [TopologicalSpace M]

/-- The closed short hull shrinks to the marked point in any ambient
chart encoding the Chen–Teo coordinates there. -/
theorem eventually_closed_hull_in {A : MetricAtlas ι Euclidean M} {i : ι}
    (hpoint : normalCoordinates.symm point ∈ (A.chart i).target)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point)
    {U : Set M} (hU : U ∈ 𝓝 ((originalChart A i).symm point)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (originalChart A i).symm '' closure (shortHull g (triangle g r)) ⊆ U := by
  let C := originalChart A i
  have hpc : point ∈ C.target := by
    simpa only [C,originalChart,PartialHomeomorph.trans_target,
      Homeomorph.toPartialHomeomorph_target,mem_inter_iff,mem_univ,true_and,mem_preimage] using hpoint
  have hpre : C.symm ⁻¹' U ∈ 𝓝 point :=
    ((C.continuousOn_symm point hpc).continuousAt (C.open_target.mem_nhds hpc)).eventually hU
  have hG (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      triangle g r ⊆ coordinateBall normalCoordinates.symm point ε := by
    have h₁ := KerrAmbient.eventually_endpoint_in_coordinateBall g normalCoordinates.symm
      (-(direction 2)) hε
    have h₂ := KerrAmbient.eventually_endpoint_in_coordinateBall g normalCoordinates.symm
      (direction 2) hε
    have h₃ := KerrAmbient.eventually_endpoint_in_coordinateBall g normalCoordinates.symm
      (direction 3) hε
    filter_upwards [h₁,h₂,h₃] with r h₁ h₂ h₃
    simpa only [triangle,smul_neg,neg_smul] using
      (insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)))
  filter_upwards [eventually_hull_subset_nhds g normalCoordinates.symm
    (christoffel_smooth point_domain).continuousAt (triangle g) hG hpre] with r hr
  rintro _ ⟨y,hy,rfl⟩
  exact hr hy

#print axioms eventually_closed_hull_in

end KKM.ChenTeoNamedAmbient
