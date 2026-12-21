import LocalKerrEndpoint

open Filter Set
open KKM KKM.Kerr KKM.ShortGeodesicChart KKM.ManifoldLength
open scoped Topology

namespace KerrAmbient

/-- For a compatible local chart, the ambient minimizer follows the actual initial-value solution,
with its original affine parameter. -/
theorem eventually_radial_minimizer_local {M ι : Type} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι Y M) (i : ι)
    (hp : contactCoordinates testPoint ∈ (A.chart i).target)
    (hg : ∀ᶠ y in 𝓝 (contactCoordinates testPoint),
      (A.metric i).g y = kerrLengthConnection.g y)
    (hΓ : ∀ᶠ y in 𝓝 (contactCoordinates testPoint),
      (A.metric i).Γ y = kerrLengthConnection.Γ y)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (v : X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ C : AffineChord A ((A.chart i).symm (contactCoordinates testPoint))
          ((A.chart i).symm (contactCoordinates (g.endpoint (testPoint, r • v)))),
        C.Minimizing ∧
        EqOn C.pos (fun t => (A.chart i).symm
          (contactCoordinates ((g.path (testPoint, r • v) t).1))) (Icc 0 1) ∧
        ∀ D : AffineChord A ((A.chart i).symm (contactCoordinates testPoint))
          ((A.chart i).symm (contactCoordinates (g.endpoint (testPoint, r • v)))),
          D.Minimizing → EqOn D.pos C.pos (Icc 0 1) := by
  have hc : ContinuousAt (fun r : ℝ => (testPoint, r • v)) 0 := by fun_prop
  have he := g.endpoint_strict.continuousAt
  have hec : ContinuousAt (fun r : ℝ => g.endpoint (testPoint, r • v)) 0 := by
    simpa only [Function.comp_def] using he.comp_of_eq hc (by simp)
  have hr : g.endpoint (testPoint, (0 : ℝ) • v) = testPoint := by
    simpa using g.endpoint_at_rest
  have hpairs : Tendsto (fun r : ℝ => (testPoint, g.endpoint (testPoint, r • v)))
      (𝓝[>] (0 : ℝ)) (𝓝 (testPoint, testPoint)) := by
    have hh := ((continuousAt_const : ContinuousAt (fun _ : ℝ => (testPoint : X)) 0).prodMk hec).tendsto
    simpa only [hr] using hh.mono_left nhdsWithin_le_nhds
  have hsrc : ∀ᶠ r in 𝓝[>] (0 : ℝ), (testPoint, r • v) ∈ g.endpointChart.source := by
    apply nhdsWithin_le_nhds
    exact hc.tendsto.eventually (by
      simpa using g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  filter_upwards [hpairs.eventually (eventually_ambient_kerr_local A i hp hg hΓ g), hsrc] with r h hs
  obtain ⟨_, C, hC, hpos, huniq⟩ := h
  refine ⟨C, hC, ?_, huniq⟩
  have hin := g.endpointChart.left_inv hs
  rw [g.endpointChart_apply] at hin
  intro t ht
  rw [hpos ht]
  change (A.chart i).symm (contactCoordinates
    ((g.path (g.endpointChart.symm (testPoint, g.endpoint (testPoint, r • v))) t).1)) = _
  rw [hin]

/-- The chosen ambient minimizer follows the actual initial-value solution,
with its original affine parameter. -/
theorem eventually_radial_minimizer {M ι : Type} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι Y M) (i : ι)
    (hm : A.metric i = kerrLengthConnection)
    (hp : contactCoordinates testPoint ∈ (A.chart i).target)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint)
    (v : X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ C : AffineChord A ((A.chart i).symm (contactCoordinates testPoint))
          ((A.chart i).symm (contactCoordinates (g.endpoint (testPoint, r • v)))),
        C.Minimizing ∧
        EqOn C.pos (fun t => (A.chart i).symm
          (contactCoordinates ((g.path (testPoint, r • v) t).1))) (Icc 0 1) ∧
        ∀ D : AffineChord A ((A.chart i).symm (contactCoordinates testPoint))
          ((A.chart i).symm (contactCoordinates (g.endpoint (testPoint, r • v)))),
          D.Minimizing → EqOn D.pos C.pos (Icc 0 1) := by
  exact eventually_radial_minimizer_local A i hp
    (Filter.Eventually.of_forall (fun y => congrArg (fun m => m.g y) hm))
    (Filter.Eventually.of_forall (fun y => congrArg (fun m => m.Γ y) hm)) g v

#print axioms eventually_radial_minimizer_local
#print axioms eventually_radial_minimizer
end KerrAmbient
