import KerrGlobalRegularAtlas
import ManifoldPathMetricTopology
import RegularMetricCompletion

open Set Filter
open scoped Topology ContDiff

namespace KKM.KerrQuotient

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.GaussLemma KKM.Kerr

local notation "projectKerr" => project period (2 * Real.pi) twist

private theorem exteriorRectangle_convex : Convex ℝ exteriorRectangle := by
  let f : X →ₗ[ℝ] ℝ := LinearMap.proj 1
  let g : X →ₗ[ℝ] ℝ := LinearMap.proj 2
  have h : exteriorRectangle = f ⁻¹' Ioi rPlus ∩ g ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨ha,hb,hc⟩
      exact ⟨ha,hb,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨ha,hb,hc⟩
  rw [h]
  exact ((convex_Ioi _).linear_preimage f).inter ((convex_Ioo _ _).linear_preimage g)

local instance : PreconnectedSpace RegularOrbit :=
  isPreconnected_iff_preconnectedSpace.mp
    (regularOrbits_eq_image.symm ▸
      exteriorRectangle_convex.isPreconnected.image _ (project_continuous _ _ _).continuousOn)

local instance : Nonempty RegularOrbit := ⟨markedOrbit⟩

set_option maxHeartbeats 2000000 in
theorem regular_metric_smooth (i : ℝ × ℝ) {x : E} (hx : x ∈ (atlasChart i).target)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (atlasConnection i).g x := by
  let e : E →L[ℝ] KKM.Kerr.X := contactCoordinates.symm
  let T := (ContinuousLinearMap.compL ℝ E KKM.Kerr.X ℝ).flip e
  let L : (KKM.Kerr.X →L[ℝ] KKM.Kerr.X →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (KKM.Kerr.X →L[ℝ] ℝ) (E →L[ℝ] ℝ)) T
      |>.comp ((ContinuousLinearMap.compL ℝ E KKM.Kerr.X (KKM.Kerr.X →L[ℝ] ℝ)).flip e)
  have h : ContDiffAt ℝ n (metricPairing metric) (contactCoordinates.symm x) := by
    unfold metricPairing
    exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      (metric_smooth (atlasChart_target_domain i hx) j k n).smul contDiffAt_const
  have hL : ContDiff ℝ n (fun B : KKM.Kerr.X →L[ℝ] KKM.Kerr.X →L[ℝ] ℝ => L B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := KKM.Kerr.X →L[ℝ] KKM.Kerr.X →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) L
  change ContDiffAt ℝ n (fun z => L (metricPairing metric (contactCoordinates.symm z))) x
  exact hL.contDiffAt.comp x (h.comp x contactCoordinates.symm.contDiff.contDiffAt)

/-- The intrinsic length metric on the entire regular Kerr quotient.
Its topology is the quotient topology on the regular rectangle. -/
noncomputable def regularLengthMetric : MetricSpace RegularOrbit :=
  regularAtlas.pathMetric
    (fun i j x hx hy => by
      obtain ⟨u,_,_,hu⟩ := atlasChart_transition hx hy
      exact ((contDiffAt_id : ContDiffAt ℝ 3 (id : E → E) x).add
        contDiffAt_const).congr_of_eventuallyEq hu)
    (fun i x hx => (atlasConnection i).christoffel_smooth (atlasChart i).open_target
      (fun y hy => regular_metric_smooth i hy ∞)
      (fun y hy => regularAtlas.positive i y hy) x hx)

noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric

theorem regular_dist_eq_length (p q : RegularOrbit) :
    @dist RegularOrbit regularLengthMetric.toDist p q = regularAtlas.pathLengthDistance p q := rfl

local instance : LocallyCompactSpace RegularOrbit := regularOrbits.2.locallyCompactSpace

abbrev LengthCompletion := @UniformSpace.Completion RegularOrbit
  regularLengthMetric.toPseudoMetricSpace.toUniformSpace

noncomputable def intoCompletion (p : RegularOrbit) : LengthCompletion :=
  @UniformSpace.Completion.coe' _ regularLengthMetric.toPseudoMetricSpace.toUniformSpace p

/-- The marked chart is retained in the metric completion of the actual
regular quotient, with the same coordinate target. -/
theorem marked_completion_chart :
    ∃ C : PartialHomeomorph LengthCompletion E,
      intoCompletion markedOrbit ∈ C.source ∧
      C (intoCompletion markedOrbit) = contactCoordinates testPoint ∧
      C.target = (atlasChart (0,0)).target ∧
      ∀ y ∈ (atlasChart (0,0)).target,
        C.symm y = intoCompletion ((atlasChart (0,0)).symm y) := by
  obtain ⟨C,hs,ht,hC,hCi⟩ :=
    KKM.RegularMetricCompletion.chart_in_completion (atlasChart (0,0))
  have hm : markedOrbit ∈ (atlasChart (0,0)).source :=
    (atlasChart_source _ _).mpr ((patchAt (0,0)).map_source marked_mem_patchAt_zero)
  have hmark := hC markedOrbit hm
  rw [atlasChart_apply] at hmark
  change C (intoCompletion markedOrbit) =
    contactCoordinates ((patchAt (0,0)).symm (patchAt (0,0) testPoint)) at hmark
  rw [(patchAt (0,0)).left_inv marked_mem_patchAt_zero] at hmark
  refine ⟨C,?_,hmark,ht,hCi⟩
  rw [hs]
  exact mem_image_of_mem _ hm

#print axioms regularLengthMetric
#print axioms marked_completion_chart

end KKM.KerrQuotient
