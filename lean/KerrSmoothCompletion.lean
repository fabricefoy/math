import KerrAtlasStrata
import KerrEndBound
import AtlasOpenMetricEmbedding
import CompletionCompactExhaustion
import KerrJointRegular
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter Metric Topology
open KKM.ManifoldLength KKM.KerrQuotient KKM.RegularMetricCompletion

namespace KKM.KerrBolt

noncomputable local instance : MetricSpace KerrCollapsed := globalLengthMetric
noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric
noncomputable local instance : MetricSpace LengthCompletion :=
  @UniformSpace.Completion.instMetricSpace RegularOrbit regularLengthMetric.toPseudoMetricSpace
noncomputable local instance (priority := 2000) : PseudoMetricSpace RegularOrbit :=
  regularLengthMetric.toPseudoMetricSpace
noncomputable local instance (priority := 2000) : PseudoMetricSpace KerrCollapsed :=
  globalLengthMetric.toPseudoMetricSpace
noncomputable local instance (priority := 2000) : PseudoEMetricSpace RegularOrbit :=
  regularLengthMetric.toPseudoEMetricSpace
noncomputable local instance (priority := 2000) : PseudoEMetricSpace KerrCollapsed :=
  globalLengthMetric.toPseudoEMetricSpace
noncomputable local instance (priority := 2000) : UniformSpace KerrCollapsed :=
  globalLengthMetric.toUniformSpace
local instance : Nonempty RegularOrbit := ⟨markedOrbit⟩

private theorem regular_paths (a b : RegularOrbit) : Nonempty (PiecewisePath regularAtlas a b) := by
  by_cases he : a = b
  · subst b
    exact ⟨⟨0,fun _ => a,rfl,rfl,fun i => i.elim0⟩⟩
  · by_contra! hn
    have hset : {l : ℝ | ∃ P : PiecewisePath regularAtlas a b, P.length = l} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,P,_⟩ => hn ⟨P⟩)
    have hd := regular_dist_eq_length a b
    unfold MetricAtlas.pathLengthDistance at hd
    have hzero : @dist RegularOrbit regularLengthMetric.toDist a b = 0 := by simpa [hset] using hd
    exact he ((@dist_eq_zero RegularOrbit regularLengthMetric a b).mp hzero)

theorem radiusOnRegular_lipschitz : @LipschitzWith RegularOrbit ℝ
    regularLengthMetric.toPseudoEMetricSpace _ 1 radiusOnRegular := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (radiusOnRegular a) (radiusOnRegular b) ≤ (1 : ℝ)*@dist RegularOrbit regularLengthMetric.toDist a b
  rw [one_mul,regular_dist_eq_length]
  apply le_csInf
  · obtain ⟨P⟩ := regular_paths a b
    exact ⟨P.length,P,rfl⟩
  · rintro _ ⟨P,rfl⟩
    exact radiusOnRegular_dist_le_length P

/-- The regular quotient with its original length metric is isometric to
its image in the smooth exterior, and completing it gives that exterior. -/
private theorem exists_smooth_completion_of_chart_compatibility
    (h :
      ∀ (i : ℝ × ℝ) (j : AngularIndex) (x : KerrE), x ∈ (regularAtlas.chart i).target →
        regularInclusion ((regularAtlas.chart i).symm x) ∈ (kerrGlobalMetricAtlas.chart j).source →
        ∃ L : KerrE →L[ℝ] KerrE,
          HasStrictFDerivAt (kerrGlobalMetricAtlas.chart j ∘ regularInclusion ∘ (regularAtlas.chart i).symm) L x ∧
          ∀ v, (kerrGlobalMetricAtlas.metric j).g
            ((kerrGlobalMetricAtlas.chart j) (regularInclusion ((regularAtlas.chart i).symm x))) (L v) (L v) =
              (regularAtlas.metric i).g x v v) :
    ∃ e : LengthCompletion ≃ᵢ KerrCollapsed, ∀ a : RegularOrbit, e (intoCompletion a) = regularInclusion a := by
  have hi : Isometry regularInclusion :=
    isometry_of_atlas_strata (A := regularAtlas) (B := kerrGlobalMetricAtlas)
      regularInclusion_openEmbedding regularInclusion_denseRange regular_dist_eq_length global_dist_eq_length
      regular_paths kerrGlobalMetricAtlas.exists_piecewisePath h atlas_strata
  have hr : Continuous radiusOnExterior := by unfold radiusOnExterior; fun_prop
  have hrad : ∀ a, (radiusOnExterior ∘ regularInclusion) a = radiusOnRegular a :=
    radiusOnExterior_regular
  letI : ProperSpace KerrCollapsed :=
    properSpace_of_regular_exhaustion regularInclusion_denseRange hi hr
      ((funext hrad).symm ▸ radiusOnRegular_lipschitz) radiusOnExterior_sublevel_compact
  exact exists_completion_isometry regularInclusion_denseRange hi

/-- The intrinsic regular length completion of Euclidean Kerr is isometric
to the smooth collapsed exterior with its glued Kerr metric. The isometry
restricts to the original inclusion on the entire regular quotient. -/
theorem exists_smooth_completion :
    ∃ e : LengthCompletion ≃ᵢ KerrCollapsed, ∀ a : RegularOrbit, e (intoCompletion a) = regularInclusion a := by
  apply exists_smooth_completion_of_chart_compatibility
  intro i j x hx hy
  have hd := jointMap_smooth j i x hx hy
  refine ⟨fderiv ℝ (jointMap j i) x,hd.hasStrictFDerivAt (by simp),?_⟩
  intro v
  exact jointMap_metric j i x v v hx hy

#print axioms exists_smooth_completion

end KKM.KerrBolt
