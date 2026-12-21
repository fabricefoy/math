import ChenTeoCompletionAssembly
import ChenTeoModelTopology
import ChenTeoDiskTransitionsActual
import ChenTeoDiskRegularImage
import ChenTeoRegularDiskPullback
import ChenTeoRegularMetricCompatibility

open Set Filter
open scoped Topology ContDiff Manifold
open KKM.ManifoldLength KKM.GaussLemma
open ChenTeo.RodChart ChenTeo.CollapsedOrbit.Tensor ChenTeo.RegularDiskPullback

namespace ChenTeo.CollapsedOrbit

theorem disk_transitions : SmoothDiskTransitions := by
  intro c d z hz hy
  have h : z ∈ (DiskGluing.chartChange c d).source := by
    rw [DiskGluing.chartChange, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source]
    exact ⟨hz,hy⟩
  exact (DiskGluing.chartChange_analytic c d z h).contDiffAt

noncomputable instance : IsManifold (modelWithCornersSelf ℝ Disks) ⊤ Model :=
  isManifold_of_disk_transitions disk_transitions

theorem regular_chart_compatibility : RegularChartCompatibility := by
  apply regular_chart_compatibility_of_diagonal
  intro a c x hx hc
  have hsrc : regularInclusion ((atlasChart a).symm x) ∈ cellSource c := euclideanChart_source c ▸ hc
  let F : Euclidean → Euclidean := euclideanChart c ∘ regularInclusion ∘ (atlasChart a).symm
  change ContDiffAt ℝ 1 F x ∧
    ∀ v, (cellConnection c).g (F x) (fderiv ℝ F x v) (fderiv ℝ F x v) =
      (atlasConnection a).g x v v
  have heq : F = normalCoordinates.symm ∘ actualTransition c a := rfl
  have hs := actualTransition_smooth c a hx hsrc
  have hF : ContDiffAt ℝ ⊤ F x := by
    rw [heq]
    exact normalCoordinates.symm.contDiff.contDiffAt.comp x hs
  refine ⟨hF.of_le le_top, ?_⟩
  intro v
  have hD : fderiv ℝ F x v = normalCoordinates.symm (fderiv ℝ (actualTransition c a) x v) := by
    rw [heq,fderiv_comp x normalCoordinates.symm.differentiableAt (hs.differentiableAt (by simp)),
      normalCoordinates.symm.fderiv,ContinuousLinearMap.comp_apply]; rfl
  rw [hD,heq]
  exact actualTransition_metric_original c a hx hsrc v

noncomputable def chenTeoMetricAtlas : MetricAtlas Cell Euclidean Model :=
  globalMetricAtlas disk_transitions regular_chart_compatibility

theorem chenTeo_metric_smooth (c : Cell) {z : Euclidean} (hz : z ∈ (chenTeoMetricAtlas.chart c).target) :
    ContDiffAt ℝ ∞ (chenTeoMetricAtlas.metric c).g z :=
  euclideanChart_connection_smooth c z hz ∞

noncomputable def chenTeoLengthMetric : MetricSpace Model :=
  globalLengthMetric disk_transitions regular_chart_compatibility

noncomputable local instance : MetricSpace Model := chenTeoLengthMetric

noncomputable local instance : MetricSpace LengthCompletion :=
  @UniformSpace.Completion.instMetricSpace RegularOrbit regularLengthMetric.toPseudoMetricSpace

theorem chenTeo_dist_eq_length (a b : Model) :
    @dist Model chenTeoLengthMetric.toDist a b = chenTeoMetricAtlas.pathLengthDistance a b := rfl

/-- The intrinsic length completion of the original Chen–Teo regular
rod-lattice quotient is the smooth collapsed orbit model with its glued
metric. The isometry extends the original inclusion on the regular locus. -/
theorem exists_smooth_completion :
    ∃ e : LengthCompletion ≃ᵢ Model, ∀ a : RegularOrbit, e (intoCompletion a) = regularInclusion a :=
  exists_completion_of_atlas disk_transitions regular_chart_compatibility diskChart_regular_iff

#print axioms chenTeoMetricAtlas
#print axioms chenTeo_metric_smooth
#print axioms chenTeo_dist_eq_length
#print axioms exists_smooth_completion

end ChenTeo.CollapsedOrbit
