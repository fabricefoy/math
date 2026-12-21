import ChenTeoEuclideanStrata
import ChenTeoEndEscape
import MetricChartDenseOverlap
import CompletionCompactExhaustion

open Set Filter Metric
open scoped Topology ContDiff NNReal
open KKM.ManifoldLength KKM.GaussLemma KKM.RegularMetricCompletion
open ChenTeo.RodChart ChenTeo.CollapsedOrbit.Tensor

namespace ChenTeo.CollapsedOrbit

noncomputable section

def RegularChartCompatibility : Prop :=
  ∀ (a : ℝ × ℝ) (c : Cell) (x : Euclidean),
    x ∈ (atlasChart a).target →
    regularInclusion ((atlasChart a).symm x) ∈ (euclideanChart c).source →
    let F : Euclidean → Euclidean := euclideanChart c ∘ regularInclusion ∘ (atlasChart a).symm
    ContDiffAt ℝ 1 F x ∧
      ∀ v w, (cellConnection c).g (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) =
        (atlasConnection a).g x v w

def SmoothDiskTransitions : Prop :=
  ∀ c d z, z ∈ (diskChart c).target → (diskChart c).symm z ∈ (diskChart d).source →
    ContDiffAt ℝ ⊤ (diskChart d ∘ (diskChart c).symm) z

def globalMetricAtlas (hs : SmoothDiskTransitions) (hc : RegularChartCompatibility) :
    MetricAtlas Cell Euclidean Model where
  chart := euclideanChart
  covers := euclideanChart_covers
  metric := cellConnection
  domain := euclideanChart_domain
  positive := euclideanChart_positive
  smooth c d z hz hy := (euclideanChart_transition_smooth hs c d z hz hy).of_le le_top
  overlap c d z hz hy v w :=
    metricChart_overlap_of_dense_pullbacks (A := regularAtlas) (C := euclideanChart) (g := cellConnection)
      regularInclusion_openEmbedding.continuous regularInclusion_denseRange
      (fun i j y hy hj => (euclideanChart_transition_smooth hs i j y hy hj).of_le le_top)
      (fun i y hy => (euclideanChart_connection_smooth i y hy 1).continuousAt)
      (fun a i x hx hy => ⟨_,(hc a i x hx hy).1.differentiableAt (by norm_num) |>.hasFDerivAt,
        (hc a i x hx hy).2⟩)
      c d z hz hy v w

variable [T2Space Model] [PreconnectedSpace Model]

/-- The intrinsic path metric of the glued tensors on the collapsed quotient. -/
def globalLengthMetric (hs : SmoothDiskTransitions) (hc : RegularChartCompatibility) :
    MetricSpace Model :=
  (globalMetricAtlas hs hc).pathMetric
    (fun i j x hx hy => (euclideanChart_transition_smooth hs i j x hx hy).of_le le_top)
    (fun i x hx => (cellConnection i).christoffel_smooth
      (euclideanChart_domain i ▸ (euclideanChart i).open_target)
      (fun y hy => euclideanChart_connection_smooth i y (euclideanChart_domain i ▸ hy) ∞)
      (fun y hy => euclideanChart_positive i y (euclideanChart_domain i ▸ hy))
      x (euclideanChart_domain i ▸ hx))

variable (hs : SmoothDiskTransitions) (hc : RegularChartCompatibility)

noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric
noncomputable local instance : MetricSpace LengthCompletion :=
  @UniformSpace.Completion.instMetricSpace RegularOrbit regularLengthMetric.toPseudoMetricSpace
noncomputable local instance (priority := 2000) : PseudoMetricSpace RegularOrbit :=
  regularLengthMetric.toPseudoMetricSpace
noncomputable local instance (priority := 2000) : PseudoEMetricSpace RegularOrbit :=
  regularLengthMetric.toPseudoEMetricSpace
local instance : Nonempty RegularOrbit := ⟨markedOrbit⟩

omit [T2Space Model] [PreconnectedSpace Model] in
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

include hs hc in
theorem exists_completion_of_atlas
    (hstrata : ∀ c z, z ∈ (diskChart c).target →
      ((diskChart c).symm z ∈ range regularInclusion ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)) :
    letI : MetricSpace Model := globalLengthMetric hs hc
    ∃ e : LengthCompletion ≃ᵢ Model, ∀ a : RegularOrbit, e (intoCompletion a) = regularInclusion a := by
  letI : MetricSpace Model := globalLengthMetric hs hc
  letI : PseudoMetricSpace Model := (globalLengthMetric hs hc).toPseudoMetricSpace
  letI : PseudoEMetricSpace Model := (globalLengthMetric hs hc).toPseudoEMetricSpace
  letI : UniformSpace Model := (globalLengthMetric hs hc).toUniformSpace
  have hm : ∀ a b : Model, @dist Model (globalLengthMetric hs hc).toDist a b =
      (globalMetricAtlas hs hc).pathLengthDistance a b := fun _ _ => rfl
  have hi : Isometry regularInclusion := by
    apply isometry_of_atlas_strata (A := regularAtlas) (B := globalMetricAtlas hs hc)
      regularInclusion_openEmbedding regularInclusion_denseRange regular_dist_eq_length hm
      regular_paths (globalMetricAtlas hs hc).exists_piecewisePath
    · intro a c x hx hy
      exact ⟨_,(hc a c x hx hy).1.hasStrictFDerivAt (by norm_num),fun v => (hc a c x hx hy).2 v v⟩
    · exact euclidean_atlas_strata hstrata
  have hr : Continuous fun p : Model => (gap p)⁻¹ :=
    gap_continuous.inv₀ (fun p => (gap_pos p).ne')
  let D : ℝ≥0 := ⟨Real.sqrt 800,Real.sqrt_nonneg _⟩
  have hf : LipschitzWith D (fun p : RegularOrbit => (gap (regularInclusion p))⁻¹) :=
    LipschitzWith.of_dist_le_mul (fun a b => by
      simpa only [regular_gap] using ChenTeo.EndBound.inverseGap_dist_le a b)
  letI : ProperSpace Model := properSpace_of_regular_exhaustion regularInclusion_denseRange hi
    hr (by exact hf) inverseGap_sublevel_compact
  exact exists_completion_isometry regularInclusion_denseRange hi

#print axioms globalMetricAtlas
#print axioms exists_completion_of_atlas
end
end ChenTeo.CollapsedOrbit
