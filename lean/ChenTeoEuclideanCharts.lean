import ChenTeoDiskCharts
import ChenTeoCellConnection
import Mathlib.Geometry.Manifold.IsManifold.Basic

open Set Filter
open scoped Topology ContDiff Manifold
open KKM.ManifoldLength KKM.GaussLemma
open ChenTeo.CollapsedOrbit.Tensor

namespace ChenTeo.CollapsedOrbit

noncomputable section

def diskCoordinates : Disks ≃L[ℝ] Euclidean :=
  toAxes.trans normalCoordinates.symm

def euclideanChart (c : Cell) : PartialHomeomorph Model Euclidean :=
  (diskChart c).trans diskCoordinates.toHomeomorph.toPartialHomeomorph

theorem euclideanChart_source (c : Cell) : (euclideanChart c).source = cellSource c := by
  simp [euclideanChart, PartialHomeomorph.trans_source,diskChart_source]

theorem euclideanChart_target (c : Cell) :
    (euclideanChart c).target = normalCoordinates ⁻¹' cartesianDomain := by
  ext z
  change ((True ∧ diskCoordinates.symm z ∈ (diskChart c).target)) ↔ _
  rw [true_and, diskChart_target]
  have h : toAxes (diskCoordinates.symm z) = normalCoordinates z :=
    toAxes.apply_symm_apply (normalCoordinates z)
  change (‖(diskCoordinates.symm z).1‖^2 < widthX ∧ ‖(diskCoordinates.symm z).2‖^2 < widthY) ↔
    radiusState (normalCoordinates z) ∈ states
  rw [← h, radiusState_axes]
  simp [states,sq_nonneg]

theorem euclideanChart_domain (c : Cell) : (cellConnection c).domain = (euclideanChart c).target :=
  (euclideanChart_target c).symm

theorem euclideanChart_covers (p : Model) : ∃ c, p ∈ (euclideanChart c).source := by
  simpa only [euclideanChart_source] using cellSource_covers p

theorem euclideanChart_positive (c : Cell) (z : Euclidean) (hz : z ∈ (euclideanChart c).target)
    (v : Euclidean) (hv : v ≠ 0) : 0 < (cellConnection c).g z v v := by
  rw [cellConnection_g]
  apply cartesian_positive c (show z ∈ normalCoordinates ⁻¹' cartesianDomain from euclideanChart_target c ▸ hz)
  exact fun h => hv (normalCoordinates.injective (h.trans normalCoordinates.map_zero.symm))

theorem euclideanChart_connection_smooth (c : Cell) (z : Euclidean)
    (hz : z ∈ (euclideanChart c).target) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (cellConnection c).g z :=
  cellConnection_smooth c (show z ∈ normalCoordinates ⁻¹' cartesianDomain from euclideanChart_target c ▸ hz) n

theorem euclideanChart_transition_smooth
    (h : ∀ c d z, z ∈ (diskChart c).target → (diskChart c).symm z ∈ (diskChart d).source →
      ContDiffAt ℝ ⊤ (diskChart d ∘ (diskChart c).symm) z)
    (c d : Cell) (z : Euclidean) (hz : z ∈ (euclideanChart c).target)
    (hy : (euclideanChart c).symm z ∈ (euclideanChart d).source) :
    ContDiffAt ℝ ⊤ (euclideanChart d ∘ (euclideanChart c).symm) z := by
  have hs : diskCoordinates.symm z ∈ (diskChart c).target :=
    (show True ∧ diskCoordinates.symm z ∈ (diskChart c).target from hz).2
  have ht : (diskChart c).symm (diskCoordinates.symm z) ∈ (diskChart d).source :=
    (show (diskChart c).symm (diskCoordinates.symm z) ∈ (diskChart d).source ∧ True from hy).1
  exact diskCoordinates.contDiff.contDiffAt.comp z
    ((h c d _ hs ht).comp z diskCoordinates.symm.contDiff.contDiffAt)

noncomputable instance : ChartedSpace Disks Model where
  atlas := range diskChart
  chartAt p := diskChart (Classical.choose (cellSource_covers p))
  mem_chart_source p := diskChart_source _ ▸ Classical.choose_spec (cellSource_covers p)
  chart_mem_atlas _ := ⟨_,rfl⟩

theorem isManifold_of_disk_transitions
    (h : ∀ c d z, z ∈ (diskChart c).target → (diskChart c).symm z ∈ (diskChart d).source →
      ContDiffAt ℝ ⊤ (diskChart d ∘ (diskChart c).symm) z) :
    IsManifold (modelWithCornersSelf ℝ Disks) ⊤ Model := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  intro z hz
  have hz' : z ∈ (diskChart i).target ∧ (diskChart i).symm z ∈ (diskChart j).source := by
    simpa [PartialHomeomorph.trans_source,PartialHomeomorph.symm_source] using hz.1
  exact (h i j z hz'.1 hz'.2).contDiffWithinAt

end
end ChenTeo.CollapsedOrbit
