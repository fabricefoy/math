import ChenTeoDiskAtlas
import ChenTeoDiskCharts

open Set Filter
open scoped Topology ContDiff
open ChenTeo.CollapsedOrbit
namespace ChenTeo.DiskGluing
noncomputable section
set_option maxHeartbeats 3000000

theorem diskChart_read (c : Cell) (p : CutOrbit) (hp : p ∈ CellPreimage c) :
    diskChart c (project p) = diskRead c p := diskChart_on_orbit c ⟨p,hp⟩

def chartChange (c d : Cell) := (diskChart c).symm.trans (diskChart d)

theorem chartChange_source_read (c d : Cell) (p : CutOrbit) (hp : p ∈ CellPreimage c) :
    diskRead c p ∈ (chartChange c d).source ↔ p ∈ CellPreimage d := by
  have hc : project p ∈ (diskChart c).source := by
    rw [diskChart_source]
    exact hp
  rw [chartChange, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source]
  change (diskRead c p ∈ (diskChart c).target ∧
    (diskChart c).symm (diskRead c p) ∈ (diskChart d).source) ↔ _
  rw [← diskChart_read c p hp]
  simp only [(diskChart c).map_source hc, (diskChart c).left_inv hc, true_and,
    diskChart_source]
  rfl

theorem chartChange_read (c d : Cell) (p : CutOrbit)
    (hc : p ∈ CellPreimage c) (hd : p ∈ CellPreimage d) :
    chartChange c d (diskRead c p) = diskRead d p := by
  have h : project p ∈ (diskChart c).source := by
    rw [diskChart_source]
    exact hc
  change diskChart d ((diskChart c).symm (diskRead c p)) = _
  rw [← diskChart_read c p hc, (diskChart c).left_inv h, diskChart_read d p hd]

theorem chartChange_source_eq (c d : Cell) (U : Set (ℂ × ℂ))
    (hU : U ⊆ diskWindow)
    (h : ∀ p : CutOrbit, p ∈ CellPreimage c →
      (diskRead c p ∈ U ↔ p ∈ CellPreimage d)) :
    (chartChange c d).source = U := by
  ext z
  constructor
  · intro hz
    have hw : z ∈ diskWindow := by
      rw [chartChange, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
        diskChart_target] at hz
      exact hz.1
    obtain ⟨p,hp,he⟩ := diskRead_surj c z hw
    subst z
    exact (h p hp).2 ((chartChange_source_read c d p hp).1 hz)
  · intro hz
    obtain ⟨p,hp,he⟩ := diskRead_surj c z (hU hz)
    subst z
    exact (chartChange_source_read c d p hp).2 ((h p hp).1 hz)

theorem chartChange_eqOn (c d : Cell) (U : Set (ℂ × ℂ)) (f : ℂ × ℂ → ℂ × ℂ)
    (hU : U ⊆ diskWindow)
    (h : ∀ p : CutOrbit, p ∈ CellPreimage c →
      (diskRead c p ∈ U ↔ p ∈ CellPreimage d))
    (hf : ∀ p : CutOrbit, p ∈ CellPreimage c → p ∈ CellPreimage d →
      f (diskRead c p) = diskRead d p) :
    EqOn (chartChange c d) f U := by
  intro z hz
  obtain ⟨p,hp,he⟩ := diskRead_surj c z (hU hz)
  subst z
  exact (chartChange_read c d p hp ((h p hp).1 hz)).trans (hf p hp ((h p hp).1 hz)).symm

theorem xOverlap_subset : xOverlap ⊆ diskWindow := fun _ h => ⟨h.2.1,h.2.2⟩
theorem yOverlap_subset : yOverlap ⊆ diskWindow := fun _ h => ⟨h.2.1,h.2.2⟩
theorem xyOverlap_subset : xyOverlap ⊆ diskWindow := fun _ h => xOverlap_subset h.1

theorem leftRight_source : (chartChange .lowerLeft .lowerRight).source = xOverlap :=
  chartChange_source_eq _ _ _ xOverlap_subset (fun _ h => leftRight_overlap_iff h)
theorem rightLeft_source : (chartChange .lowerRight .lowerLeft).source = xOverlap :=
  chartChange_source_eq _ _ _ xOverlap_subset (fun _ h => rightLeft_overlap_iff h)
theorem rightUpper_source : (chartChange .lowerRight .upperRight).source = yOverlap :=
  chartChange_source_eq _ _ _ yOverlap_subset (fun _ h => rightUpper_overlap_iff h)
theorem upperRight_source : (chartChange .upperRight .lowerRight).source = yOverlap :=
  chartChange_source_eq _ _ _ yOverlap_subset (fun _ h => upperRight_overlap_iff h)
theorem leftUpper_source : (chartChange .lowerLeft .upperRight).source = xyOverlap :=
  chartChange_source_eq _ _ _ xyOverlap_subset (fun _ h => leftUpper_overlap_iff h)
theorem upperLeft_source : (chartChange .upperRight .lowerLeft).source = xyOverlap :=
  chartChange_source_eq _ _ _ xyOverlap_subset (fun _ h => upperLeft_overlap_iff h)

theorem leftRight_change : EqOn (chartChange .lowerLeft .lowerRight) leftRight xOverlap :=
  chartChange_eqOn _ _ _ _ xOverlap_subset (fun _ h => leftRight_overlap_iff h)
    (fun p _ h => diskRead_leftRight p h)
theorem rightLeft_change : EqOn (chartChange .lowerRight .lowerLeft) rightLeft xOverlap :=
  chartChange_eqOn _ _ _ _ xOverlap_subset (fun _ h => rightLeft_overlap_iff h)
    (fun p _ h => diskRead_rightLeft p h)
theorem rightUpper_change : EqOn (chartChange .lowerRight .upperRight) rightUpper yOverlap :=
  chartChange_eqOn _ _ _ _ yOverlap_subset (fun _ h => rightUpper_overlap_iff h)
    (fun p _ h => diskRead_rightUpper p h)
theorem upperRight_change : EqOn (chartChange .upperRight .lowerRight) upperRight yOverlap :=
  chartChange_eqOn _ _ _ _ yOverlap_subset (fun _ h => upperRight_overlap_iff h)
    (fun p _ h => diskRead_upperRight p h)
theorem leftUpper_change : EqOn (chartChange .lowerLeft .upperRight) leftUpper xyOverlap :=
  chartChange_eqOn _ _ _ _ xyOverlap_subset (fun _ h => leftUpper_overlap_iff h)
    (fun p hl hu => diskRead_leftUpper p hl hu)
theorem upperLeft_change : EqOn (chartChange .upperRight .lowerLeft) upperLeft xyOverlap :=
  chartChange_eqOn _ _ _ _ xyOverlap_subset (fun _ h => upperLeft_overlap_iff h)
    (fun p hu hl => diskRead_upperLeft p hl hu)

theorem leftRight_change_analytic : AnalyticOnNhd ℝ (chartChange .lowerLeft .lowerRight) xOverlap :=
  leftRight_analyticOn.congr xOverlap_open leftRight_change.symm
theorem rightLeft_change_analytic : AnalyticOnNhd ℝ (chartChange .lowerRight .lowerLeft) xOverlap :=
  rightLeft_analyticOn.congr xOverlap_open rightLeft_change.symm
theorem rightUpper_change_analytic : AnalyticOnNhd ℝ (chartChange .lowerRight .upperRight) yOverlap :=
  rightUpper_analyticOn.congr yOverlap_open rightUpper_change.symm
theorem upperRight_change_analytic : AnalyticOnNhd ℝ (chartChange .upperRight .lowerRight) yOverlap :=
  upperRight_analyticOn.congr yOverlap_open upperRight_change.symm
theorem leftUpper_change_analytic : AnalyticOnNhd ℝ (chartChange .lowerLeft .upperRight) xyOverlap :=
  leftUpper_analyticOn.congr xyOverlap_open leftUpper_change.symm
theorem upperLeft_change_analytic : AnalyticOnNhd ℝ (chartChange .upperRight .lowerLeft) xyOverlap :=
  upperLeft_analyticOn.congr xyOverlap_open upperLeft_change.symm

theorem chartChange_self_analytic (c : Cell) :
    AnalyticOnNhd ℝ (chartChange c c) (chartChange c c).source := by
  intro z hz
  have he : (id : ℂ × ℂ → ℂ × ℂ) =ᶠ[𝓝 z] chartChange c c := by
    filter_upwards [(chartChange c c).open_source.mem_nhds hz] with w hw
    have ht : w ∈ (diskChart c).target := by
      rw [chartChange, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] at hw
      exact hw.1
    exact ((diskChart c).right_inv ht).symm
  exact analyticAt_id.congr he

theorem chartChange_analytic (c d : Cell) :
    AnalyticOnNhd ℝ (chartChange c d) (chartChange c d).source := by
  cases c <;> cases d
  · exact chartChange_self_analytic _
  · rw [leftRight_source]; exact leftRight_change_analytic
  · rw [leftUpper_source]; exact leftUpper_change_analytic
  · rw [rightLeft_source]; exact rightLeft_change_analytic
  · exact chartChange_self_analytic _
  · rw [rightUpper_source]; exact rightUpper_change_analytic
  · rw [upperLeft_source]; exact upperLeft_change_analytic
  · rw [upperRight_source]; exact upperRight_change_analytic
  · exact chartChange_self_analytic _

theorem chartChange_smooth (c d : Cell) :
    ContDiffOn ℝ ∞ (chartChange c d) (chartChange c d).source :=
  fun z hz => ((chartChange_analytic c d z hz).contDiffAt).contDiffWithinAt

#print axioms leftRight_source
#print axioms rightUpper_source
#print axioms leftUpper_source
#print axioms leftRight_change
#print axioms rightUpper_change
#print axioms leftUpper_change
#print axioms leftRight_change_analytic
#print axioms rightUpper_change_analytic
#print axioms leftUpper_change_analytic
#print axioms upperLeft_change_analytic
#print axioms chartChange_analytic
#print axioms chartChange_smooth

end
end ChenTeo.DiskGluing
