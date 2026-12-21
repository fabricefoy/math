import ChenTeoPolarCells
import ChenTeoChartDescent
import ChenTeoFiberCompatibility

open Set Filter Topology
open scoped Topology
open ChenTeo.RodChart KKM.KerrBolt

namespace ChenTeo.CollapsedOrbit

noncomputable section
set_option maxHeartbeats 6000000
local instance : Fact (0 < circumference) := ⟨mul_pos (by norm_num [circumference]) Real.pi_pos⟩

abbrev Disks := ℂ × ℂ

def diskWindow : Set Disks := {p | ‖p.1‖^2 < widthX ∧ ‖p.2‖^2 < widthY}

theorem diskWindow_open : IsOpen diskWindow :=
  (isOpen_lt (continuous_fst.norm.pow 2) continuous_const).inter
    (isOpen_lt (continuous_snd.norm.pow 2) continuous_const)

def doubleBlowdown (p : PolarPair) : Disks := (polarBlowdown p.1,polarBlowdown p.2)

theorem doubleBlowdown_quotient : IsQuotientMap doubleBlowdown := by
  have hp : IsProperMap doubleBlowdown := polarBlowdown_proper.prodMap polarBlowdown_proper
  exact hp.isClosedMap.isQuotientMap hp.continuous
    (polarBlowdown_surjective.prodMap polarBlowdown_surjective)

theorem polarWindow_eq : polarWindow = doubleBlowdown ⁻¹' diskWindow := by
  ext p
  have h₁ := congrArg (fun r : NNReal => (r : ℝ)) (polarBlowdown_norm p.1)
  have h₂ := congrArg (fun r : NNReal => (r : ℝ)) (polarBlowdown_norm p.2)
  change (_ < widthX ∧ _ < widthY) ↔ ‖polarBlowdown p.1‖^2 < widthX ∧ ‖polarBlowdown p.2‖^2 < widthY
  change ‖polarBlowdown p.1‖ = _ at h₁
  change ‖polarBlowdown p.2‖ = _ at h₂
  rw [h₁,h₂]

def cellBlowdown (c : Cell) (p : CellPreimage c) : diskWindow :=
  (diskWindow.restrictPreimage doubleBlowdown) (Homeomorph.setCongr polarWindow_eq (polarCell c p))

theorem cellBlowdown_quotient (c : Cell) : IsQuotientMap (cellBlowdown c) :=
  (doubleBlowdown_quotient.restrictPreimage_isOpen diskWindow_open).comp
    (((polarCell c).trans (Homeomorph.setCongr polarWindow_eq)).isQuotientMap)

theorem cellBlowdown_value (c : Cell) (p : CellPreimage c) :
    (cellBlowdown c p : Disks) = doubleBlowdown (polarRead c p.val) := rfl

theorem cellBlowdown_fibers (c : Cell) (p q : CellPreimage c) :
    cellBlowdown c p = cellBlowdown c q ↔ project p.val = project q.val := by
  have hp := p.property
  have hq := q.property
  simp only [mem_preimage,cellSource,mem_setOf_eq,radial,project,Quotient.lift_mk] at hp hq
  rw [Subtype.ext_iff,cellBlowdown_value,cellBlowdown_value]
  have neg_toCircle (a : AddCircle circumference) : (-a).toCircle = a.toCircle⁻¹ := by
    have hh := AddCircle.toCircle_add (-a) a
    rw [neg_add_cancel, AddCircle.toCircle_zero] at hh
    exact (inv_eq_of_mul_eq_one_right ((mul_comm _ _).trans hh.symm :
      a.toCircle * (-a).toCircle = 1)).symm
  cases c
  · have he (a : CutOrbit) :
        doubleBlowdown (polarRead .lowerLeft a) = ChenTeo.FiberCompatibility.polar01 a := by
      simp [doubleBlowdown,polarRead,ChenTeo.FiberCompatibility.polar01,ChenTeo.DiskFibers.chart01,
        ChenTeo.DiskFibers.blow,ChenTeo.DiskFibers.disk,polarBlowdown,radialX,radialY,x₀,y₀,signX,
        signY,angleBasis,circumferenceCircle,AddCircle.homeomorphCircle_apply]
    rw [he,he]
    exact ChenTeo.FiberCompatibility.polar01_project (p := p.val) (q := q.val)
      ⟨by dsimp [radialX,signX,x₀,widthX] at hp; linarith [hp.1],
       by dsimp [radialY,signY,y₀,widthY] at hp; linarith [hp.2]⟩
      ⟨by dsimp [radialX,signX,x₀,widthX] at hq; linarith [hq.1],
       by dsimp [radialY,signY,y₀,widthY] at hq; linarith [hq.2]⟩
  · have he (a : CutOrbit) :
        doubleBlowdown (polarRead .lowerRight a) = ChenTeo.FiberCompatibility.polar21 a := by
      simp [doubleBlowdown,polarRead,ChenTeo.FiberCompatibility.polar21,ChenTeo.DiskFibers.chart21,
        radialX,radialY,x₀,y₀,signX,signY,angleBasis,circumferenceCircle,
        AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
      congr 1
    rw [he,he]
    exact ChenTeo.FiberCompatibility.polar21_project (p := p.val) (q := q.val)
      ⟨by dsimp [radialX,signX,x₀,widthX] at hp; linarith [hp.1],
       by dsimp [radialY,signY,y₀,widthY] at hp; linarith [hp.2]⟩
      ⟨by dsimp [radialX,signX,x₀,widthX] at hq; linarith [hq.1],
       by dsimp [radialY,signY,y₀,widthY] at hq; linarith [hq.2]⟩
  · have he (a : CutOrbit) :
        doubleBlowdown (polarRead .upperRight a) = ChenTeo.FiberCompatibility.polar23 a := by
      simp [doubleBlowdown,polarRead,ChenTeo.FiberCompatibility.polar23,ChenTeo.DiskFibers.chart23,
        radialX,radialY,x₀,y₀,signX,signY,angleBasis,circumferenceCircle,
        AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,neg_toCircle]
      congr 1
    rw [he,he]
    exact ChenTeo.FiberCompatibility.polar23_project (p := p.val) (q := q.val)
      ⟨by dsimp [radialX,signX,x₀,widthX] at hp; linarith [hp.1],
       by dsimp [radialY,signY,y₀,widthY] at hp; linarith [hp.2]⟩
      ⟨by dsimp [radialX,signX,x₀,widthX] at hq; linarith [hq.1],
       by dsimp [radialY,signY,y₀,widthY] at hq; linarith [hq.2]⟩

def cellHomeomorph (c : Cell) : cellSource c ≃ₜ diskWindow :=
  ChenTeo.ChartDescent.descend (project_quotient.restrictPreimage_isOpen (cellSource_open c))
    (cellBlowdown_quotient c) (fun p q => Subtype.ext_iff.trans (cellBlowdown_fibers c p q).symm)

theorem cellHomeomorph_apply (c : Cell) (p : CellPreimage c) :
    cellHomeomorph c ((cellSource c).restrictPreimage project p) = cellBlowdown c p :=
  ChenTeo.ChartDescent.descend_apply _ _ _ p

private instance : Nonempty diskWindow :=
  ⟨⟨(0,0),by norm_num [diskWindow,widthX,widthY]⟩⟩

private instance (c : Cell) : Nonempty (cellSource c) :=
  ⟨(cellHomeomorph c).symm (Classical.choice (inferInstance : Nonempty diskWindow))⟩

noncomputable def diskChart (c : Cell) : PartialHomeomorph Model Disks :=
  (((cellSource_open c).isOpenEmbedding_subtypeVal.toPartialHomeomorph Subtype.val).symm.trans
    (cellHomeomorph c).toPartialHomeomorph).trans
    (diskWindow_open.isOpenEmbedding_subtypeVal.toPartialHomeomorph Subtype.val)

theorem diskChart_source (c : Cell) : (diskChart c).source = cellSource c := by
  simp [diskChart,PartialHomeomorph.trans_source]

theorem diskChart_target (c : Cell) : (diskChart c).target = diskWindow := by
  simp [diskChart,PartialHomeomorph.trans_target]

theorem diskChart_on_orbit (c : Cell) (p : CellPreimage c) :
    diskChart c (project p.val) = doubleBlowdown (polarRead c p.val) := by
  have hsrc := p.property
  unfold diskChart
  simp only [PartialHomeomorph.trans_apply,Homeomorph.toPartialHomeomorph_apply,
    IsOpenEmbedding.toPartialHomeomorph_apply]
  have he : ((cellSource_open c).isOpenEmbedding_subtypeVal.toPartialHomeomorph Subtype.val).symm
      (project p.val) = (cellSource c).restrictPreimage project p := by
    simpa only using ((cellSource_open c).isOpenEmbedding_subtypeVal.toPartialHomeomorph_left_inv
      (f := (Subtype.val : cellSource c → Model)) (x := (cellSource c).restrictPreimage project p))
  rw [he,cellHomeomorph_apply]
  exact cellBlowdown_value c p

#print axioms diskChart_source
#print axioms diskChart_target
#print axioms diskChart_on_orbit

end
end ChenTeo.CollapsedOrbit
