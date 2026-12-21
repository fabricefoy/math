import ChenTeoCollapsedOrbit
import KerrPolarBlowdown

open Set Filter Topology Metric
open scoped Topology
open ChenTeo.RodChart KKM.KerrBolt

namespace ChenTeo.CollapsedOrbit

noncomputable section

inductive Cell | lowerLeft | lowerRight | upperRight
deriving DecidableEq, Fintype

def x₀ (c : Cell) : ℝ := match c with | .lowerLeft => -1 | _ => -(65/72)
def y₀ (c : Cell) : ℝ := match c with | .upperRight => -1 | _ => -(39/25)
def signX (c : Cell) : ℝ := match c with | .lowerLeft => 1 | _ => -1
def signY (c : Cell) : ℝ := match c with | .upperRight => -1 | _ => 1

def widthX : ℝ := 7/72
def widthY : ℝ := 14/25

def radialX (c : Cell) (x : ℝ) : ℝ := signX c * (x-x₀ c)
def radialY (c : Cell) (y : ℝ) : ℝ := signY c * (y-y₀ c)

def coordinateX (c : Cell) (u : ℝ) : ℝ := x₀ c + signX c*u
def coordinateY (c : Cell) (w : ℝ) : ℝ := y₀ c + signY c*w

@[simp] theorem radialX_coordinateX (c : Cell) (u : ℝ) : radialX c (coordinateX c u) = u := by
  cases c <;> norm_num [radialX,coordinateX,signX,x₀] <;> ring
@[simp] theorem radialY_coordinateY (c : Cell) (w : ℝ) : radialY c (coordinateY c w) = w := by
  cases c <;> norm_num [radialY,coordinateY,signY,y₀] <;> ring
@[simp] theorem coordinateX_radialX (c : Cell) (x : ℝ) : coordinateX c (radialX c x) = x := by
  cases c <;> norm_num [radialX,coordinateX,signX,x₀] <;> ring
@[simp] theorem coordinateY_radialY (c : Cell) (y : ℝ) : coordinateY c (radialY c y) = y := by
  cases c <;> norm_num [radialY,coordinateY,signY,y₀] <;> ring

def cellSource (c : Cell) : Set Model :=
  {p | radialX c (radial p).1 < widthX ∧ radialY c (radial p).2 < widthY}

theorem cellSource_open (c : Cell) : IsOpen (cellSource c) := by
  have hx : Continuous (radialX c ∘ fun p : Model => (radial p).1) :=
    (by unfold radialX; fun_prop : Continuous (radialX c)).comp radial_continuous.fst
  have hy : Continuous (radialY c ∘ fun p : Model => (radial p).2) :=
    (by unfold radialY; fun_prop : Continuous (radialY c)).comp radial_continuous.snd
  exact (isOpen_lt hx continuous_const).inter (isOpen_lt hy continuous_const)

theorem cellSource_covers (p : Model) : ∃ c, p ∈ cellSource c := by
  obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩,h⟩ := radial_mem p
  by_cases hy : (radial p).2 = -1
  · refine ⟨.upperRight,?_⟩
    change radialX .upperRight (radial p).1 < widthX ∧ radialY .upperRight (radial p).2 < widthY
    simp only [radialX,radialY,signX,signY,x₀,y₀,widthX,widthY]
    constructor <;> linarith
  · by_cases hx : (radial p).1 = -(65/72)
    · refine ⟨.lowerRight,?_⟩
      change radialX .lowerRight (radial p).1 < widthX ∧ radialY .lowerRight (radial p).2 < widthY
      simp only [radialX,radialY,signX,signY,x₀,y₀,widthX,widthY]
      constructor <;> linarith [lt_of_le_of_ne hy₁ hy]
    · refine ⟨.lowerLeft,?_⟩
      change radialX .lowerLeft (radial p).1 < widthX ∧ radialY .lowerLeft (radial p).2 < widthY
      simp only [radialX,radialY,signX,signY,x₀,y₀,widthX,widthY]
      constructor <;> linarith [lt_of_le_of_ne hx₁ hx,lt_of_le_of_ne hy₁ hy]

private theorem parameters_nonnegative (c : Cell) (p : Model) :
    0 ≤ radialX c (radial p).1 ∧ 0 ≤ radialY c (radial p).2 := by
  obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩,_⟩ := radial_mem p
  cases c <;> simp only [radialX,radialY,signX,signY,x₀,y₀] <;> constructor <;> linarith

abbrev Angles := AddCircle circumference × AddCircle circumference
abbrev PolarPair := (NNReal × Circle) × (NNReal × Circle)

def angleBasis (c : Cell) : Angles ≃ₜ Angles :=
  match c with
  | .lowerLeft => Homeomorph.refl _
  | .lowerRight => {
      toFun := fun p => (p.1,p.1+p.2)
      invFun := fun p => (p.1,p.2-p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  | .upperRight => {
      toFun := fun p => (-p.2,p.1+p.2)
      invFun := fun p => (p.2+p.1,-p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by
        apply Prod.ext
        · simp
        · change p.2+p.1+-p.1 = p.2
          simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

def circumferenceCircle : AddCircle circumference ≃ₜ Circle :=
  AddCircle.homeomorphCircle (by unfold circumference; positivity)

def polarWindow : Set PolarPair :=
  {p | (p.1.1 : ℝ)^2 < widthX ∧ (p.2.1 : ℝ)^2 < widthY}

theorem polarWindow_open : IsOpen polarWindow := by
  have hx : Continuous (fun p : PolarPair => (p.1.1 : ℝ)^2) := by fun_prop
  have hy : Continuous (fun p : PolarPair => (p.2.1 : ℝ)^2) := by fun_prop
  exact (isOpen_lt hx continuous_const).inter (isOpen_lt hy continuous_const)

abbrev CellPreimage (c : Cell) := (project ⁻¹' cellSource c)

def polarRead (c : Cell) (p : CutOrbit) : PolarPair :=
  let a := angleBasis c (p.val.1,p.val.2.2.2)
  ((⟨Real.sqrt (radialX c p.val.2.1),Real.sqrt_nonneg _⟩,circumferenceCircle a.1),
    (⟨Real.sqrt (radialY c p.val.2.2.1),Real.sqrt_nonneg _⟩,circumferenceCircle a.2))

private theorem polarRead_mem (c : Cell) (p : CellPreimage c) : polarRead c p.val ∈ polarWindow := by
  have hh := parameters_nonnegative c (project p.val)
  have hp : radialX c (radial (project p.val)).1 < widthX ∧
      radialY c (radial (project p.val)).2 < widthY := p.property
  change (Real.sqrt (radialX c p.val.val.2.1))^2 < widthX ∧
      (Real.sqrt (radialY c p.val.val.2.2.1))^2 < widthY
  change 0 ≤ radialX c p.val.val.2.1 ∧ 0 ≤ radialY c p.val.val.2.2.1 at hh
  rw [Real.sq_sqrt hh.1,Real.sq_sqrt hh.2]
  exact hp

private def polarWrite (c : Cell) (p : PolarPair) : Orbit :=
  let a := (angleBasis c).symm (circumferenceCircle.symm p.1.2,circumferenceCircle.symm p.2.2)
  (a.1,(coordinateX c ((p.1.1 : ℝ)^2),(coordinateY c ((p.2.1 : ℝ)^2),a.2)))

private theorem polarWrite_mem (c : Cell) (p : polarWindow) :
    polarWrite c p.val ∈ closedSet ∧ 0 < gapOnOrbit (polarWrite c p.val) := by
  have h₁ : (p.val.1.1 : ℝ)^2 < widthX := p.property.1
  have h₂ : (p.val.2.1 : ℝ)^2 < widthY := p.property.2
  have h₃ := sq_nonneg (p.val.1.1 : ℝ)
  have h₄ := sq_nonneg (p.val.2.1 : ℝ)
  change (coordinateX c ((p.val.1.1 : ℝ)^2) ∈ Icc (-1 : ℝ) (-(65/72)) ∧
    coordinateY c ((p.val.2.1 : ℝ)^2) ∈ Icc (-(39/25) : ℝ) (-1)) ∧
    0 < coordinateX c ((p.val.1.1 : ℝ)^2)-coordinateY c ((p.val.2.1 : ℝ)^2)
  cases c <;> simp only [widthX,widthY] at h₁ h₂ <;>
    simp only [coordinateX,coordinateY,signX,signY,x₀,y₀,mem_Icc] <;>
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,by linarith⟩

private def polarWriteCut (c : Cell) (p : polarWindow) : CutOrbit :=
  ⟨polarWrite c p.val,polarWrite_mem c p⟩

private theorem polarWrite_cell (c : Cell) (p : polarWindow) : polarWriteCut c p ∈ CellPreimage c := by
  change radialX c (coordinateX c ((p.val.1.1 : ℝ)^2)) < widthX ∧
    radialY c (coordinateY c ((p.val.2.1 : ℝ)^2)) < widthY
  simpa only [radialX_coordinateX,radialY_coordinateY] using p.property

theorem polarRead_continuous (c : Cell) : Continuous (polarRead c) := by
  have h₁ : Continuous (fun p : CutOrbit =>
      (⟨Real.sqrt (radialX c p.val.2.1),Real.sqrt_nonneg _⟩ : NNReal)) := by
    apply Continuous.subtype_mk
    unfold radialX
    fun_prop
  have h₂ : Continuous (fun p : CutOrbit =>
      (⟨Real.sqrt (radialY c p.val.2.2.1),Real.sqrt_nonneg _⟩ : NNReal)) := by
    apply Continuous.subtype_mk
    unfold radialY
    fun_prop
  have h₃ : Continuous (fun p : CutOrbit => angleBasis c (p.val.1,p.val.2.2.2)) := by
    apply (angleBasis c).continuous.comp
    fun_prop
  exact (h₁.prodMk (circumferenceCircle.continuous.comp h₃.fst)).prodMk
    (h₂.prodMk (circumferenceCircle.continuous.comp h₃.snd))

private theorem polarWrite_continuous (c : Cell) : Continuous (polarWrite c) := by
  have h₁ : Continuous (fun p : PolarPair =>
      (angleBasis c).symm (circumferenceCircle.symm p.1.2,circumferenceCircle.symm p.2.2)) :=
    (angleBasis c).symm.continuous.comp
      ((circumferenceCircle.symm.continuous.comp continuous_fst.snd).prodMk
        (circumferenceCircle.symm.continuous.comp continuous_snd.snd))
  have hx : Continuous (fun p : PolarPair => coordinateX c ((p.1.1 : ℝ)^2)) := by
    unfold coordinateX
    fun_prop
  have hy : Continuous (fun p : PolarPair => coordinateY c ((p.2.1 : ℝ)^2)) := by
    unfold coordinateY
    fun_prop
  exact h₁.fst.prodMk (hx.prodMk (hy.prodMk h₁.snd))

/-- The three prequotient windows are actual products of two bounded
polar disks, in their adjacent rod bases. -/
def polarCell (c : Cell) : CellPreimage c ≃ₜ polarWindow where
  toFun p := ⟨polarRead c p.val,polarRead_mem c p⟩
  invFun p := ⟨polarWriteCut c p,polarWrite_cell c p⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have hp := parameters_nonnegative c (project p.val)
    change 0 ≤ radialX c p.val.val.2.1 ∧ 0 ≤ radialY c p.val.val.2.2.1 at hp
    simp only [polarWriteCut,polarWrite,polarRead,Homeomorph.symm_apply_apply,Prod.mk.eta,
      NNReal.coe_mk,Real.sq_sqrt hp.1,Real.sq_sqrt hp.2,coordinateX_radialX,coordinateY_radialY]
  right_inv p := by
    apply Subtype.ext
    unfold polarRead polarWriteCut polarWrite
    simp [Real.sqrt_sq,NNReal.coe_nonneg]
    exact Prod.ext (Prod.ext (NNReal.eq rfl) rfl) (Prod.ext (NNReal.eq rfl) rfl)
  continuous_toFun := ((polarRead_continuous c).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (((polarWrite_continuous c).comp continuous_subtype_val).subtype_mk _).subtype_mk _

#print axioms cellSource_covers
#print axioms polarCell

end
end ChenTeo.CollapsedOrbit
