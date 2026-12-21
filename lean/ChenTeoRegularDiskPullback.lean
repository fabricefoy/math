import ChenTeoCellTensor
import ChenTeoCellPositivity
import ChenTeoPolarCells
import ChenTeoDiskCharts
import ChenTeoCellConnection
import ChenTeoRegularAtlas

open Set Filter
open scoped Topology
open ChenTeo.CollapsedOrbit
open ChenTeo.CollapsedOrbit.Tensor

namespace ChenTeo.RegularDiskPullback
noncomputable section
abbrev X := ChenTeo.FivePair.Z

def cx (i j : Fin 4) (p : X) := Real.sqrt (p i) * Real.cos (p j)
def sx (i j : Fin 4) (p : X) := Real.sqrt (p i) * Real.sin (p j)

theorem cx_deriv {i j : Fin 4} {p : X} (hp : 0 < p i) (v : X) :
    fderiv ℝ (cx i j) p v =
      v i / (2 * Real.sqrt (p i)) * Real.cos (p j) -
        Real.sqrt (p i) * Real.sin (p j) * v j := by
  have hi := (ContinuousLinearMap.proj (R := ℝ) i : X →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hj := (ContinuousLinearMap.proj (R := ℝ) j : X →L[ℝ] ℝ).hasFDerivAt (x := p)
  have h := (hi.sqrt hp.ne').mul hj.cos
  change HasFDerivAt (cx i j) _ p at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem sx_deriv {i j : Fin 4} {p : X} (hp : 0 < p i) (v : X) :
    fderiv ℝ (sx i j) p v =
      v i / (2 * Real.sqrt (p i)) * Real.sin (p j) +
        Real.sqrt (p i) * Real.cos (p j) * v j := by
  have hi := (ContinuousLinearMap.proj (R := ℝ) i : X →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hj := (ContinuousLinearMap.proj (R := ℝ) j : X →L[ℝ] ℝ).hasFDerivAt (x := p)
  have h := (hi.sqrt hp.ne').mul hj.sin
  change HasFDerivAt (sx i j) _ p at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Local polar lift in squared radii and adapted real angles. -/
def diskMap (p : X) : X := ![cx 0 2 p, sx 0 2 p, cx 1 3 p, sx 1 3 p]

def diskVel (p v : X) : X :=
  ![v 0 / (2 * Real.sqrt (p 0)) * Real.cos (p 2) - Real.sqrt (p 0) * Real.sin (p 2) * v 2,
    v 0 / (2 * Real.sqrt (p 0)) * Real.sin (p 2) + Real.sqrt (p 0) * Real.cos (p 2) * v 2,
    v 1 / (2 * Real.sqrt (p 1)) * Real.cos (p 3) - Real.sqrt (p 1) * Real.sin (p 3) * v 3,
    v 1 / (2 * Real.sqrt (p 1)) * Real.sin (p 3) + Real.sqrt (p 1) * Real.cos (p 3) * v 3]

theorem disk_smooth {p : X} (h₀ : 0 < p 0) (h₁ : 0 < p 1) :
    ContDiffAt ℝ ⊤ diskMap p := by
  apply contDiffAt_pi.mpr
  intro i
  have hj (i : Fin 4) : ContDiffAt ℝ ⊤ (fun p : X => p i) p :=
    (ContinuousLinearMap.proj (R := ℝ) i : X →L[ℝ] ℝ).contDiff.contDiffAt
  have h₀' : ContDiffAt ℝ ⊤ (fun p : X => Real.sqrt (p 0)) p :=
    (hj 0).sqrt h₀.ne'
  have h₁' : ContDiffAt ℝ ⊤ (fun p : X => Real.sqrt (p 1)) p :=
    (hj 1).sqrt h₁.ne'
  fin_cases i
  · exact h₀'.mul (hj 2).cos
  · exact h₀'.mul (hj 2).sin
  · exact h₁'.mul (hj 3).cos
  · exact h₁'.mul (hj 3).sin

theorem disk_deriv {p : X} (h₀ : 0 < p 0) (h₁ : 0 < p 1) (v : X) :
    fderiv ℝ diskMap p v = diskVel p v := by
  have hd (i : Fin 4) : DifferentiableAt ℝ (fun p => diskMap p i) p :=
    (contDiffAt_pi.mp (disk_smooth h₀ h₁) i).differentiableAt (by simp)
  change (fderiv ℝ (fun p i => diskMap p i) p) v = _
  rw [fderiv_pi hd]
  ext i
  fin_cases i <;> simp [diskMap, diskVel, cx_deriv h₀, sx_deriv h₀,
    cx_deriv h₁, sx_deriv h₁]

private theorem plane_algebra (r θ a b : ℝ) :
    (a*Real.cos θ-r*Real.sin θ*b)^2 + (a*Real.sin θ+r*Real.cos θ*b)^2 = a^2+r^2*b^2 ∧
    (r*Real.cos θ)*(a*Real.cos θ-r*Real.sin θ*b) +
      (r*Real.sin θ)*(a*Real.sin θ+r*Real.cos θ*b) = r*a ∧
    (r*Real.cos θ)*(a*Real.sin θ+r*Real.cos θ*b) -
      (r*Real.sin θ)*(a*Real.cos θ-r*Real.sin θ*b) = r^2*b := by
  have h := Real.sin_sq_add_cos_sq θ
  constructor
  · linear_combination (a^2+r^2*b^2) * h
  constructor
  · linear_combination (r*a) * h
  · linear_combination (r^2*b) * h

theorem disk_plane_identities {p : X} (h₀ : 0 < p 0) (h₁ : 0 < p 1) (v : X) :
    let z := diskMap p
    let w := fderiv ℝ diskMap p v
    w 0 ^ 2 + w 1 ^ 2 = (v 0 / (2*Real.sqrt (p 0)))^2 + p 0 * (v 2)^2 ∧
    w 2 ^ 2 + w 3 ^ 2 = (v 1 / (2*Real.sqrt (p 1)))^2 + p 1 * (v 3)^2 ∧
    z 0 * w 0 + z 1 * w 1 = v 0 / 2 ∧ z 2 * w 2 + z 3 * w 3 = v 1 / 2 ∧
    ChenTeo.Junction.angular₁ z w = p 0 * v 2 ∧
    ChenTeo.Junction.angular₂ z w = p 1 * v 3 := by
  dsimp only
  rw [disk_deriv h₀ h₁]
  obtain ⟨ha,hb,hc⟩ := plane_algebra (Real.sqrt (p 0)) (p 2) (v 0 / (2*Real.sqrt (p 0))) (v 2)
  obtain ⟨hd,he,hf⟩ := plane_algebra (Real.sqrt (p 1)) (p 3) (v 1 / (2*Real.sqrt (p 1))) (v 3)
  rw [Real.sq_sqrt h₀.le] at ha hc
  rw [Real.sq_sqrt h₁.le] at hd hf
  have h₀' : Real.sqrt (p 0) * (v 0 / (2*Real.sqrt (p 0))) = v 0 / 2 := by
    field_simp [ne_of_gt (Real.sqrt_pos.2 h₀)] <;> ring
  have h₁' : Real.sqrt (p 1) * (v 1 / (2*Real.sqrt (p 1))) = v 1 / 2 := by
    field_simp [ne_of_gt (Real.sqrt_pos.2 h₁)] <;> ring
  rw [h₀'] at hb
  rw [h₁'] at he
  simpa [diskMap, diskVel, cx, sx, ChenTeo.Junction.angular₁, ChenTeo.Junction.angular₂] using
    (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨ha,hd,hb,he,hc,hf⟩)

theorem disk_radius {p : X} (h₀ : 0 < p 0) (h₁ : 0 < p 1) :
    radiusState (diskMap p) = (p 0,p 1) := by
  have aux (u θ : ℝ) (hu : 0 ≤ u) :
      (Real.sqrt u * Real.cos θ)^2 + (Real.sqrt u * Real.sin θ)^2 = u := by
    calc
      _ = (Real.sqrt u)^2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = u := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sq_sqrt hu]
  exact Prod.ext (aux _ _ h₀.le) (aux _ _ h₁.le)

/-- Pullback of the Cartesian tensor in the regular polar lift, on squared-radius coordinates. -/
theorem disk_metric (c : Cell) {p : X} (h₀ : 0 < p 0) (h₁ : 0 < p 1) (v : X) :
    cartesian c (diskMap p) (fderiv ℝ diskMap p v) (fderiv ℝ diskMap p v) =
      coeffX c (p 0,p 1) * (v 0 / (2*Real.sqrt (p 0)))^2 +
      coeffY c (p 0,p 1) * (v 1 / (2*Real.sqrt (p 1)))^2 +
      p 0 * angleX c (p 0,p 1) * (v 2)^2 +
      2*p 0*p 1*changeXY c (p 0,p 1)*v 2*v 3 +
      p 1 * angleY c (p 0,p 1) * (v 3)^2 := by
  obtain ⟨ha,hb,_,_,hc,hd⟩ := disk_plane_identities h₀ h₁ v
  have ha' : (fderiv ℝ diskMap p v) 0 * (fderiv ℝ diskMap p v) 0 +
      (fderiv ℝ diskMap p v) 1 * (fderiv ℝ diskMap p v) 1 =
        (v 0 / (2*Real.sqrt (p 0)))^2 + p 0 * (v 2)^2 := by
    simpa only [pow_two] using ha
  have hb' : (fderiv ℝ diskMap p v) 2 * (fderiv ℝ diskMap p v) 2 +
      (fderiv ℝ diskMap p v) 3 * (fderiv ℝ diskMap p v) 3 =
        (v 1 / (2*Real.sqrt (p 1)))^2 + p 1 * (v 3)^2 := by
    simpa only [pow_two] using hb
  unfold cartesian ChenTeo.FivePair.pair
  simp only [Function.comp_apply, disk_radius h₀ h₁]
  rw [ha',hb',hc,hd]
  unfold angleX angleY
  ring

open ChenTeo.RodChart


def angA (z : X) : ℝ :=
  ((rod₁.2 : ℝ)*z 2-(rod₁.1 : ℝ)*z 3) /
    ((rod₀.1 : ℝ)*(rod₁.2 : ℝ)-(rod₀.2 : ℝ)*(rod₁.1 : ℝ))
def angB (z : X) : ℝ :=
  ((rod₀.1 : ℝ)*z 3-(rod₀.2 : ℝ)*z 2) /
    ((rod₀.1 : ℝ)*(rod₁.2 : ℝ)-(rod₀.2 : ℝ)*(rod₁.1 : ℝ))

theorem angles_rod (z : X) : angA z = (rodCoordinates z).1 ∧
    angB z = (rodCoordinates z).2.2.2 := by
  constructor
  · change angA z = ((rod₁.2 : ℝ)*z 2-(rod₁.1 : ℝ)*z 3) /
      ((rod₀.1 : ℝ)*(rod₁.2 : ℝ)-(rod₁.1 : ℝ)*(rod₀.2 : ℝ))
    unfold angA
    ring
  · change angB z = ((rod₀.1 : ℝ)*z 3-(rod₀.2 : ℝ)*z 2) /
      ((rod₀.1 : ℝ)*(rod₁.2 : ℝ)-(rod₁.1 : ℝ)*(rod₀.2 : ℝ))
    unfold angB
    ring

def adapt (c : Cell) (a b : ℝ) : ℝ × ℝ := match c with
  | .lowerLeft => (a,b)
  | .lowerRight => (a,a+b)
  | .upperRight => (-b,a+b)

def rawLinear (c : Cell) : X →ₗ[ℝ] X where
  toFun z := ![signX c*z 0, signY c*z 1,
    (adapt c (angA z) (angB z)).1, (adapt c (angA z) (angB z)).2]
  map_add' z w := by
    cases c <;> ext i <;> fin_cases i <;>
      simp [signX,signY,adapt,angA,angB,Pi.add_apply] <;> ring
  map_smul' r z := by
    cases c <;> ext i <;> fin_cases i <;>
      simp [signX,signY,adapt,angA,angB,Pi.smul_apply,smul_eq_mul] <;> ring

def rawLift (c : Cell) (z : X) : X :=
  rawLinear c z + ![-signX c*x₀ c,-signY c*y₀ c,0,0]

theorem rawLift_values (c : Cell) (z : X) :
    rawLift c z = ![radialX c (z 0),radialY c (z 1),
      (adapt c (angA z) (angB z)).1,(adapt c (angA z) (angB z)).2] := by
  ext i
  fin_cases i <;> simp [rawLift,rawLinear,radialX,radialY] <;> ring

theorem rawLift_smooth (c : Cell) (z : X) : ContDiffAt ℝ ⊤ (rawLift c) z :=
  (rawLinear c).toContinuousLinearMap.contDiff.contDiffAt.add contDiffAt_const

theorem rawLift_deriv (c : Cell) (z v : X) :
    fderiv ℝ (rawLift c) z v = rawLinear c v := by
  have h : HasFDerivAt (rawLift c) (rawLinear c).toContinuousLinearMap z :=
    (rawLinear c).toContinuousLinearMap.hasFDerivAt.add_const _
  rw [h.fderiv]
  rfl

theorem transition_deriv (c : Cell) {z : X} (h₀ : 0 < radialX c (z 0))
    (h₁ : 0 < radialY c (z 1)) (v : X) :
    fderiv ℝ (diskMap ∘ rawLift c) z v = diskVel (rawLift c z) (rawLinear c v) := by
  have hp : 0 < rawLift c z 0 := by simpa [rawLift_values] using h₀
  have hq : 0 < rawLift c z 1 := by simpa [rawLift_values] using h₁
  rw [fderiv_comp z ((disk_smooth hp hq).differentiableAt (by simp))
    ((rawLift_smooth c z).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    rawLift_deriv, disk_deriv hp hq]

private instance : Fact (0 < circumference) := ⟨mul_pos (by norm_num [circumference]) Real.pi_pos⟩

private theorem circle_mk (a : ℝ) : circumferenceCircle (a : AddCircle circumference) = Circle.exp a := by
  simp [circumferenceCircle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    circumference, Real.pi_ne_zero]

private theorem circle_axes (r s : NNReal) (a b : ℝ) :
    Tensor.toAxes (KKM.KerrBolt.polarBlowdown (r,Circle.exp a),
      KKM.KerrBolt.polarBlowdown (s,Circle.exp b)) =
      ![(r : ℝ)*Real.cos a,(r : ℝ)*Real.sin a,(s : ℝ)*Real.cos b,(s : ℝ)*Real.sin b] := by
  ext i
  fin_cases i <;> simp [Tensor.toAxes, KKM.KerrBolt.polarBlowdown, Circle.coe_exp,
    Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

theorem raw_disk_value (c : Cell) (p : CutOrbit) (z : X)
    (hp : p.val = ChenTeo.RodChart.project z) :
    diskMap (rawLift c z) = Tensor.toAxes (doubleBlowdown (polarRead c p)) := by
  rw [rawLift_values]
  have hx : (rodCoordinates z).2.1 = z 0 := rfl
  have hy : (rodCoordinates z).2.2.1 = z 1 := rfl
  have ha := (angles_rod z).1
  have hb := (angles_rod z).2
  simp only [doubleBlowdown,polarRead,hp]
  cases c
  · change _ = Tensor.toAxes (KKM.KerrBolt.polarBlowdown
      (⟨Real.sqrt (radialX .lowerLeft (z 0)), Real.sqrt_nonneg _⟩, circumferenceCircle ↑(rodCoordinates z).1),
      KKM.KerrBolt.polarBlowdown
      (⟨Real.sqrt (radialY .lowerLeft (z 1)), Real.sqrt_nonneg _⟩, circumferenceCircle ↑(rodCoordinates z).2.2.2))
    rw [← ha, ← hb, circle_mk, circle_mk]
    simpa [diskMap,cx,sx,adapt] using
      (circle_axes ⟨Real.sqrt (radialX .lowerLeft (z 0)),Real.sqrt_nonneg _⟩
        ⟨Real.sqrt (radialY .lowerLeft (z 1)),Real.sqrt_nonneg _⟩ (angA z) (angB z)).symm
  · change _ = Tensor.toAxes (KKM.KerrBolt.polarBlowdown
      (⟨Real.sqrt (radialX .lowerRight (z 0)), Real.sqrt_nonneg _⟩, circumferenceCircle ↑(rodCoordinates z).1),
      KKM.KerrBolt.polarBlowdown
      (⟨Real.sqrt (radialY .lowerRight (z 1)), Real.sqrt_nonneg _⟩,
        circumferenceCircle (↑(rodCoordinates z).1 + ↑(rodCoordinates z).2.2.2)))
    rw [← ha, ← hb, ← QuotientAddGroup.mk_add, circle_mk, circle_mk]
    simpa [diskMap,cx,sx,adapt] using
      (circle_axes ⟨Real.sqrt (radialX .lowerRight (z 0)),Real.sqrt_nonneg _⟩
        ⟨Real.sqrt (radialY .lowerRight (z 1)),Real.sqrt_nonneg _⟩ (angA z) (angA z + angB z)).symm
  · change _ = Tensor.toAxes (KKM.KerrBolt.polarBlowdown
      (⟨Real.sqrt (radialX .upperRight (z 0)), Real.sqrt_nonneg _⟩, circumferenceCircle (-↑(rodCoordinates z).2.2.2)),
      KKM.KerrBolt.polarBlowdown
      (⟨Real.sqrt (radialY .upperRight (z 1)), Real.sqrt_nonneg _⟩,
        circumferenceCircle (↑(rodCoordinates z).1 + ↑(rodCoordinates z).2.2.2)))
    rw [← ha, ← hb, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add, circle_mk, circle_mk]
    simpa [diskMap,cx,sx,adapt] using
      (circle_axes ⟨Real.sqrt (radialX .upperRight (z 0)),Real.sqrt_nonneg _⟩
        ⟨Real.sqrt (radialY .upperRight (z 1)),Real.sqrt_nonneg _⟩ (-angB z) (angA z + angB z)).symm

open ChenTeo
open KKM.ShortGeodesicChart

private def cutAt {z : X} (hz : z ∈ regularRectangle) : CutOrbit :=
  ⟨ChenTeo.RodChart.project z, by
    change (z 0 ∈ Icc (-1 : ℝ) (-(65/72)) ∧ z 1 ∈ Icc (-(39/25) : ℝ) (-1)) ∧
      0 < z 0 - z 1
    exact ⟨⟨⟨hz.1.le,hz.2.1.le⟩,⟨hz.2.2.1.le,hz.2.2.2.le⟩⟩,by linarith [hz.1,hz.2.2.2]⟩⟩

private theorem inclusion_cutAt {z : X} (hz : z ∈ regularRectangle) (r : RegularOrbit)
    (hr : (r : Orbit) = ChenTeo.RodChart.project z) :
    regularInclusion r = ChenTeo.CollapsedOrbit.project (cutAt hz) := by
  change ChenTeo.CollapsedOrbit.project _ = ChenTeo.CollapsedOrbit.project _
  congr 1
  exact Subtype.ext hr

/-- The regular atlas to Cartesian disk transition, expressed in the marked linear frame. -/
def actualTransition (c : Cell) (i : ℝ × ℝ) (x : Euclidean) : X :=
  Tensor.toAxes (diskChart c (regularInclusion ((atlasChart i).symm x)))

theorem actualTransition_eq (c : Cell) (i : ℝ × ℝ) {x : Euclidean}
    (hx : x ∈ (atlasChart i).target)
    (hc : regularInclusion ((atlasChart i).symm x) ∈ cellSource c) :
    actualTransition c i x = diskMap (rawLift c (normalCoordinates x)) := by
  have hz : normalCoordinates x ∈ regularRectangle :=
    patchAt_source_regular i (atlasChart_raw_source i hx)
  let p := cutAt hz
  have hp : (p : Orbit) = ChenTeo.RodChart.project (normalCoordinates x) := rfl
  have he : regularInclusion ((atlasChart i).symm x) = ChenTeo.CollapsedOrbit.project p :=
    inclusion_cutAt hz _ (atlasChart_symm_project i hx)
  have hp' : p ∈ CellPreimage c := by
    change ChenTeo.CollapsedOrbit.project p ∈ cellSource c
    rwa [← he]
  unfold actualTransition
  rw [he, diskChart_on_orbit c ⟨p,hp'⟩]
  exact (raw_disk_value c p _ hp).symm

theorem actualTransition_germ (c : Cell) (i : ℝ × ℝ) {x : Euclidean}
    (hx : x ∈ (atlasChart i).target)
    (hc : regularInclusion ((atlasChart i).symm x) ∈ cellSource c) :
    actualTransition c i =ᶠ[𝓝 x] fun y => diskMap (rawLift c (normalCoordinates y)) := by
  have hcont : ContinuousAt (fun y => regularInclusion ((atlasChart i).symm y)) x :=
    regularInclusion_openEmbedding.continuous.continuousAt.comp ((atlasChart i).continuousAt_symm hx)
  filter_upwards [(atlasChart i).open_target.mem_nhds hx,
    hcont.preimage_mem_nhds ((cellSource_open c).mem_nhds hc)] with y hy hyc
  exact actualTransition_eq c i hy hyc

theorem actualTransition_smooth (c : Cell) (i : ℝ × ℝ) {x : Euclidean}
    (hx : x ∈ (atlasChart i).target)
    (hc : regularInclusion ((atlasChart i).symm x) ∈ cellSource c) :
    ContDiffAt ℝ ⊤ (actualTransition c i) x := by
  have hz : normalCoordinates x ∈ regularRectangle :=
    patchAt_source_regular i (atlasChart_raw_source i hx)
  have h₀ : 0 < radialX c (normalCoordinates x 0) := by
    cases c <;> simp only [radialX,signX,x₀] <;> dsimp [regularRectangle] at hz <;> linarith [hz.1,hz.2.1]
  have h₁ : 0 < radialY c (normalCoordinates x 1) := by
    cases c <;> simp only [radialY,signY,y₀] <;> dsimp [regularRectangle] at hz <;> linarith [hz.2.2.1,hz.2.2.2]
  have hp : 0 < rawLift c (normalCoordinates x) 0 := by simpa [rawLift_values] using h₀
  have hq : 0 < rawLift c (normalCoordinates x) 1 := by simpa [rawLift_values] using h₁
  have hs : ContDiffAt ℝ ⊤ (fun y => diskMap (rawLift c (normalCoordinates y))) x := by
    change ContDiffAt ℝ ⊤ (diskMap ∘ rawLift c ∘ normalCoordinates) x
    exact (disk_smooth hp hq).comp x
      ((rawLift_smooth c _).comp x normalCoordinates.contDiff.contDiffAt)
  exact hs.congr_of_eventuallyEq (actualTransition_germ c i hx hc)

private theorem radial_positive (c : Cell) {z : X} (hz : z ∈ regularRectangle) :
    0 < radialX c (z 0) ∧ 0 < radialY c (z 1) := by
  change -1 < z 0 ∧ z 0 < -(65/72 : ℝ) ∧ -(39/25 : ℝ) < z 1 ∧ z 1 < -1 at hz
  cases c <;> simp only [radialX,radialY,signX,signY,x₀,y₀] <;>
    constructor <;> linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]

theorem actualTransition_deriv (c : Cell) (i : ℝ × ℝ) {x : Euclidean}
    (hx : x ∈ (atlasChart i).target)
    (hc : regularInclusion ((atlasChart i).symm x) ∈ cellSource c) (v : Euclidean) :
    fderiv ℝ (actualTransition c i) x v =
      diskVel (rawLift c (normalCoordinates x)) (rawLinear c (normalCoordinates v)) := by
  have hz := radial_positive c (patchAt_source_regular i (atlasChart_raw_source i hx))
  have hp : 0 < rawLift c (normalCoordinates x) 0 := by simpa [rawLift_values] using hz.1
  have hq : 0 < rawLift c (normalCoordinates x) 1 := by simpa [rawLift_values] using hz.2
  rw [(actualTransition_germ c i hx hc).fderiv_eq]
  change fderiv ℝ ((diskMap ∘ rawLift c) ∘ normalCoordinates) x v = _
  rw [fderiv_comp x
    (((disk_smooth hp hq).differentiableAt (by simp)).comp _
      ((rawLift_smooth c _).differentiableAt (by simp)))
    normalCoordinates.differentiableAt, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (diskMap ∘ rawLift c) (normalCoordinates x)
    (fderiv ℝ (⇑normalCoordinates) x v) = _
  rw [normalCoordinates.fderiv]
  exact transition_deriv c hz.1 hz.2 _

/-- The actual transition pulls the disk metric back to the regular chart expression. -/
theorem actualTransition_metric (c : Cell) (i : ℝ × ℝ) {x : Euclidean}
    (hx : x ∈ (atlasChart i).target)
    (hc : regularInclusion ((atlasChart i).symm x) ∈ cellSource c) (v : Euclidean) :
    let p := rawLift c (normalCoordinates x)
    let w := rawLinear c (normalCoordinates v)
    (cellConnection c).g
      (normalCoordinates.symm (actualTransition c i x))
      (normalCoordinates.symm (fderiv ℝ (actualTransition c i) x v))
      (normalCoordinates.symm (fderiv ℝ (actualTransition c i) x v)) =
      coeffX c (p 0,p 1) * (w 0 / (2*Real.sqrt (p 0)))^2 +
      coeffY c (p 0,p 1) * (w 1 / (2*Real.sqrt (p 1)))^2 +
      p 0 * angleX c (p 0,p 1) * (w 2)^2 +
      2*p 0*p 1*changeXY c (p 0,p 1)*w 2*w 3 +
      p 1 * angleY c (p 0,p 1) * (w 3)^2 := by
  dsimp only
  rw [Tensor.cellConnection_g]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hz := radial_positive c (patchAt_source_regular i (atlasChart_raw_source i hx))
  have hp : 0 < rawLift c (normalCoordinates x) 0 := by simpa [rawLift_values] using hz.1
  have hq : 0 < rawLift c (normalCoordinates x) 1 := by simpa [rawLift_values] using hz.2
  rw [actualTransition_eq c i hx hc, actualTransition_deriv c i hx hc]
  rw [← disk_deriv hp hq]
  exact disk_metric c hp hq _

private theorem coeff_forms (c : Cell) (p : State) :
    coeffX c p = 4*PolarExtension.H (coordinateX c p.1) (coordinateY c p.2) /
      (((coordinateX c p.1)-(coordinateY c p.2))^3*xRest c (coordinateX c p.1)) ∧
    coeffY c p = -4*PolarExtension.H (coordinateX c p.1) (coordinateY c p.2) /
      (((coordinateX c p.1)-(coordinateY c p.2))^3*yRest c (coordinateY c p.2)) := by
  cases c <;> exact ⟨rfl,rfl⟩

private theorem plane_scale (h u d r s v : ℝ) (hu : 0 < u) (hd : d ≠ 0) (hr : r ≠ 0)
    (hs : s^2 = 1) :
    (4*h/(d*r)) * (s*v/(2*Real.sqrt u))^2 = h/(d*(u*r))*v^2 := by
  have hu' := (Real.sqrt_pos.2 hu).ne'
  field_simp
  simp only [mul_pow, hs, Real.sq_sqrt hu.le, one_mul]
  ring

private theorem signs_sq (c : Cell) : (signX c)^2 = 1 ∧ (signY c)^2 = 1 := by
  cases c <;> norm_num [signX,signY]

private theorem physical_vel (c : Cell) (v : X) :
    alphaX c * rawLinear c v 2 + alphaY c * rawLinear c v 3 = v 2 ∧
    betaX c * rawLinear c v 2 + betaY c * rawLinear c v 3 = v 3 := by
  obtain ⟨ha,hc,hb,hd⟩ := PolarExtension.rod0_coordinates
  have hn : (rod₀.1 : ℝ)*(rod₁.2 : ℝ)-(rod₀.2 : ℝ)*(rod₁.1 : ℝ) ≠ 0 := by
    rw [ha,hb,hc,hd]
    norm_num [PolarExtension.a,PolarExtension.b,PolarExtension.c,PolarExtension.d]
  cases c <;> simp [rawLinear,signX,signY,adapt,angA,angB,alphaX,alphaY,betaX,betaY,
    ha,hb,hc,hd] <;> constructor <;>
      norm_num [PolarExtension.a,PolarExtension.b,PolarExtension.c,PolarExtension.d] at * <;> ring

private theorem raw_radial_state (c : Cell) {z : X} (hz : z ∈ regularRectangle) :
    (radialX c (z 0), radialY c (z 1)) ∈ regularStates := by
  change -1 < z 0 ∧ z 0 < -(65/72 : ℝ) ∧ -(39/25 : ℝ) < z 1 ∧ z 1 < -1 at hz
  cases c <;> simp only [regularStates,mem_prod,mem_Ioo,radialX,radialY,signX,signY,x₀,y₀,
    widthX,widthY] <;> constructor <;> constructor <;> linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]

private theorem radial_blocks (c : Cell) {z : X} (hz : z ∈ regularRectangle) (v : X) :
    let p := (radialX c (z 0),radialY c (z 1))
    coeffX c p * ((rawLinear c v) 0 / (2*Real.sqrt p.1))^2 =
      PolarExtension.H (z 0) (z 1) / (((z 0-z 1)^3)*((z 0+1)*PolarExtension.L (z 0))) * (v 0)^2 ∧
    coeffY c p * ((rawLinear c v) 1 / (2*Real.sqrt p.2))^2 =
      PolarExtension.D (z 0) (z 1) * (v 1)^2 := by
  dsimp only
  have hp := raw_radial_state c hz
  have hs := radial_positive c hz
  obtain ⟨_,_,hsep,hr,ht⟩ := base_bounds c
    (show (radialX c (z 0),radialY c (z 1)) ∈ states from
      ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2.1.le,hp.2.2⟩)
  simp only [coordinateX_radialX,coordinateY_radialY] at hsep hr ht
  have hx := (xRest_factor c (z 0)).symm
  have hy := (yRest_factor c (z 1)).symm
  obtain ⟨ha,hb⟩ := coeff_forms c (radialX c (z 0),radialY c (z 1))
  simp only [coordinateX_radialX,coordinateY_radialY] at ha hb
  have hv₀ : rawLinear c v 0 = signX c * v 0 := rfl
  have hv₁ : rawLinear c v 1 = signY c * v 1 := rfl
  rw [ha,hb,hv₀,hv₁]
  constructor
  · rw [plane_scale _ _ _ _ _ _ hs.1 (pow_ne_zero _ (sub_pos.mpr hsep).ne') hr.ne'
      (signs_sq c).1, hx]
  · have hh := plane_scale (-(PolarExtension.H (z 0) (z 1))) (radialY c (z 1))
      ((z 0-z 1)^3) (yRest c (z 1)) (signY c) (v 1) hs.2
      (pow_ne_zero _ (sub_pos.mpr hsep).ne') ht.ne (signs_sq c).2
    rw [hy] at hh
    unfold PolarExtension.D
    convert hh using 1 <;> ring

private theorem regular_expression (c : Cell) {z : X} (hz : z ∈ regularRectangle) (v : X) :
    let p := (radialX c (z 0),radialY c (z 1))
    let w := rawLinear c v
    coeffX c p * (w 0 / (2*Real.sqrt p.1))^2 +
      coeffY c p * (w 1 / (2*Real.sqrt p.2))^2 +
      p.1 * angleX c p * (w 2)^2 +
      2*p.1*p.2*changeXY c p*w 2*w 3 + p.2*angleY c p*(w 3)^2 =
      dotProduct v (Matrix.mulVec (ChenTeo.metric z) v) := by
  dsimp only
  have ha := regular_angular c (raw_radial_state c hz) (rawLinear c v 2) (rawLinear c v 3)
  dsimp only at ha
  simp only [coordinateX_radialX,coordinateY_radialY,(physical_vel c v).1,
    (physical_vel c v).2] at ha
  obtain ⟨hr,hs⟩ := radial_blocks c hz v
  dsimp only at hr hs
  rw [PolarExtension.original_quadratic,hr,hs]
  linear_combination -ha

/-- On the actual regular atlas overlap, the disk tensor equals the original metric. -/
theorem actualTransition_metric_original (c : Cell) (i : ℝ × ℝ) {x : Euclidean}
    (hx : x ∈ (atlasChart i).target)
    (hc : regularInclusion ((atlasChart i).symm x) ∈ cellSource c) (v : Euclidean) :
    (cellConnection c).g
      (normalCoordinates.symm (actualTransition c i x))
      (normalCoordinates.symm (fderiv ℝ (actualTransition c i) x v))
      (normalCoordinates.symm (fderiv ℝ (actualTransition c i) x v)) =
      (atlasConnection i).g x v v := by
  have hz := patchAt_source_regular i (atlasChart_raw_source i hx)
  have h := regular_expression c hz (normalCoordinates v)
  rw [actualTransition_metric c i hx hc v]
  change _ = metricPairing ChenTeo.metric (normalCoordinates x) (normalCoordinates v) (normalCoordinates v)
  rw [metricPairing_eq_dotProduct, ← h]
  simp only [rawLift_values, Matrix.cons_val_zero, Matrix.cons_val_one]

#print axioms disk_smooth
#print axioms disk_deriv
#print axioms disk_plane_identities
#print axioms disk_metric
#print axioms raw_disk_value
#print axioms actualTransition_eq
#print axioms actualTransition_germ
#print axioms actualTransition_smooth
#print axioms actualTransition_deriv
#print axioms actualTransition_metric
#print axioms actualTransition_metric_original

end
end ChenTeo.RegularDiskPullback
