import ChenTeoPolarCells
import ChenTeoCornerMetric
import ChenTeoLastCornerMetric
import ChenTeoFivePair

open Set Filter
open scoped Topology Matrix
open KKM.Kerr (X)

namespace ChenTeo.CollapsedOrbit

noncomputable section
set_option maxHeartbeats 30000000
attribute [local fun_prop] analyticAt_fst analyticAt_snd

namespace Tensor
open ChenTeo.PolarExtension
open ChenTeo.CornerAngular (plane0 plane1 k0 k1 k01)
open ChenTeo.FivePair (pair)

abbrev State := ℝ × ℝ
def states : Set State := Ico 0 widthX ×ˢ Ico 0 widthY
def regularStates : Set State := Ioo 0 widthX ×ˢ Ioo 0 widthY

def side (c : Cell) : LastCorner.Side := match c with
  | .upperRight => .upper | _ => .lower

def coeffX (c : Cell) (p : State) : ℝ :=
  let x := coordinateX c p.1; let y := coordinateY c p.2
  match c with | .lowerLeft => plane0 x y | _ => LastCorner.planeX x y
def coeffY (c : Cell) (p : State) : ℝ :=
  let x := coordinateX c p.1; let y := coordinateY c p.2
  match c with | .lowerLeft => plane1 x y | _ => LastCorner.planeY (side c) x y
def changeX (c : Cell) (p : State) : ℝ :=
  let x := coordinateX c p.1; let y := coordinateY c p.2
  match c with | .lowerLeft => k0 x y | _ => LastCorner.corrX x y
def changeY (c : Cell) (p : State) : ℝ :=
  let x := coordinateX c p.1; let y := coordinateY c p.2
  match c with | .lowerLeft => k1 x y | _ => LastCorner.corrY (side c) x y
def changeXY (c : Cell) (p : State) : ℝ :=
  let x := coordinateX c p.1; let y := coordinateY c p.2
  match c with | .lowerLeft => k01 x y | _ => LastCorner.cross (side c) x y

def angleX (c : Cell) (p : State) : ℝ := coeffX c p + p.1*changeX c p
def angleY (c : Cell) (p : State) : ℝ := coeffY c p + p.2*changeY c p

def alphaX (c : Cell) : ℝ := match c with | .lowerLeft => a | _ => a-b
def betaX (c : Cell) : ℝ := match c with | .lowerLeft => PolarExtension.c | _ => PolarExtension.c-d
def alphaY (c : Cell) : ℝ := match c with | .upperRight => a | _ => b
def betaY (c : Cell) : ℝ := match c with | .upperRight => PolarExtension.c | _ => d

def xRest (c : Cell) (x : ℝ) : ℝ := match c with
  | .lowerLeft => L x | _ => xResidual x
def yRest (c : Cell) (y : ℝ) : ℝ := match c with
  | .upperRight => yResidual y | _ => CornerAngular.R y

theorem xRest_factor (c : Cell) (x : ℝ) :
    (x+1)*L x = radialX c x * xRest c x := by
  cases c
  · simp [radialX,signX,x₀,xRest]
  · simpa [radialX,signX,x₀,xRest,edgeTwo] using edgeTwo_base x
  · simpa [radialX,signX,x₀,xRest,edgeTwo] using edgeTwo_base x

theorem yRest_factor (c : Cell) (y : ℝ) :
    Y y = radialY c y * yRest c y := by
  cases c <;> simp only [radialY,signY,y₀,yRest,CornerAngular.R,yResidual,Y] <;> ring

theorem base_bounds (c : Cell) {p : State} (hp : p ∈ states) :
    let x := coordinateX c p.1
    let y := coordinateY c p.2
    x ∈ Icc (-1 : ℝ) (-(65/72)) ∧ y ∈ Icc (-(39/25) : ℝ) (-1) ∧ y < x ∧
      0 < xRest c x ∧ yRest c y < 0 := by
  obtain ⟨⟨hp₀,hp₁⟩,⟨hq₀,hq₁⟩⟩ := hp
  change 0 ≤ p.1 at hp₀
  change p.1 < widthX at hp₁
  change 0 ≤ p.2 at hq₀
  change p.2 < widthY at hq₁
  simp only [widthX,widthY] at hp₁ hq₁
  have hx : coordinateX c p.1 ∈ Icc (-1 : ℝ) (-(65/72)) := by
    cases c <;> simp only [coordinateX,x₀,signX] <;> constructor <;> linarith
  have hy : coordinateY c p.2 ∈ Icc (-(39/25) : ℝ) (-1) := by
    cases c <;> simp only [coordinateY,y₀,signY] <;> constructor <;> linarith
  have hxy : coordinateY c p.2 < coordinateX c p.1 := by
    cases c <;> simp only [coordinateX,coordinateY,x₀,y₀,signX,signY] <;> linarith
  refine ⟨hx,hy,hxy,?_,?_⟩
  · have hx₁ : coordinateX c p.1+39/25 > 0 := by linarith [hx.1]
    have hx₂ : coordinateX c p.1 < 0 := by linarith [hx.2]
    cases c
    · have h₀ : coordinateX .lowerLeft p.1 + 65/72 < 0 := by
        simp only [coordinateX,x₀,signX]
        linarith
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx₁ h₀) hx₂
    · have h₀ : 0 < coordinateX .lowerRight p.1+1 := by
        simp only [coordinateX,x₀,signX]
        linarith
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h₀) hx₁) hx₂
    · have h₀ : 0 < coordinateX .upperRight p.1+1 := by
        simp only [coordinateX,x₀,signX]
        linarith
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h₀) hx₁) hx₂
  · have hy₁ : coordinateY c p.2+65/72 < 0 := by linarith [hy.2]
    have hy₂ : coordinateY c p.2 < 0 := by linarith [hy.2]
    cases c
    · have h₀ : coordinateY .lowerLeft p.2+1 < 0 := by
        simp only [coordinateY,y₀,signY]
        linarith
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₀ hy₁) hy₂
    · have h₀ : coordinateY .lowerRight p.2+1 < 0 := by
        simp only [coordinateY,y₀,signY]
        linarith
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₀ hy₁) hy₂
    · have h₀ : 0 < coordinateY .upperRight p.2+39/25 := by
        simp only [coordinateY,y₀,signY]
        linarith
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_lt_zero.mpr h₀) hy₁) hy₂

theorem plane_positive (c : Cell) {p : State} (hp : p ∈ states) :
    0 < coeffX c p ∧ 0 < coeffY c p := by
  obtain ⟨hx,hy,hs,hl,hr⟩ := base_bounds c hp
  let x := coordinateX c p.1
  let y := coordinateY c p.2
  have hH : 0 < PolarExtension.H x y := (by norm_num : (0 : ℝ) < 1/200).trans_le (EndBound.H_lower hx hy)
  have hlp : 0 < 4*PolarExtension.H x y / ((x-y)^3*xRest c x) :=
    div_pos (by positivity) (mul_pos (pow_pos (sub_pos.mpr hs) _) hl)
  have hrp : 0 < -4*PolarExtension.H x y / ((x-y)^3*yRest c y) :=
    div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) hH)
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hs) _) hr)
  cases c <;> exact ⟨hlp,hrp⟩

theorem analytic_coefficients (c : Cell) {p : State} (hp : p ∈ states) :
    AnalyticAt ℝ (coeffX c) p ∧ AnalyticAt ℝ (coeffY c) p ∧
      AnalyticAt ℝ (changeX c) p ∧ AnalyticAt ℝ (changeY c) p ∧ AnalyticAt ℝ (changeXY c) p := by
  obtain ⟨hx,hy,hs,hl,hr⟩ := base_bounds c hp
  have hH : 0 < PolarExtension.H (coordinateX c p.1) (coordinateY c p.2) :=
    (by norm_num : (0 : ℝ) < 1/200).trans_le (EndBound.H_lower hx hy)
  let x := coordinateX c p.1
  let y := coordinateY c p.2
  have hs' : y < x := hs
  have hH' : PolarExtension.H x y ≠ 0 := hH.ne'
  have hl' : xRest c x ≠ 0 := hl.ne'
  have hr' : yRest c y ≠ 0 := hr.ne
  have hX : AnalyticAt ℝ (fun z : State => coordinateX c z.1) p := by unfold coordinateX; fun_prop
  have hY : AnalyticAt ℝ (fun z : State => coordinateY c z.2) p := by unfold coordinateY; fun_prop
  let axy (z : State) := (coordinateX c z.1,coordinateY c z.2)
  have hxy : AnalyticAt ℝ axy p := hX.prod hY
  have hpos : axy p = (x,y) := rfl
  cases c with
  | lowerLeft =>
    have hs₀ : x-y ≠ 0 := (sub_pos.mpr hs').ne'
    have hl₀ : L x ≠ 0 := hl'
    have hr₀ : CornerAngular.R y ≠ 0 := hr'
    have h₁ : AnalyticAt ℝ (fun z : State => plane0 z.1 z.2) (axy p) := by
      have ha₁ : (axy p).1-(axy p).2 ≠ 0 := hs₀
      have ha₂ : PolarExtension.H (axy p).1 (axy p).2 ≠ 0 := hH'
      have ha₃ : L (axy p).1 ≠ 0 := hl₀
      unfold plane0
      have hH₀ : AnalyticAt ℝ (fun z : State => PolarExtension.H z.1 z.2) (axy p) := by unfold PolarExtension.H; fun_prop
      have hL : AnalyticAt ℝ (fun z : State => L z.1) (axy p) := by unfold L M; fun_prop
      fun_prop (disch := simp_all [mul_ne_zero,pow_ne_zero])
    have h₂ : AnalyticAt ℝ (fun z : State => plane1 z.1 z.2) (axy p) := by
      have ha₁ : (axy p).1-(axy p).2 ≠ 0 := hs₀
      have ha₃ : CornerAngular.R (axy p).2 ≠ 0 := hr₀
      unfold plane1
      have hH₀ : AnalyticAt ℝ (fun z : State => PolarExtension.H z.1 z.2) (axy p) := by unfold PolarExtension.H; fun_prop
      have hR : AnalyticAt ℝ (fun z : State => CornerAngular.R z.2) (axy p) := by unfold CornerAngular.R; fun_prop
      fun_prop (disch := simp_all [mul_ne_zero,pow_ne_zero])
    have hden : AnalyticAt ℝ (fun z : State => CornerAngular.den z.1 z.2) (axy p) := by
      unfold CornerAngular.den PolarExtension.H
      fun_prop
    have hden₀ : CornerAngular.den (axy p).1 (axy p).2 ≠ 0 := mul_ne_zero hH' (pow_ne_zero _ hs₀)
    have hL : AnalyticAt ℝ (fun z : State => L z.1) (axy p) := by unfold L M; fun_prop
    have hR : AnalyticAt ℝ (fun z : State => CornerAngular.R z.2) (axy p) := by unfold CornerAngular.R; fun_prop
    have hj₀ : AnalyticAt ℝ (fun z : State => CornerAngular.corr0 z.1 z.2) (axy p) := by
      unfold CornerAngular.corr0
      fun_prop (disch := norm_num)
    have hj₁ : AnalyticAt ℝ (fun z : State => CornerAngular.corr1 z.1 z.2) (axy p) := by
      unfold CornerAngular.corr1
      fun_prop (disch := norm_num)
    have hj₂ : AnalyticAt ℝ (fun z : State => CornerAngular.q01 z.1 z.2) (axy p) := by
      unfold CornerAngular.q01
      fun_prop (disch := norm_num)
    exact ⟨h₁.comp hxy,h₂.comp hxy,
      (hj₀.div (hden.mul hL) (mul_ne_zero hden₀ hl₀)).comp hxy,
      (hj₁.div (hden.mul hR) (mul_ne_zero hden₀ hr₀)).comp hxy,(hj₂.div hden hden₀).comp hxy⟩
  | lowerRight =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := LastCorner.analytic_coeff LastCorner.Side.lower (axy p)
      (sub_pos.mpr hs').ne' hH' hl' hr'
    exact ⟨h₁.comp hxy,h₂.comp hxy,h₃.comp hxy,h₄.comp hxy,h₅.comp hxy⟩
  | upperRight =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := LastCorner.analytic_coeff LastCorner.Side.upper (axy p)
      (sub_pos.mpr hs').ne' hH' hl' hr'
    exact ⟨h₁.comp hxy,h₂.comp hxy,h₃.comp hxy,h₄.comp hxy,h₅.comp hxy⟩

theorem regular_angular (c : Cell) {p : State} (hp : p ∈ regularStates) (α β : ℝ) :
    let x := coordinateX c p.1
    let y := coordinateY c p.2
    let U := alphaX c*α+alphaY c*β
    let V := betaX c*α+betaY c*β
    PolarExtension.fiber x y*(U+PolarExtension.G x y/PolarExtension.F x y*V)^2 +
      (x+1)*transverseFactor x y*V^2 =
      p.1*angleX c p*α^2 + 2*p.1*p.2*changeXY c p*α*β+p.2*angleY c p*β^2 := by
  let x := coordinateX c p.1
  let y := coordinateY c p.2
  have hps : p ∈ states := ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2.1.le,hp.2.2⟩
  obtain ⟨hx,hy,hs,hl,hr⟩ := base_bounds c hps
  have ha : (x+1)*L x = p.1*xRest c x := by rw [xRest_factor c,radialX_coordinateX]
  have hb : Y y = p.2*yRest c y := by rw [yRest_factor c,radialY_coordinateY]
  have hF : 0 < PolarExtension.F x y := by
    unfold PolarExtension.F
    rw [ha,hb]
    have hy' : y ≠ 0 := (show y < 0 by linarith [hy.2]).ne
    have h₁ := mul_pos (mul_pos hp.1.1 hl) (sq_pos_of_ne_zero hy')
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_neg_of_pos_of_neg hp.2.1 hr).le) h₁)
  have hH : 0 < PolarExtension.H x y := (by norm_num : (0 : ℝ) < 1/200).trans_le (EndBound.H_lower hx hy)
  have hsep : x-y ≠ 0 := (sub_pos.mpr hs).ne'
  change PolarExtension.fiber x y * (_+PolarExtension.G x y/PolarExtension.F x y*_)^2 + _ = _
  cases c with
  | lowerLeft =>
    have h := CornerAngular.rod_angular_pullback (x := x) (y := y) hF.ne' hH.ne' hsep α β
    have ⟨h₀,h₁⟩ := CornerAngular.angular_corrections hH.ne' hsep hl.ne' hr.ne
    have hx' : x+1 = p.1 := by dsimp [x,coordinateX,x₀,signX]; ring
    have hy' : y+39/25 = p.2 := by dsimp [y,coordinateY,y₀,signY]; ring
    rw [hx'] at h₀ h
    rw [hy'] at h₁ h
    unfold angleX angleY changeXY
    change PolarExtension.fiber x y * _^2 + _ =
      p.1*(plane0 x y+p.1*k0 x y)*α^2 + 2*p.1*p.2*k01 x y*α*β + p.2*(plane1 x y+p.2*k1 x y)*β^2
    rw [← h₀,← h₁]
    have hh : PolarExtension.fiber x y * ((a*α+b*β)+PolarExtension.G x y/PolarExtension.F x y*(PolarExtension.c*α+d*β))^2 +
        (x+1)*transverseFactor x y*(PolarExtension.c*α+d*β)^2 =
        (p.1*CornerAngular.q00 x y*α^2+2*p.1*p.2*CornerAngular.q01 x y*α*β+
          p.2*CornerAngular.q11 x y*β^2)/CornerAngular.den x y := by
      simpa only [a,b,PolarExtension.c,d,hx'] using h
    change PolarExtension.fiber x y * ((a*α+b*β)+PolarExtension.G x y/PolarExtension.F x y*(PolarExtension.c*α+d*β))^2 +
      (x+1)*transverseFactor x y*(PolarExtension.c*α+d*β)^2 = _
    rw [hh]
    unfold k01
    ring
  | lowerRight =>
    have hh := LastCorner.angular_block .lower hF.ne' hH.ne' hsep α β
    have ⟨h₀,h₁⟩ := LastCorner.angular_corrections .lower hH.ne' hsep hl.ne' hr.ne
    have hx' : edgeTwo x = p.1 := by dsimp [x,coordinateX,x₀,signX,edgeTwo]; ring
    have hy' : LastCorner.v .lower y = p.2 := by dsimp [y,coordinateY,y₀,signY,LastCorner.v,CornerLowerCoefficients.v]; ring
    rw [hx'] at h₀ hh
    rw [hy'] at h₁ hh
    change _ = p.1*(LastCorner.planeX x y+p.1*LastCorner.corrX x y)*α^2 +
      2*p.1*p.2*LastCorner.cross .lower x y*α*β+
      p.2*(LastCorner.planeY .lower x y+p.2*LastCorner.corrY .lower x y)*β^2
    rw [← h₀,← h₁]
    change PolarExtension.fiber x y * (((a-b)*α+LastCorner.otherA .lower*β) +
      PolarExtension.G x y/PolarExtension.F x y*((PolarExtension.c-d)*α+LastCorner.otherB .lower*β))^2 +
      (x+1)*transverseFactor x y*((PolarExtension.c-d)*α+LastCorner.otherB .lower*β)^2 = _
    rw [hh]
    unfold LastCorner.cross
    ring
  | upperRight =>
    have hh := LastCorner.angular_block .upper hF.ne' hH.ne' hsep α β
    have ⟨h₀,h₁⟩ := LastCorner.angular_corrections .upper hH.ne' hsep hl.ne' hr.ne
    have hx' : edgeTwo x = p.1 := by dsimp [x,coordinateX,x₀,signX,edgeTwo]; ring
    have hy' : LastCorner.v .upper y = p.2 := by dsimp [y,coordinateY,y₀,signY,LastCorner.v,CornerUpperCoefficients.v,edgeThree]; ring
    rw [hx'] at h₀ hh
    rw [hy'] at h₁ hh
    change _ = p.1*(LastCorner.planeX x y+p.1*LastCorner.corrX x y)*α^2 +
      2*p.1*p.2*LastCorner.cross .upper x y*α*β+
      p.2*(LastCorner.planeY .upper x y+p.2*LastCorner.corrY .upper x y)*β^2
    rw [← h₀,← h₁]
    change PolarExtension.fiber x y * (((a-b)*α+LastCorner.otherA .upper*β) +
      PolarExtension.G x y/PolarExtension.F x y*((PolarExtension.c-d)*α+LastCorner.otherB .upper*β))^2 +
      (x+1)*transverseFactor x y*((PolarExtension.c-d)*α+LastCorner.otherB .upper*β)^2 = _
    rw [hh]
    unfold LastCorner.cross
    ring

#print axioms base_bounds
#print axioms plane_positive
#print axioms analytic_coefficients
#print axioms regular_angular

end Tensor
end
end ChenTeo.CollapsedOrbit
