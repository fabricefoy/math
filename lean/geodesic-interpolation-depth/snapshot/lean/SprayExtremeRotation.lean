import SpraySimilarityReplay
import SprayAuxiliaryOverlap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two endpoint rotations of the thin generator triangle. -/

namespace KKM.SprayExtremeRotation

noncomputable section

open KKM.SprayAffineRetarget (harmonicCos harmonicSin)

abbrev Plane := ℝ × ℝ

def vertex : Fin 3 → Plane := ![(-1,0),(1,0),(0,1/4)]

def inTriangle (p : Plane) : Prop :=
  0 ≤ p.2 ∧ p.1+4*p.2 ≤ 1 ∧ -p.1+4*p.2 ≤ 1

def rate (positive : Bool) : ℝ := if positive then 8/49 else -8/49

def translation (positive : Bool) : Plane :=
  (if positive then -15/49 else 15/49,8/49)

def move (positive : Bool) (s : ℝ) (p : Plane) : Plane :=
  let angle := rate positive*s
  ((1-s)*(Real.cos angle*p.1-Real.sin angle*p.2)+s*(translation positive).1,
   (1-s)*(Real.sin angle*p.1+Real.cos angle*p.2)+s*(translation positive).2)

def partner (positive : Bool) (i : Fin 3) : Fin 3 :=
  (if positive then (![1,2,0] : Fin 3 → Fin 3) else ![2,0,1]) i

def edgeRate (positive : Bool) (i : Fin 3) : ℝ :=
  (if positive then (![17/49,64/49,17/49] : Fin 3 → ℝ) else ![64/49,17/49,17/49]) i

def edgePoint (positive : Bool) (s : ℝ) (i : Fin 3) : Plane :=
  let t := s*edgeRate positive i
  (1-t) • vertex i+t • vertex (partner positive i)

private theorem cos_sin_bounds {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1/4) :
    let x := (8/49 : ℝ)*s
    1-2*s ≤ (1-s)*Real.cos x ∧ (1-s)*Real.cos x ≤ 1-s ∧
      0 ≤ (1-s)*Real.sin x ∧ (1-s)*Real.sin x < (8/49)*s ∧
      |(1-s)*Real.cos x-(1-s)| ≤ s^2 ∧
      |(1-s)*Real.sin x-(8/49)*s| ≤ s^2 := by
  dsimp
  let x := (8/49 : ℝ)*s
  have hxs : x ≤ s := by dsimp [x]; linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := by linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have hc' := Real.cos_le_one x
  have hsin := Real.sin_le hx.le
  have hsin₀ := Real.sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [Real.two_le_pi])
  have hsin' := (Real.sin_gt_sub_cube hx hx₁).le
  have hs' : 0 < 1-s := by linarith
  have hx₂ : x^2 ≤ s^2 := pow_le_pow_left₀ hx.le hxs 2
  have hx₃ : x^3 ≤ s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx₁ (sq_nonneg x),hx₂]
  have hs₂ : s^2 ≤ s := by nlinarith only [mul_nonneg hs.le hs'.le]
  have hC₀ := mul_le_mul_of_nonneg_left hc hs'.le
  have hC₁ := mul_le_mul_of_nonneg_left hc' hs'.le
  have hS₀ := mul_le_mul_of_nonneg_left hsin' hs'.le
  have hS₁ := mul_le_mul_of_nonneg_left hsin hs'.le
  have hprod : 0 ≤ s*x^2 := by positivity
  have hprod' : 0 ≤ s*x^3 := by positivity
  have hxs' : s*x ≤ (8/49 : ℝ)*s^2 := by dsimp [x]; ring_nf; exact le_rfl
  change 1-2*s ≤ (1-s)*Real.cos x ∧ (1-s)*Real.cos x ≤ 1-s ∧
      0 ≤ (1-s)*Real.sin x ∧ (1-s)*Real.sin x < x ∧
      |(1-s)*Real.cos x-(1-s)| ≤ s^2 ∧
      |(1-s)*Real.sin x-x| ≤ s^2
  refine ⟨by nlinarith only [hC₀,hx₂,hs₂,hprod],by linarith,
    mul_nonneg hs'.le hsin₀,by nlinarith only [hS₁,mul_pos hs hx],?_,?_⟩
  · exact abs_le.mpr ⟨by nlinarith only [hC₀,hx₂,hprod],by nlinarith only [hC₁,sq_nonneg s]⟩
  · exact abs_le.mpr ⟨by nlinarith only [hS₀,hx₃,hprod',hxs'],
      by nlinarith only [hS₁,mul_nonneg hs.le hx.le,sq_nonneg s]⟩

/-- Both exact trigonometric similarities keep every moved vertex in the triangle. -/
theorem move_mem (positive : Bool) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1/4) (i : Fin 3) :
    inTriangle (move positive s (vertex i)) := by
  obtain ⟨hC₀,hC₁,hS₀,hS₁,_,_⟩ := cos_sin_bounds hs hs₁
  cases positive <;> fin_cases i <;>
    norm_num [inTriangle,move,vertex,rate,translation,Real.cos_neg,Real.sin_neg,neg_mul,
      Matrix.cons_val_two] <;>
    constructor <;> first
    | nlinarith only [hs,hs₁,hC₀,hC₁,hS₀,hS₁]
    | constructor <;> nlinarith only [hs,hs₁,hC₀,hC₁,hS₀,hS₁]

/-- An explicit generator-edge fraction lies in the allowed range. -/
theorem edge_parameter (positive : Bool) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1/4) (i : Fin 3) :
    s*edgeRate positive i ∈ Set.Icc 0 1 := by
  cases positive <;> fin_cases i <;> norm_num [edgeRate,Matrix.cons_val_two] <;> constructor <;> linarith

/-- The generator edge follows each transformed vertex up to quadratic error. -/
theorem move_edge_error (positive : Bool) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1/4) (i : Fin 3) :
    |(move positive s (vertex i)).1-(edgePoint positive s i).1| ≤ s^2 ∧
    |(move positive s (vertex i)).2-(edgePoint positive s i).2| ≤ s^2 := by
  obtain ⟨_,_,_,_,hC,hS⟩ := cos_sin_bounds hs hs₁
  cases positive <;> fin_cases i <;>
    norm_num [move,edgePoint,vertex,partner,edgeRate,rate,translation,Real.cos_neg,Real.sin_neg,
      neg_mul,Matrix.cons_val_two,Prod.smul_mk,smul_eq_mul] <;>
    constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [sq_nonneg s,(abs_le.mp hC).1,(abs_le.mp hC).2,(abs_le.mp hS).1,(abs_le.mp hS).2]

/-- The harmonic normal bend after removing the common quadratic. Its
imaginary coordinate is the negative sine harmonic. -/
def bend (p : Plane) : Plane := (harmonicCos p.1 p.2/8,-harmonicSin p.1 p.2/8)

def edgeBend (positive : Bool) (i : Fin 3) : Plane :=
  bend (vertex (partner positive i)-vertex i)

def edgeNormal (positive : Bool) (s : ℝ) (i : Fin 3) : Plane :=
  (s*edgeRate positive i*(1-s*edgeRate positive i)) • edgeBend positive i

def edgeVelocity (positive : Bool) (i : Fin 3) : Plane :=
  edgeRate positive i • edgeBend positive i

theorem edge_normal_derivative (positive : Bool) (i : Fin 3) :
    HasDerivAt (fun s => edgeNormal positive s i) (edgeVelocity positive i) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).mul_const (edgeRate positive i)
  simpa [edgeNormal,edgeVelocity] using (h.mul (h.const_sub 1)).smul_const (edgeBend positive i)

/-- Reflection exchanges the side-edge scalar jets and reverses their signs. -/
theorem edge_scalar_values :
    (edgeVelocity true 0).2 = 0 ∧
    (edgeVelocity true 1).2 = 120/833 ∧
    (edgeVelocity true 2).2 = -255/6664 ∧
    (edgeVelocity false 0).2 = -120/833 ∧
    (edgeVelocity false 1).2 = 0 ∧
    (edgeVelocity false 2).2 = 255/6664 := by
  norm_num [edgeVelocity,edgeBend,bend,vertex,partner,edgeRate,harmonicSin,
    Matrix.cons_val_two,Prod.smul_mk,smul_eq_mul]


theorem edge_auxiliary_values :
    (edgeVelocity true 0).1 = 17/98 ∧
    (edgeVelocity true 1).1 = 23/238 ∧
    (edgeVelocity true 2).1 = 23/896 ∧
    (edgeVelocity false 0).1 = 23/238 ∧
    (edgeVelocity false 1).1 = 17/98 ∧
    (edgeVelocity false 2).1 = 23/896 := by
  norm_num [edgeVelocity,edgeBend,bend,vertex,partner,edgeRate,harmonicCos,
    Matrix.cons_val_two,Prod.smul_mk,smul_eq_mul]

/-- Remove the common quadratic from the two actual profiles after rotation
through minus pi over eight. The displayed hypotheses encode that rotation. -/
theorem actual_bend (c s m x y : ℝ) (hn : c^2+s^2=1)
    (hc : c^2-s^2=m) (hs : 2*c*s=m) (hm : m^2=1/2) :
    let X := c*x+s*y
    let Y := -s*x+c*y
    bend (x,y) =
      (KKM.SprayAuxiliaryOverlap.auxProfile X Y-X*Y/2,
       KKM.SprayAuxiliaryOverlap.scalarProfile X Y-(x^2+y^2)/8) := by
  dsimp
  set X := c*x+s*y
  set Y := -s*x+c*y
  have hS : X^2+Y^2=x^2+y^2 := by
    dsimp [X,Y]
    linear_combination (x^2+y^2)*hn
  have hD : X^2-Y^2=m*(x^2-y^2+2*x*y) := by
    dsimp [X,Y]
    linear_combination (x^2-y^2)*hc+2*x*y*hs
  have hP : 2*X*Y=m*(2*x*y-(x^2-y^2)) := by
    dsimp [X,Y]
    linear_combination 2*x*y*hc-(x^2-y^2)*hs
  have hn₁ : 8*(X*Y^3-(X*Y/2)*(X^2+Y^2))=x^4-6*x^2*y^2+y^4 := by
    calc
      _ = -(2*X*Y)*(X^2-Y^2)*2 := by ring
      _ = _ := by
        rw [hP,hD]
        linear_combination 2*(x^4-6*x^2*y^2+y^4)*hm
  have hn₂ : 8*(X^2*Y^2)- (x^2+y^2)^2 = -(4*x*y*(x^2-y^2)) := by
    calc
      _ = 2*(2*X*Y)^2-(x^2+y^2)^2 := by ring
      _ = _ := by
        rw [hP]
        linear_combination 2*(2*x*y-(x^2-y^2))^2*hm
  by_cases h : x^2+y^2=0
  · have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    subst x
    subst y
    norm_num [bend,harmonicCos,harmonicSin,KKM.SprayAuxiliaryOverlap.auxProfile,
      KKM.SprayAuxiliaryOverlap.scalarProfile,KKM.SprayAuxiliaryOverlap.speedSq,X,Y]
  · apply Prod.ext
    · change harmonicCos x y/8 = X*Y^3/(X^2+Y^2)-X*Y/2
      unfold harmonicCos
      rw [← hn₁,← hS]
      field_simp [show X^2+Y^2 ≠ 0 by rwa [hS]]
      ring
    · change -harmonicSin x y/8 = X^2*Y^2/(X^2+Y^2)-(x^2+y^2)/8
      unfold harmonicSin
      rw [← neg_div,← hn₂,← hS]
      field_simp [show X^2+Y^2 ≠ 0 by rwa [hS]]; ring

/-- Instantiate the profile identity on the actual rotated generator plane. -/
theorem actual_bend_pi (x y : ℝ) :
    let c := Real.cos (Real.pi/8)
    let s := Real.sin (Real.pi/8)
    let X := c*x+s*y
    let Y := -s*x+c*y
    bend (x,y) =
      (KKM.SprayAuxiliaryOverlap.auxProfile X Y-X*Y/2,
       KKM.SprayAuxiliaryOverlap.scalarProfile X Y-(x^2+y^2)/8) := by
  have hθ : 2*(Real.pi/8) = Real.pi/4 := by ring
  have hc := Real.cos_two_mul (Real.pi/8)
  have hs := Real.sin_two_mul (Real.pi/8)
  rw [hθ,Real.cos_pi_div_four] at hc
  rw [hθ,Real.sin_pi_div_four] at hs
  apply actual_bend _ _ (Real.sqrt 2/2)
  · rw [add_comm]
    exact Real.sin_sq_add_cos_sq _
  · nlinarith only [hc,Real.sin_sq_add_cos_sq (Real.pi/8)]
  · linarith only [hs]
  · rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- The donor projection is fixed by the requirement that the replay land at x. -/
def donor (positive : Bool) (t : ℝ) (x : Plane) : Plane :=
  let a := rate positive*t
  let y := x-t • translation positive
  ((Real.cos a*y.1+Real.sin a*y.2)/(1-t),
    (-Real.sin a*y.1+Real.cos a*y.2)/(1-t))

theorem move_donor (positive : Bool) (t : ℝ) (ht : t ≠ 1) (x : Plane) :
    move positive t (donor positive t x) = x := by
  have h := Real.sin_sq_add_cos_sq (rate positive*t)
  have h' : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  apply Prod.ext
  · dsimp [move,donor]
    field_simp [h']
    linear_combination (x.1-t*(translation positive).1)*h
  · dsimp [move,donor]
    field_simp [h']
    linear_combination (x.2-t*(translation positive).2)*h

private theorem cosD (a : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (a*t)) 0 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).cos

private theorem sinD (a : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (a*t)) a 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).sin

theorem donor_derivative (positive : Bool) (x : Plane) :
    HasDerivAt (fun t => donor positive t x)
      (x.1+rate positive*x.2-(translation positive).1,
       x.2-rate positive*x.1-(translation positive).2) 0 := by
  have h (b a : ℝ) : HasDerivAt (fun t : ℝ => b-t*a) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub b
  have hd := (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hc := cosD (rate positive)
  have hs := sinD (rate positive)
  have H₁ := (((hc.mul (h x.1 (translation positive).1)).add
    (hs.mul (h x.2 (translation positive).2))).div hd (by norm_num))
  have H₂ := (((hs.neg.mul (h x.1 (translation positive).1)).add
    (hc.mul (h x.2 (translation positive).2))).div hd (by norm_num))
  convert H₁.prodMk H₂ using 1
  norm_num [id]
  constructor <;> ring

/-- The horizontal drifts cancel at the barycenter, while the vertical
drifts have the same nonzero sign. -/
theorem donor_drift_at_barycenter :
    HasDerivAt (fun t => donor true t (0,1/12)) (47/147,-47/588) 0 ∧
    HasDerivAt (fun t => donor false t (0,1/12)) (-47/147,-47/588) 0 := by
  constructor
  · convert donor_derivative true (0,1/12) using 1; norm_num [rate,translation]
  · convert donor_derivative false (0,1/12) using 1; norm_num [rate,translation]


def barycentric (x : Plane) : Fin 3 → ℝ :=
  ![(1-x.1-4*x.2)/2,(1+x.1-4*x.2)/2,4*x.2]

def weightedEdge (positive : Bool) (x : Plane) : Plane :=
  ∑ i, barycentric x i • edgeVelocity positive i

def replay (positive : Bool) (t : ℝ) (x z : Plane) : Plane :=
  let θ := 4*rate positive*t
  (1-t)^2 • (Real.cos θ*z.1+Real.sin θ*z.2,-Real.sin θ*z.1+Real.cos θ*z.2) +
    ∑ i, barycentric x i • edgeNormal positive t i

/-- Both components of the signed response, with the donor held fixed.
At exact target projection the donor is given by donor above. -/
theorem replay_derivative (positive : Bool) (x z : Plane) :
    HasDerivAt (fun t => replay positive t x z)
      ((-2*z.1+4*rate positive*z.2,-2*z.2-4*rate positive*z.1)+weightedEdge positive x) 0 := by
  have hc := cosD (4*rate positive)
  have hs := sinD (4*rate positive)
  have h₁ := ((hc.mul_const z.1).add (hs.mul_const z.2))
  have h₂ := ((hs.neg.mul_const z.1).add (hc.mul_const z.2))
  have hu := (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).smul (h₁.prodMk h₂)
  have hl : HasDerivAt (fun t : ℝ => ∑ i : Fin 3, barycentric x i • edgeNormal positive t i)
      (weightedEdge positive x) 0 := by
    apply HasDerivAt.sum
    intro i hi
    exact (edge_normal_derivative positive i).const_smul (barycentric x i)
  convert hu.add hl using 1
  norm_num [id,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk]
  apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> ring

/-- Each untransported replacement is an exact first-stage edge point. -/
theorem edge_recipe (positive : Bool) (t : ℝ) (i : Fin 3) :
    KKM.SprayAuxiliaryIntervals.chord bend (vertex i,0) (vertex (partner positive i),0)
      (t*edgeRate positive i) = (edgePoint positive t i,edgeNormal positive t i) := by
  simp [KKM.SprayAuxiliaryIntervals.chord,edgePoint,edgeNormal,edgeBend]

/-- The signed edge terms of the opposite rotations cancel at x-coordinate zero. -/
theorem scalar_edge_sum (x : Plane) :
    (weightedEdge true x).2+(weightedEdge false x).2 = 120/833*x.1 := by
  obtain ⟨hp₀,hp₁,hp₂,hm₀,hm₁,hm₂⟩ := edge_scalar_values
  simp [weightedEdge,Fin.sum_univ_three,Prod.smul_mk,smul_eq_mul,barycentric,Matrix.cons_val_two,
    hp₀,hp₁,hp₂,hm₀,hm₁,hm₂]
  ring

/-- The exact signed inequality for a proposed correction to a normal gap. -/
theorem compatible_iff {r : ℝ} (hr : 0 ≤ r) (x y a b : ℝ) :
    Real.sqrt ((x+a)^2+(y+b)^2) ≤ r ↔
      2*(x*a+y*b)+a^2+b^2 ≤ r^2-(x^2+y^2) := by
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, h⟩
    nlinarith only [h]
  · intro h
    exact ⟨hr,by nlinarith only [h]⟩

/-- An allowed midpoint at the positive-gain center must pay at least the
entire quadratic gain in average scalar loss. -/
theorem loss_at_positive_contact {h₀ hp hm zp zm bend κ d : ℝ}
    (hgain : h₀+κ*d^2 ≤ (hp+hm)/2+bend)
    (hmidpoint : (zp+zm)/2+bend ≤ h₀) :
    κ*d^2 ≤ ((hp-zp)+(hm-zm))/2 := by
  linarith only [hgain,hmidpoint]

/-- The conclusion applies to either extreme replay, and to a pair with
independent signs, once the endpoints use the same restricted family. -/
theorem incompatible_at_positive_contact {h₀ hp hm zp zm bend κ d jump L : ℝ}
    (hd : 0 < d) (hκ : 0 < κ)
    (hgain : h₀+κ*d^2 ≤ (hp+hm)/2+bend)
    (hloss : ((hp-zp)+(hm-zm))/2 ≤ κ*d^2/2)
    (hmidpoint : jump ≤ 2*L*d → (zp+zm)/2+bend ≤ h₀) :
    2*L*d < jump := by
  by_contra! h
  have hl := loss_at_positive_contact hgain (hmidpoint h)
  have hp := mul_pos hκ (sq_pos_of_pos hd)
  linarith only [hl,hloss,hp]

end

end KKM.SprayExtremeRotation

#print axioms KKM.SprayExtremeRotation.move_mem
#print axioms KKM.SprayExtremeRotation.move_edge_error
#print axioms KKM.SprayExtremeRotation.edge_scalar_values
#print axioms KKM.SprayExtremeRotation.actual_bend
#print axioms KKM.SprayExtremeRotation.move_donor
#print axioms KKM.SprayExtremeRotation.donor_derivative
#print axioms KKM.SprayExtremeRotation.replay_derivative
#print axioms KKM.SprayExtremeRotation.compatible_iff
#print axioms KKM.SprayExtremeRotation.incompatible_at_positive_contact
#print axioms KKM.SprayExtremeRotation.edge_recipe
#print axioms KKM.SprayExtremeRotation.loss_at_positive_contact
#print axioms KKM.SprayExtremeRotation.scalar_edge_sum
#print axioms KKM.SprayExtremeRotation.actual_bend_pi
#print axioms KKM.SprayExtremeRotation.donor_drift_at_barycenter
#print axioms KKM.SprayExtremeRotation.edge_auxiliary_values
