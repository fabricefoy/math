import SprayIndependentReplay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Weighted height and split margins for affine changes of the leaves. -/

open scoped unitInterval

namespace KKM.SprayAffineRetarget

noncomputable section

open KKM.SprayAuxiliaryIntervals (chord Permits)
local notation "Recipe" => KKM.InterpolationTreeClipping.Tree
open KKM.InterpolationTreeClipping.Tree (jumpCost split_moment)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem average_mul {X : Type*} (T : Recipe X) (f : X → ℝ) (M : ℝ) :
    T.average (fun x => M*f x) = M*T.average f := by
  induction T with
  | leaf _ => rfl
  | join _ _ _ hl hr =>
    simp only [KKM.InterpolationTreeClipping.Tree.average,hl,hr]
    ring

/-- An error bounded by squared horizontal displacement at each split
is charged to horizontal leaf variance, for any depth and leaf heights. -/
theorem profile_change_le_variance (T : Recipe (E × F)) (P Q : E → F) {M : ℝ}
    (hPQ : ∀ v, ‖P v-Q v‖ ≤ M*‖v‖^2) :
    let j := fun (a b : E × F) (s : I) => chord P a b s
    let j' := fun (a b : E × F) (s : I) => chord Q a b s
    ‖(T.evalJoin j).2-(T.evalJoin j').2‖ ≤
      M*(T.average (fun x => ‖x.1‖^2)-‖(T.evalJoin j).1‖^2) := by
  dsimp only
  let j := fun (a b : E × F) (s : I) => chord P a b s
  let j' := fun (a b : E × F) (s : I) => chord Q a b s
  let u : E × F → E := Prod.fst
  have hT : T.EvalNodesIn j Set.univ := by
    induction T with
    | leaf _ => trivial
    | join _ _ _ hl hr => exact ⟨trivial,hl,hr⟩
  have hh := T.root_error_le_splitCost j j' u Prod.snd
    (fun a b s => M*jumpCost u a b s) hT (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine (hh ?_).trans ?_
  · intro a b a' b' s _ _ _ ha hb
    change a.1 = a'.1 at ha
    change b.1 = b'.1 at hb
    simp only [j,j',chord,add_sub_cancel_left,← ha,← hb]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2))]
    have he := mul_le_mul_of_nonneg_left (hPQ (b.1-a.1))
      (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2))
    rw [norm_sub_rev b.1 a.1] at he
    dsimp [jumpCost,u]
    nlinarith only [he]
  · have hv := T.splitCost_le_potential j (fun a b s => M*jumpCost u a b s)
      (fun x => M*‖x.1‖^2) hT (by
        intro a b s _ _ _
        have h := congrArg (M*·) (split_moment s a.1 b.1)
        dsimp [jumpCost,j,chord,u]
        dsimp only at h
        nlinarith only [h])
    rw [average_mul] at hv
    simpa only [mul_sub] using hv

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- A bound at the two subtrees gives a sufficient slack test at
their parent, with both subtree variances kept in the budget. -/
theorem split_margin {d d' : E} {z a ep em : F} {L G ε M Vp Vm : ℝ}
    (hL : 0 ≤ L) (hd : (1-ε)*‖d‖ ≤ ‖d'‖) (ha : ‖a‖ ≤ G*‖d‖)
    (hp : ‖ep‖ ≤ M*Vp) (hm : ‖em‖ ≤ M*Vm)
    (hbudget : (L*ε+G)*‖d‖+M*(Vp+Vm) ≤ L*‖d‖-‖z‖) :
    ‖z+a+(ep-em)‖ ≤ L*‖d'‖ := by
  have h₁ := norm_add_le (z+a) (ep-em)
  have h₂ := norm_add_le z a
  have h₃ := norm_sub_le ep em
  have h₄ := mul_le_mul_of_nonneg_left hd hL
  nlinarith only [h₁,h₂,h₃,h₄,ha,hp,hm,hbudget]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- A fixed nonzero transformed gap cannot satisfy a ratio bound on
arbitrarily short projected chords, regardless of the original slack. -/
theorem nonzero_gap_exceeds_ratio {δ L B r : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hsmall : r < δ/(L*B+1)) {x : E} {z : F}
    (hx : ‖x‖ ≤ B*r) (hz : δ ≤ ‖z‖) :
    L*‖x‖ < ‖z‖ := by
  have hden : 0 < L*B+1 := by positivity
  have hh := (lt_div_iff₀ hden).1 hsmall
  nlinarith only [hh,hr,hz,mul_le_mul_of_nonneg_left hx hL]

def harmonicCos (x y : ℝ) : ℝ := (x^4-6*x^2*y^2+y^4)/(x^2+y^2)
def harmonicSin (x y : ℝ) : ℝ := 4*x*y*(x^2-y^2)/(x^2+y^2)
def shearSlope (x y : ℝ) : ℝ := 4*y^2*(x^4+4*x^2*y^2-y^4)/(x^2+y^2)^2

/-- The derivative of the sine harmonic under horizontal shear. -/
theorem harmonic_shear_derivative (x y : ℝ) (hS : x^2+y^2 ≠ 0) :
    HasDerivAt (fun t : ℝ => harmonicSin (x+t*y) y) (shearSlope x y) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x+t*y) y 0 := by
    simpa using HasDerivAt.const_add x ((hasDerivAt_id (0:ℝ)).mul_const y)
  have hy : HasDerivAt (fun _ : ℝ => y) 0 0 := hasDerivAt_const _ _
  have hnum := ((hx.mul hy).const_mul 4).mul (HasDerivAt.sub (hx.pow 2) (hy.pow 2))
  have hden := HasDerivAt.add (hx.pow 2) (hy.pow 2)
  have hh := hnum.div hden (by simpa using hS)
  unfold harmonicSin shearSlope
  convert hh using 1
  · funext t
    ring
  · simp
    field_simp
    ring

def sideAverage (f : ℝ → ℝ → ℝ) : ℝ :=
  ((1/6)*(f (-1) (1/4)+f 1 (1/4))+(2/9)*(f (3/2) (1/8)+f (-3/2) (1/8)))/2

def apexFan (f : ℝ → ℝ → ℝ) : ℝ :=
  (1/6)*f 2 0+(2/9)*f 0 (-1/4)

def joinedFans (f : ℝ → ℝ → ℝ) : ℝ :=
  (1/8)*f 2 0+(1/9)*(f (1/2) (-1/4)+f (-1/2) (-1/4))+(1/4)*f (2/3) 0

def mixedFans (f : ℝ → ℝ → ℝ) : ℝ :=
  (1-95/588)*sideAverage f+(95/588)*apexFan f

/-- The two recipes have the same normal at the barycenter, but their
shear derivatives differ. The quadratic terms agree by leaf variance. -/
theorem equal_heights_distinct_shear :
    joinedFans harmonicCos = mixedFans harmonicCos ∧
    joinedFans harmonicSin = mixedFans harmonicSin ∧
    joinedFans shearSlope - mixedFans shearSlope = 16608/603925 := by
  norm_num [sideAverage,apexFan,joinedFans,mixedFans,harmonicCos,harmonicSin,shearSlope]

/-- The two complete recipes separate to first order under a shear. -/
theorem recipe_shear_derivative :
    HasDerivAt (fun t : ℝ =>
      joinedFans (fun x y => harmonicSin (x+t*y) y) -
      mixedFans (fun x y => harmonicSin (x+t*y) y)) (16608/603925) 0 := by
  have hBase := harmonic_shear_derivative 2 0 (by norm_num)
  have hApex := harmonic_shear_derivative 0 (-1/4) (by norm_num)
  have hSideL := harmonic_shear_derivative (-1) (1/4) (by norm_num)
  have hSideR := harmonic_shear_derivative 1 (1/4) (by norm_num)
  have hFootR := harmonic_shear_derivative (3/2) (1/8) (by norm_num)
  have hFootL := harmonic_shear_derivative (-3/2) (1/8) (by norm_num)
  have hMidR := harmonic_shear_derivative (1/2) (-1/4) (by norm_num)
  have hMidL := harmonic_shear_derivative (-1/2) (-1/4) (by norm_num)
  have hFinal := harmonic_shear_derivative (2/3) 0 (by norm_num)
  have hA := HasDerivAt.add (hBase.const_mul (1/6)) (hApex.const_mul (2/9))
  have hS := (HasDerivAt.add ((HasDerivAt.add hSideL hSideR).const_mul (1/6))
    ((HasDerivAt.add hFootR hFootL).const_mul (2/9))).div_const 2
  have hJ := HasDerivAt.add
    (HasDerivAt.add (hBase.const_mul (1/8)) ((HasDerivAt.add hMidR hMidL).const_mul (1/9)))
    (hFinal.const_mul (1/4))
  have hM := HasDerivAt.add (hS.const_mul (1-95/588)) (hA.const_mul (95/588))
  have hh := HasDerivAt.sub hJ hM
  change HasDerivAt _ (joinedFans shearSlope - mixedFans shearSlope) 0 at hh
  rw [equal_heights_distinct_shear.2.2] at hh
  exact hh

end

end KKM.SprayAffineRetarget

#print axioms KKM.SprayAffineRetarget.profile_change_le_variance
#print axioms KKM.SprayAffineRetarget.split_margin
#print axioms KKM.SprayAffineRetarget.nonzero_gap_exceeds_ratio
#print axioms KKM.SprayAffineRetarget.harmonic_shear_derivative
#print axioms KKM.SprayAffineRetarget.equal_heights_distinct_shear
#print axioms KKM.SprayAffineRetarget.recipe_shear_derivative
