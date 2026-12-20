import ComplexHullStageWitness
import IntegerPowerPolynomial

open scoped unitInterval ComplexConjugate

namespace KKM.ComplexHullBoundary

open IntegerPowerPolynomial

private abbrev GaussianPoly := Poly × Poly
private abbrev LiftPoly := GaussianPoly × GaussianPoly × GaussianPoly

private def gadd (z w : GaussianPoly) : GaussianPoly := (add z.1 w.1,add z.2 w.2)
private def gscale (a : ℤ) (z : GaussianPoly) : GaussianPoly := (scale a z.1,scale a z.2)
private def gconj (z : GaussianPoly) : GaussianPoly := (z.1,scale (-1) z.2)
private def gmul (z w : GaussianPoly) : GaussianPoly :=
  (add (mul z.1 w.1) (scale (-1) (mul z.2 w.2)),add (mul z.1 w.2) (mul z.2 w.1))

private noncomputable def evalG (x : ℕ → ℝ) (z : GaussianPoly) : ℂ :=
  ⟨eval x z.1,eval x z.2⟩

@[simp] private theorem eval_gadd (x) (z w) :
    evalG x (gadd z w) = evalG x z + evalG x w := by
  apply Complex.ext <;> simp [evalG,gadd]

@[simp] private theorem eval_gscale (x) (a) (z) :
    evalG x (gscale a z) = (a : ℂ) * evalG x z := by
  apply Complex.ext <;> simp [evalG,gscale,Complex.mul_re,Complex.mul_im]

@[simp] private theorem eval_gconj (x) (z) :
    evalG x (gconj z) = conj (evalG x z) := by
  apply Complex.ext <;> simp [evalG,gconj]

@[simp] private theorem eval_gmul (x) (z w) :
    evalG x (gmul z w) = evalG x z * evalG x w := by
  apply Complex.ext <;> simp [evalG,gmul,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

private noncomputable def evalLift (x : ℕ → ℝ) (z : LiftPoly) : Homogeneous :=
  (evalG x z.1,evalG x z.2.1,evalG x z.2.2)

private def gint (a b : ℤ) : GaussianPoly := (constant a,constant b)
private def gx (k : ℕ) : GaussianPoly := (var k,[])

@[simp] private theorem eval_gint (x) (a b) :
    evalG x (gint a b) = (a : ℂ) + (b : ℂ)*Complex.I := by
  apply Complex.ext <;> simp [evalG,gint,Complex.mul_re,Complex.mul_im]

@[simp] private theorem eval_gx (x) (k) :
    evalG x (gx k) = (x k : ℂ) := by
  apply Complex.ext <;> simp [evalG,gx,eval]

private def reflectedLift (m : ℤ) (i : Fin 3) : LiftPoly :=
  if i = 0 then (gint m 0,gint 0 0,gint 0 0)
  else if i = 1 then (gint m 0,gint 1 1,gint 1 0)
  else (gint m 0,gint 1 (-1),gint 1 0)

private theorem eval_reflectedLift (x) (m : ℤ) (i : Fin 3) :
    evalLift x (reflectedLift m i) = reflectedHomogeneous (m : ℝ) i := by
  unfold reflectedLift reflectedHomogeneous
  split
  · simp [evalLift,sub_eq_add_neg]
  · split <;> simp [evalLift,sub_eq_add_neg]

private def joinLift (s m : ℤ) (k : ℕ) (z w : LiftPoly) : LiftPoly :=
  let pair := gadd (gmul z.1 (gconj w.1))
    (gscale s (gadd (gmul z.2.1 (gconj w.2.1)) (gmul z.2.2 (gconj w.2.2))))
  let a := gscale m (gadd (gint 1 0) (gscale (-1) (gx k)))
  let b := gmul (gx k) pair
  (gadd (gmul a z.1) (gmul b w.1),
   gadd (gmul a z.2.1) (gmul b w.2.1),
   gadd (gmul a z.2.2) (gmul b w.2.2))

private theorem eval_joinLift (x) (s m : ℤ) (k) (z w)
    (t : I) (h : x k = t.val) :
    evalLift x (joinLift s m k z w) = polynomialJoin ((s : ℝ) : ℂ) (m : ℝ)
      (evalLift x z) (evalLift x w) t := by
  simp only [joinLift,evalLift,polynomialJoin,signedHomPair,eval_gadd,eval_gmul,eval_gconj,
    eval_gscale,eval_gint,eval_gx]
  change _ = (_ * evalG x z.1 + _ * evalG x w.1,
    _ * evalG x z.2.1 + _ * evalG x w.2.1,
    _ * evalG x z.2.2 + _ * evalG x w.2.2)
  rw [h]
  push_cast
  simp only [Int.cast_one,Int.cast_zero,Int.cast_neg,zero_mul,add_zero,neg_one_mul,sub_eq_add_neg]

private def edgeLift (s m : ℤ) (i : Fin 3) (k : ℕ) : LiftPoly :=
  joinLift s (m^2) k (reflectedLift m (edgeLeft i)) (reflectedLift m (edgeRight i))

private def pairLift (s m : ℤ) (i : Fin 3) (k : ℕ) : LiftPoly :=
  joinLift s (m^6) (k+2) (edgeLift s m (pairLeft i) k) (edgeLift s m (pairRight i) (k+1))

private def stageLift (s m : ℤ) (i j : Fin 3) : LiftPoly :=
  joinLift s (m^18) 6 (pairLift s m i 0) (pairLift s m j 3)

def exactStageScore (s m N D : ℤ) (i j : Fin 3) : Poly :=
  let w := stageLift s m i j
  add (scale N (gmul w.1 (gconj w.1)).1)
    (scale (-s*D) (gmul w.2.2 (gconj w.1)).2)

private theorem eval_edgeLift (x) (s m : ℤ) (i : Fin 3) (k) (t : I) (h : x k = t.val) :
    evalLift x (edgeLift s m i k) =
      edgePolynomial ((s : ℝ) : ℂ) m (reflectedHomogeneous m) i t := by
  simp only [edgeLift,eval_joinLift x s _ k _ _ t h,eval_reflectedLift,Int.cast_pow,edgePolynomial]

private theorem eval_pairLift (x) (s m : ℤ) (i : Fin 3) (k) (a b c : I)
    (ha : x k = a.val) (hb : x (k+1) = b.val) (hc : x (k+2) = c.val) :
    evalLift x (pairLift s m i k) =
      pairPolynomial ((s : ℝ) : ℂ) m (reflectedHomogeneous m) i a b c := by
  simp only [pairLift,eval_joinLift x s _ _ _ _ c hc,eval_edgeLift x s m _ k a ha,
    eval_edgeLift x s m _ (k+1) b hb,Int.cast_pow,pairPolynomial]

def chartArgs (a b c d e f u : I) (k : ℕ) : ℝ :=
  match k with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => u
  | _ => 0

private theorem eval_stageLift (s m : ℤ) (i j : Fin 3) (a b c d e f u : I) :
    evalLift (chartArgs a b c d e f u) (stageLift s m i j) =
      stageThreePolynomial ((s : ℝ) : ℂ) m (reflectedHomogeneous m) i j a b c d e f u := by
  rw [stageLift,eval_joinLift _ _ _ _ _ _ u rfl,
    eval_pairLift _ _ _ _ 0 a b c rfl rfl rfl,eval_pairLift _ _ _ _ 3 d e f rfl rfl rfl]
  simp only [Int.cast_pow,stageThreePolynomial]

theorem exactStageScore_eval (s m N D : ℤ) (i j : Fin 3) (a b c d e f u : I) :
    let W := stageThreePolynomial ((s : ℝ) : ℂ) m (reflectedHomogeneous m) i j a b c d e f u
    eval (chartArgs a b c d e f u) (exactStageScore s m N D i j) =
      (N : ℝ)*Complex.normSq W.1 - (s : ℝ)*D*(W.2.2 * conj W.1).im := by
  let x := chartArgs a b c d e f u
  let w := stageLift s m i j
  change eval x (add (scale N (gmul w.1 (gconj w.1)).1)
    (scale (-s*D) (gmul w.2.2 (gconj w.1)).2)) = _
  simp only [eval_add,eval_scale,Int.cast_neg,Int.cast_mul]
  change (N : ℝ) * (evalG x (gmul w.1 (gconj w.1))).re +
    (-(s:ℝ)*D) * (evalG x (gmul w.2.2 (gconj w.1))).im = _
  simp only [eval_gmul,eval_gconj,Complex.mul_conj,Complex.ofReal_re]
  change (N : ℝ) * Complex.normSq (evalLift x w).1 +
    (-(s:ℝ)*D)*((evalLift x w).2.2 * conj (evalLift x w).1).im = _
  rw [show evalLift x w = _ from eval_stageLift s m i j a b c d e f u]
  ring

end KKM.ComplexHullBoundary
