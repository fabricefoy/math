import ChenTeoMetric

/-! Exact evaluation of the first curvature jet by tabulating the
Christoffel symbols and their derivatives before taking contractions.
The tables evaluate the expressions proved correct in ChenTeoMetric. -/

open scoped BigOperators

namespace ChenTeo

open KKM.Kerr (I Expr)
open KKM.Kerr.Expr

private theorem eval_diff_add (x : I → ℚ) (m : I) (a b : Expr) :
    eval x (diff m (a + b)) = eval x (diff m a) + eval x (diff m b) := by
  change eval x (diff m (KKM.Kerr.Expr.add a b)) = _
  cases a <;> cases b <;> simp [KKM.Kerr.Expr.add, diff]

private theorem eval_diff_mul (x : I → ℚ) (m : I) (a b : Expr) :
    eval x (diff m (a * b)) =
      eval x (diff m a) * eval x b + eval x a * eval x (diff m b) := by
  change eval x (diff m (KKM.Kerr.Expr.mul a b)) = _
  cases a <;> cases b <;>
    simp [KKM.Kerr.Expr.mul, diff, eval] <;>
    (split <;> simp_all [diff, eval]) <;>
    (split_ifs <;> simp_all [eval])

private theorem eval_diff_neg (x : I → ℚ) (m : I) (a : Expr) :
    eval x (diff m (-a)) = -eval x (diff m a) := by
  change eval x (diff m (Expr.num (-1) * a)) = _
  simp [eval_diff_mul, diff]

private theorem eval_diff_sub (x : I → ℚ) (m : I) (a b : Expr) :
    eval x (diff m (a - b)) = eval x (diff m a) - eval x (diff m b) := by
  change eval x (diff m (a + -b)) = _
  rw [eval_diff_add, eval_diff_neg, sub_eq_add_neg]

private theorem eval_diff_sum (x : I → ℚ) (m : I) (f : I → Expr) :
    eval x (diff m (sum f)) = ∑ i, eval x (diff m (f i)) := by
  simp only [sum, Fin.sum_univ_four, eval_diff_add]

private abbrev Table3 := Vector (Vector (Vector ℚ 4) 4) 4

private def make3 (f : I → I → I → ℚ) : Table3 :=
  Vector.ofFn fun s => Vector.ofFn fun a => Vector.ofFn (f s a)

private def get3 (t : Table3) (s a b : I) : ℚ := t[s][a][b]

@[simp] private theorem get3_make3 (f : I → I → I → ℚ) (s a b : I) :
    get3 (make3 f) s a b = f s a b := by simp [get3, make3]

private theorem get4_ofFn {A : Type} (f : I → A) (i : I) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

private def gTable : Vector (Vector ℚ 4) 4 := Vector.ofFn fun a => Vector.ofFn (metricQ a)

private def dgTable : Vector (Vector (Vector ℚ 4) 4) 4 :=
  Vector.ofFn fun m => Vector.ofFn fun a => Vector.ofFn fun b =>
    eval pointQ (diff m (metricExpr a b))

private def symbolTable : Table3 :=
  make3 fun s a b => eval pointQ (symbolExpr s a b)

private def dSymbolTable : Vector Table3 4 :=
  Vector.ofFn fun m => make3 fun s a b => eval pointQ (diff m (symbolExpr s a b))

private def ddSymbolTable : Vector (Vector Table3 4) 4 :=
  Vector.ofFn fun m => Vector.ofFn fun n => make3 fun s a b =>
    eval pointQ (diff m (diff n (symbolExpr s a b)))

private def symb (s a b : I) : ℚ := get3 symbolTable s a b
private def dsymb (m s a b : I) : ℚ := get3 (dSymbolTable.get m) s a b
private def ddsymb (m n s a b : I) : ℚ := get3 ((ddSymbolTable.get m).get n) s a b

private def raised (s a b d : I) : ℚ :=
  dsymb a s b d - dsymb b s a d +
    ∑ l, (symb s a l * symb l b d - symb s b l * symb l a d)

private def dRaised (m s a b d : I) : ℚ :=
  ddsymb m a s b d - ddsymb m b s a d +
    ∑ l, (dsymb m s a l * symb l b d + symb s a l * dsymb m l b d -
      (dsymb m s b l * symb l a d + symb s b l * dsymb m l a d))

private def curv (a b c d : I) : ℚ :=
  ∑ s, (gTable.get c).get s * raised s a b d

private theorem curv_eq (a b c d : I) : curv a b c d = curvatureQ a b c d := by
  simp only [curv, curvatureQ, curvatureExpr, eval_sum, eval_mul, eval_add, eval_sub,
    raised, dsymb, symb, dSymbolTable, symbolTable, get4_ofFn, get3_make3, gTable,
    Vector.getElem_ofFn, metricQ]

private def partialR (m a b c d : I) : ℚ :=
  ∑ s, (((dgTable.get m).get c).get s * raised s a b d + (gTable.get c).get s * dRaised m s a b d)

private theorem partial_eq (m a b c d : I) :
    partialR m a b c d = eval pointQ (diff m (curvatureExpr a b c d)) := by
  simp only [partialR, curvatureExpr, eval_diff_sum, eval_diff_mul, eval_diff_add, eval_diff_sub,
    eval_sum, eval_mul, eval_add, eval_sub, raised, dRaised, ddsymb, dsymb, symb,
    dSymbolTable, ddSymbolTable, symbolTable, get4_ofFn, get3_make3, dgTable,
    gTable, Vector.getElem_ofFn, metricQ]

/-- Evaluate the same derivative using tabulated symbol jets. -/
def fastDerivative (m a b c d : I) : ℚ :=
  partialR m a b c d -
    ∑ s, (symb s m a * curv s b c d + symb s m b * curv a s c d +
      symb s m c * curv a b s d + symb s m d * curv a b c s)

theorem fastDerivative_eq (m a b c d : I) :
    fastDerivative m a b c d = derivativeQ m a b c d := by
  simp only [fastDerivative, derivativeQ, covDerivativeExpr, partial_eq, curv_eq, symb,
    symbolTable, get3_make3, eval_sub, eval_sum, eval_add, eval_mul, curvatureQ]

end ChenTeo
