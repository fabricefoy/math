import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Sparse integer polynomials for constructing the chart coefficients. -/
namespace KKM.IntegerPowerPolynomial

abbrev Poly := List (List ℕ × ℤ)

noncomputable def monomial : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 1
  | e :: es, x => x 0 ^ e * monomial es (fun k => x (k+1))

noncomputable def eval (x : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | (e,c) :: p => (c : ℝ) * monomial e x + eval x p

def exponents : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: exponents as bs

theorem monomial_exponents (a b : List ℕ) (x : ℕ → ℝ) :
    monomial (exponents a b) x = monomial a x * monomial b x := by
  induction a generalizing b x with
  | nil => simp [exponents,monomial]
  | cons a as ih =>
    cases b with
    | nil => simp [exponents,monomial]
    | cons b bs => simp only [exponents,monomial,pow_add,ih]; ring

private def collect (e : List ℕ) (c : ℤ) : Poly → Poly
  | [] => if c = 0 then [] else [(e,c)]
  | (f,d) :: p => if e = f then collect e (c+d) p
    else if c = 0 then collect f d p else (e,c) :: collect f d p

private def compact (p : Poly) : Poly :=
  match p.mergeSort (fun l r => compare l.1 r.1 != .gt) with
  | [] => []
  | (e,c) :: rest => collect e c rest

def add (p q : Poly) : Poly := compact (p ++ q)

def scale (c : ℤ) (p : Poly) : Poly :=
  if c = 0 then [] else p.map fun (e,d) => (e,c*d)

def mulTerm (e : List ℕ) (c : ℤ) (p : Poly) : Poly :=
  p.map fun (f,d) => (exponents e f,c*d)

def mul (p q : Poly) : Poly := compact (p.flatMap fun (e,c) => mulTerm e c q)

def constant (c : ℤ) : Poly := if c = 0 then [] else [([],c)]
def var (k : ℕ) : Poly := [(List.replicate k 0 ++ [1],1)]

private theorem eval_collect (x : ℕ → ℝ) (e : List ℕ) (c : ℤ) (p : Poly) :
    eval x (collect e c p) = (c : ℝ) * monomial e x + eval x p := by
  induction p generalizing e c with
  | nil => by_cases h : c = 0 <;> simp [collect,h,eval]
  | cons a p ih =>
    obtain ⟨f,d⟩ := a
    by_cases h : e = f
    · subst f
      simp only [collect,if_true,eval,ih,Int.cast_add]; ring
    · by_cases hc : c = 0 <;> simp [collect,h,hc,eval,ih,add_assoc]

private theorem eval_perm (x : ℕ → ℝ) {p q : Poly} (h : p.Perm q) :
    eval x p = eval x q := by
  induction h with
  | nil => rfl
  | cons a _ ih => cases a; simp [eval,ih]
  | swap a b _ => cases a; cases b; simp only [eval]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp] private theorem eval_compact (x : ℕ → ℝ) (p : Poly) :
    eval x (compact p) = eval x p := by
  rw [← eval_perm x (List.mergeSort_perm p (fun l r => compare l.1 r.1 != .gt))]
  unfold compact
  split <;> simp [*,eval_collect,eval]

@[simp] private theorem eval_append (x : ℕ → ℝ) (p q : Poly) :
    eval x (p ++ q) = eval x p + eval x q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => cases a; simp [eval,ih,add_assoc]

@[simp] theorem eval_add (x : ℕ → ℝ) (p q : Poly) :
    eval x (add p q) = eval x p + eval x q := by simp [add]

@[simp] theorem eval_scale (x : ℕ → ℝ) (c : ℤ) (p : Poly) :
    eval x (scale c p) = (c : ℝ) * eval x p := by
  by_cases h : c = 0
  · simp [scale,h,eval]
  simp only [scale,h,if_false]
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    obtain ⟨e,d⟩ := a
    simp only [List.map_cons,eval,Int.cast_mul,ih]; ring

theorem eval_mulTerm (x : ℕ → ℝ) (e : List ℕ) (c : ℤ) (p : Poly) :
    eval x (mulTerm e c p) = (c : ℝ) * monomial e x * eval x p := by
  induction p with
  | nil => simp [mulTerm,eval]
  | cons a p ih =>
    obtain ⟨f,d⟩ := a
    simp only [mulTerm,List.map_cons,eval,Int.cast_mul,monomial_exponents] at *
    rw [ih]; ring

@[simp] theorem eval_mul (x : ℕ → ℝ) (p q : Poly) :
    eval x (mul p q) = eval x p * eval x q := by
  rw [mul,eval_compact]
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    obtain ⟨e,c⟩ := a
    simp only [List.flatMap_cons,eval_append,eval_mulTerm,ih,eval]; ring

@[simp] theorem eval_constant (x : ℕ → ℝ) (c : ℤ) :
    eval x (constant c) = c := by
  by_cases h : c = 0 <;> simp [constant,h,eval,monomial]

@[simp] theorem eval_var (x : ℕ → ℝ) (k : ℕ) : eval x (var k) = x k := by
  simp only [var,eval,Int.cast_one,one_mul,add_zero]
  induction k generalizing x with
  | zero => simp [monomial]
  | succ k ih => simpa [List.replicate_succ,monomial,Nat.add_comm] using ih (fun j => x (j+1))

end KKM.IntegerPowerPolynomial
