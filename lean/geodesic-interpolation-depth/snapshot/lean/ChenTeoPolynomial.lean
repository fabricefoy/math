import ChenTeoBernstein

/-! Exact sparse trivariate polynomials for comparing the metric minors
with the already checked Bernstein arrays. -/

namespace ChenTeo

abbrev Powers := ℕ × ℕ × ℕ
abbrev Monomial := Powers × ℚ
abbrev Poly := List Monomial

namespace Poly

def monoValue (x : Fin 3 → ℝ) (m : Monomial) : ℝ :=
  (m.2 : ℝ) * x 0 ^ m.1.1 * x 1 ^ m.1.2.1 * x 2 ^ m.1.2.2

def value (x : Fin 3 → ℝ) (p : Poly) : ℝ := (p.map (monoValue x)).sum

private def before (a b : Powers) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧
    (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

private instance (a b : Powers) : Decidable (before a b) := by unfold before; infer_instance

def term (e : Powers) (c : ℚ) : Poly := if c = 0 then [] else [(e, c)]

@[simp] theorem value_term (x : Fin 3 → ℝ) (e : Powers) (c : ℚ) :
    value x (term e c) = monoValue x (e, c) := by
  by_cases h : c = 0 <;> simp [term, value, monoValue, h]

private def insert (m : Monomial) : Poly → Poly
  | [] => term m.1 m.2
  | a :: p =>
    if m.1 = a.1 then term a.1 (m.2 + a.2) ++ p
    else if before m.1 a.1 then term m.1 m.2 ++ a :: p
    else a :: insert m p

private theorem value_append (x : Fin 3 → ℝ) (a b : Poly) :
    value x (a ++ b) = value x a + value x b := by simp [value]

private theorem value_cons (x : Fin 3 → ℝ) (a : Monomial) (b : Poly) :
    value x (a :: b) = monoValue x a + value x b := by simp [value]

private theorem value_insert (x : Fin 3 → ℝ) (m : Monomial) (p : Poly) :
    value x (insert m p) = monoValue x m + value x p := by
  induction p with
  | nil =>
    rw [insert, value_term]
    simp [value]
  | cons a p ih =>
    by_cases h : m.1 = a.1
    · simp only [insert, h, if_true, value_append, value_term, value_cons,
        monoValue, Rat.cast_add]
      ring
    · simp only [insert, h, if_false]
      split
      · simp [value_append]
      · rw [value_cons, ih, value_cons]
        ring

def add (p q : Poly) : Poly := p.foldr insert q

@[simp] theorem value_add (x : Fin 3 → ℝ) (p q : Poly) :
    value x (add p q) = value x p + value x q := by
  induction p with
  | nil => simp [add, value]
  | cons a p ih =>
    change value x (insert a (add p q)) = _
    rw [value_insert, ih, value_cons]
    ring

private def timesMono (a b : Monomial) : Monomial :=
  ((a.1.1 + b.1.1, a.1.2.1 + b.1.2.1, a.1.2.2 + b.1.2.2), a.2 * b.2)

private theorem value_mul_mono (x : Fin 3 → ℝ) (a : Monomial) (p : Poly) :
    value x (p.map (timesMono a)) = monoValue x a * value x p := by
  induction p with
  | nil => simp [value]
  | cons b p ih =>
    rw [List.map_cons, value_cons, value_cons, ih, mul_add]
    congr 1
    simp only [monoValue, timesMono, Rat.cast_mul, pow_add]
    ring

def mul (p q : Poly) : Poly :=
  p.foldr (fun a acc => add (q.map (timesMono a)) acc) []

@[simp] theorem value_mul (x : Fin 3 → ℝ) (p q : Poly) :
    value x (mul p q) = value x p * value x q := by
  induction p with
  | nil => simp [mul, value]
  | cons a p ih =>
    change value x (add (q.map (timesMono a)) (mul p q)) = _
    rw [value_add, value_mul_mono, ih, value_cons, add_mul]

def cnst (c : ℚ) : Poly := term (0, 0, 0) c

@[simp] theorem value_cnst (x : Fin 3 → ℝ) (c : ℚ) : value x (cnst c) = c := by
  simp [cnst, monoValue]

def sub (p q : Poly) : Poly := add p (mul (cnst (-1)) q)

@[simp] theorem value_sub (x : Fin 3 → ℝ) (p q : Poly) :
    value x (sub p q) = value x p - value x q := by
  simp [sub, sub_eq_add_neg]

def var (i : Fin 3) : Poly :=
  match i.val with
  | 0 => term (1, 0, 0) 1
  | 1 => term (0, 1, 0) 1
  | _ => term (0, 0, 1) 1

@[simp] theorem value_var (x : Fin 3 → ℝ) (i : Fin 3) : value x (var i) = x i := by
  fin_cases i
  · change value x (term (1, 0, 0) 1) = x 0
    norm_num [monoValue]
  · change value x (term (0, 1, 0) 1) = x 1
    norm_num [monoValue]
  · change value x (term (0, 0, 1) 1) = x 2
    norm_num [monoValue]

def pow (p : Poly) : ℕ → Poly
  | 0 => cnst 1
  | n+1 => mul (pow p n) p

@[simp] theorem value_pow (x : Fin 3 → ℝ) (p : Poly) (n : ℕ) :
    value x (pow p n) = value x p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, pow_succ, ih]

def sum {ι : Type*} (xs : List ι) (f : ι → Poly) : Poly :=
  xs.foldr (fun i acc => add (f i) acc) []

@[simp] theorem value_sum (x : Fin 3 → ℝ) {ι : Type*} (xs : List ι) (f : ι → Poly) :
    value x (sum xs f) = (xs.map fun i => value x (f i)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change value x (add (f a) (sum xs f)) =
      value x (f a) + (xs.map fun i => value x (f i)).sum
    rw [value_add, ih]

@[simp] theorem value_sum_fin (x : Fin 3 → ℝ) {n : ℕ} (f : Fin n → Poly) :
    value x (sum (List.finRange n) f) = ∑ i, value x (f i) := by
  rw [value_sum]
  simp [List.finRange, Function.comp_def, List.sum_ofFn]

end Poly

open Poly

private def basis (i : Fin 3) (n k : ℕ) : Poly :=
  mul (cnst (n.choose k)) (mul (pow (var i) k) (pow (sub (cnst 1) (var i)) (n-k)))

def Bernstein.basisValue (x : Fin 3 → ℝ) (i : Fin 3) (n k : ℕ) : ℝ :=
  BernsteinMidpoint.basis n k (x i)

private theorem basis_value (x : Fin 3 → ℝ) (i : Fin 3) (n k : ℕ) :
    value x (basis i n k) = Bernstein.basisValue x i n k := by
  simp [basis, Bernstein.basisValue, BernsteinMidpoint.basis]

/-- Tensor-product Bernstein evaluation on the normalized unit cube. -/
noncomputable def Bernstein.value (b : Bernstein) (x : Fin 3 → ℝ) : ℝ :=
  ((List.range (b.degrees.1+1)).map fun i =>
    ((List.range (b.degrees.2.1+1)).map fun j =>
      ((List.range (b.degrees.2.2+1)).map fun k =>
        (b.entry i j k : ℝ) *
          (Bernstein.basisValue x 0 b.degrees.1 i * Bernstein.basisValue x 1 b.degrees.2.1 j *
            Bernstein.basisValue x 2 b.degrees.2.2 k)).sum).sum).sum

/-- Expand the stored integer coefficients into a common monomial basis. -/
def Bernstein.expand (b : Bernstein) : Poly :=
  sum (List.range (b.degrees.1+1)) fun i =>
    sum (List.range (b.degrees.2.1+1)) fun j =>
      sum (List.range (b.degrees.2.2+1)) fun k =>
        mul (cnst (b.entry i j k))
          (mul (mul (basis 0 b.degrees.1 i) (basis 1 b.degrees.2.1 j))
            (basis 2 b.degrees.2.2 k))

@[simp] theorem Bernstein.value_expand (b : Bernstein) (x : Fin 3 → ℝ) :
    Poly.value x b.expand = b.value x := by
  simp [Bernstein.expand, Bernstein.value, Poly.value_sum, basis_value]

end ChenTeo
