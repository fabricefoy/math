import EuclideanKerrCurvature

/-! Exact bivariate normalization for the Kerr chart. Denominators are
products of the five displayed chart factors. -/

open scoped BigOperators

namespace KKM.Kerr
open Expr

namespace Certificate

private abbrev Monomial := ℕ × ℕ × ℚ
private abbrev Poly := List Monomial

private def monoValue (r x : ℝ) (m : Monomial) : ℝ :=
  (m.2.2 : ℝ) * r ^ m.1 * x ^ m.2.1

private def value (r x : ℝ) (p : Poly) : ℝ :=
  (p.map (monoValue r x)).sum

private def insert (m : Monomial) : Poly → Poly
  | [] => if m.2.2 = 0 then [] else [m]
  | a :: p =>
    if m.1 = a.1 ∧ m.2.1 = a.2.1 then
      let c := m.2.2 + a.2.2
      if c = 0 then p else (m.1, m.2.1, c) :: p
    else if (m.1 < a.1) ∨ (m.1 = a.1 ∧ m.2.1 < a.2.1) then
      if m.2.2 = 0 then a :: p else m :: a :: p
    else a :: insert m p

private theorem value_insert (r x : ℝ) (m : Monomial) (p : Poly) :
    value r x (insert m p) = monoValue r x m + value r x p := by
  induction p with
  | nil =>
    by_cases h : m.2.2 = 0 <;> simp [insert, h, value, monoValue]
  | cons a p ih =>
    by_cases h : m.1 = a.1 ∧ m.2.1 = a.2.1
    · rw [insert, if_pos h]
      have hc : (↑(m.2.2 + a.2.2) : ℝ) = (m.2.2 : ℝ) + (a.2.2 : ℝ) := Rat.cast_add _ _
      by_cases hz : m.2.2 + a.2.2 = 0
      · simp only [hz, if_true]
        simp only [hz, Rat.cast_zero] at hc
        simp only [value, List.map_cons, List.sum_cons, monoValue, ← h.1, ← h.2]
        linear_combination (r ^ m.1 * x ^ m.2.1) * hc
      · simp only [hz, if_false, value, List.map_cons, List.sum_cons, monoValue, ← h.1, ← h.2, Rat.cast_add]
        ring
    · by_cases ho : m.1 < a.1 ∨ m.1 = a.1 ∧ m.2.1 < a.2.1
      · by_cases hm : m.2.2 = 0 <;> simp [insert, h, ho, hm, value, monoValue]
      · simp only [insert, h, ho, if_false, value, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        ring

private def pAdd (p q : Poly) : Poly := p.foldr insert q

private theorem value_add (r x : ℝ) (p q : Poly) :
    value r x (pAdd p q) = value r x p + value r x q := by
  induction p with
  | nil => simp [pAdd, value]
  | cons a p ih =>
    change value r x (insert a (pAdd p q)) = _
    rw [value_insert, ih]
    simp [value, add_assoc]

private def timesMono (a b : Monomial) : Monomial :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 * b.2.2)

private def pMul (p q : Poly) : Poly :=
  p.foldr (fun a acc => pAdd (q.map (timesMono a)) acc) []

private theorem value_timesMono (r x : ℝ) (a : Monomial) (q : Poly) :
    value r x (q.map (timesMono a)) = monoValue r x a * value r x q := by
  induction q with
  | nil => simp [value]
  | cons b q ih =>
    have h : monoValue r x (timesMono a b) = monoValue r x a * monoValue r x b := by
      simp only [monoValue, timesMono, Rat.cast_mul, pow_add]
      ring
    change monoValue r x (timesMono a b) + value r x (q.map (timesMono a)) =
      monoValue r x a * (monoValue r x b + value r x q)
    rw [h, ih, mul_add]

private theorem value_mul (r x : ℝ) (p q : Poly) :
    value r x (pMul p q) = value r x p * value r x q := by
  induction p with
  | nil => simp [pMul, value]
  | cons a p ih =>
    change value r x (pAdd (q.map (timesMono a)) (pMul p q)) =
      (monoValue r x a + value r x p) * value r x q
    rw [value_add, value_timesMono, ih, add_mul]

private def constant (q : ℚ) : Poly := if q = 0 then [] else [(0, 0, q)]

private theorem value_constant (r x : ℝ) (q : ℚ) : value r x (constant q) = q := by
  by_cases h : q = 0 <;> simp [constant, h, value, monoValue]

private def pPow (p : Poly) : ℕ → Poly
  | 0 => constant 1
  | n + 1 => pMul (pPow p n) p

private theorem value_pow (r x : ℝ) (p : Poly) (n : ℕ) :
    value r x (pPow p n) = value r x p ^ n := by
  induction n with
  | zero => simp [pPow, value_constant]
  | succ n ih => rw [pPow, value_mul, ih, pow_succ]

private def factors (i : Fin 5) : Expr := ![band, delta, sigma, zExpr true, zExpr false] i

private def factorPoly (i : Fin 5) : Poly :=
  ![[(0, 0, 1), (0, 2, -1)],
    [(0, 0, -1/4), (1, 0, -2), (2, 0, 1)],
    [(0, 2, -1/4), (2, 0, 1)],
    [(0, 1, -1/2), (1, 0, 1)],
    [(0, 1, 1/2), (1, 0, 1)]] i

private theorem factorValue (x : X) (i : Fin 5) :
    value (x 1) (x 2) (factorPoly i) = eval x (factors i) := by
  fin_cases i <;>
    norm_num [factorPoly, factors, band, delta, sigma, radialBlock, zExpr, spin, latitude, radius,
      value, monoValue, Expr.eval, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private noncomputable def denominator (x : X) (d : Fin 5 → ℕ) : ℝ := ∏ i, eval x (factors i) ^ d i

private def denominatorPoly (d : Fin 5 → ℕ) : Poly :=
  pMul (pPow (factorPoly 0) (d 0)) <|
    pMul (pPow (factorPoly 1) (d 1)) <|
    pMul (pPow (factorPoly 2) (d 2)) <|
    pMul (pPow (factorPoly 3) (d 3)) (pPow (factorPoly 4) (d 4))

private theorem value_denominator (x : X) (d : Fin 5 → ℕ) :
    value (x 1) (x 2) (denominatorPoly d) = denominator x d := by
  simp only [denominatorPoly, value_mul, value_pow, factorValue, denominator, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private theorem denom_add (x : X) (d e : Fin 5 → ℕ) :
    denominator x (d + e) = denominator x d * denominator x e := by
  simp only [denominator, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem denom_ne (x : X) (h : ∀ i, eval x (factors i) ≠ 0) (d : Fin 5 → ℕ) :
    denominator x d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

private structure Form where
  numerator : Poly
  den : Fin 5 → ℕ

private noncomputable def Form.real (x : X) (f : Form) : ℝ :=
  value (x 1) (x 2) f.numerator / denominator x f.den

private def Form.add (a b : Form) : Form :=
  let d := fun i => max (a.den i) (b.den i)
  ⟨pAdd (pMul a.numerator (denominatorPoly (d - a.den)))
         (pMul b.numerator (denominatorPoly (d - b.den))), d⟩

private def Form.mul (a b : Form) : Form :=
  ⟨pMul a.numerator b.numerator, a.den + b.den⟩

private theorem Form.real_add (x : X) (h : ∀ i, eval x (factors i) ≠ 0) (a b : Form) :
    (a.add b).real x = a.real x + b.real x := by
  let d := fun i => max (a.den i) (b.den i)
  have ha : a.den + (d - a.den) = d := funext fun i => Nat.add_sub_of_le (le_max_left _ _)
  have hb : b.den + (d - b.den) = d := funext fun i => Nat.add_sub_of_le (le_max_right _ _)
  have ha' := (denom_add x a.den (d - a.den)).symm
  have hb' := (denom_add x b.den (d - b.den)).symm
  rw [ha] at ha'
  rw [hb] at hb'
  change (value (x 1) (x 2) (pAdd _ _)) / denominator x d = _
  simp only [Form.real, value_add, value_mul, value_denominator]
  rw [add_div]
  congr 1
  · change (value (x 1) (x 2) a.numerator * denominator x (d - a.den)) / denominator x d = _
    rw [← ha']
    exact mul_div_mul_right _ _ (denom_ne x h _)
  · change (value (x 1) (x 2) b.numerator * denominator x (d - b.den)) / denominator x d = _
    rw [← hb']
    exact mul_div_mul_right _ _ (denom_ne x h _)

private theorem Form.real_mul (x : X) (a b : Form) :
    (a.mul b).real x = a.real x * b.real x := by
  simp [Form.real, Form.mul, value_mul, denom_add, div_mul_div_comm]

private def Form.const (q : ℚ) : Form := ⟨constant q, 0⟩

private theorem Form.real_const (x : X) (q : ℚ) : (Form.const q).real x = q := by
  simp [Form.const, Form.real, value_constant, denominator]

private def Form.invFactor (i : Fin 5) : Form := ⟨constant 1, Pi.single i 1⟩

private theorem Form.real_invFactor (x : X) (i : Fin 5) :
    (Form.invFactor i).real x = (eval x (factors i))⁻¹ := by
  have h : denominator x (Pi.single i 1) = eval x (factors i) := by
    unfold denominator
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj, Ne.symm hj]
    · simp
  simp [Form.invFactor, Form.real, value_constant, h, one_div]

deriving instance DecidableEq for Expr

private def inverseForm (e : Expr) : Option Form :=
  if e = factors 0 then some (.invFactor 0)
  else if e = factors 1 then some (.invFactor 1)
  else if e = factors 2 then some (.invFactor 2)
  else if e = factors 3 then some (.invFactor 3)
  else if e = factors 4 then some (.invFactor 4)
  else match e with
  | .num q => some (.const q⁻¹)
  | .times a b => return (← inverseForm a).mul (← inverseForm b)
  | _ => none

private theorem inverseForm_sound (x : X) (e : Expr) (f : Form)
    (h : inverseForm e = some f) : f.real x = (eval x e)⁻¹ := by
  induction e generalizing f
  all_goals
    unfold inverseForm at h
    split at h
    · obtain ⟨rfl⟩ := h; rename_i he; rw [he, Form.real_invFactor]
    split at h
    · obtain ⟨rfl⟩ := h; rename_i he; rw [he, Form.real_invFactor]
    split at h
    · obtain ⟨rfl⟩ := h; rename_i he; rw [he, Form.real_invFactor]
    split at h
    · obtain ⟨rfl⟩ := h; rename_i he; rw [he, Form.real_invFactor]
    split at h
    · obtain ⟨rfl⟩ := h; rename_i he; rw [he, Form.real_invFactor]
  all_goals try contradiction
  case num =>
    obtain ⟨rfl⟩ := h
    simp [Form.real_const, Expr.eval, Rat.cast_inv]
  case times =>
    rename_i a b ha hb _ _ _ _ _
    cases h₁ : inverseForm a with
    | none => simp [h₁] at h
    | some p =>
      cases h₂ : inverseForm b with
      | none => simp [h₁, h₂] at h
      | some q =>
        simp [h₁, h₂] at h
        subst f
        rw [Form.real_mul, ha _ h₁, hb _ h₂]
        simp [Expr.eval, mul_inv_rev, mul_comm]

private def coordForm (i : I) : Option Form :=
  if i = 1 then some ⟨[(1, 0, 1)], 0⟩
  else if i = 2 then some ⟨[(0, 1, 1)], 0⟩
  else none

private def normalize : Expr → Option Form
  | .num q => some (Form.const q)
  | .coord i => coordForm i
  | .plus a b => return (← normalize a).add (← normalize b)
  | .times a b => return (← normalize a).mul (← normalize b)
  | .recip a => inverseForm a

private theorem normalize_sound (x : X) (hd : ∀ i, eval x (factors i) ≠ 0)
    (e : Expr) (f : Form) (hf : normalize e = some f) :
    f.real x = eval x e := by
  induction e generalizing f with
  | num q =>
    obtain ⟨rfl⟩ := hf
    exact Form.real_const x q
  | coord i =>
    change coordForm i = _ at hf
    unfold coordForm at hf
    split at hf
    · rename_i hi
      subst i
      obtain ⟨rfl⟩ := hf
      simp [Form.real, value, monoValue, denominator, Expr.eval]
    split at hf
    · rename_i hi
      subst i
      obtain ⟨rfl⟩ := hf
      simp [Form.real, value, monoValue, denominator, Expr.eval]
    · contradiction
  | recip a => exact inverseForm_sound x a f hf
  | plus a b ha hb =>
    cases hₐ : normalize a with
    | none => simp [normalize, hₐ] at hf
    | some p =>
      cases hᵦ : normalize b with
      | none => simp [normalize, hₐ, hᵦ] at hf
      | some q =>
        simp [normalize, hₐ, hᵦ] at hf
        subst f
        rw [Form.real_add x hd, ha _ hₐ, hb _ hᵦ]
        rfl
  | times a b ha hb =>
    cases hₐ : normalize a with
    | none => simp [normalize, hₐ] at hf
    | some p =>
      cases hᵦ : normalize b with
      | none => simp [normalize, hₐ, hᵦ] at hf
      | some q =>
        simp [normalize, hₐ, hᵦ] at hf
        subst f
        rw [Form.real_mul, ha _ hₐ, hb _ hᵦ]
        rfl

/-- The five denominators needed in the chart are all nonzero here. -/
def Domain (x : X) : Prop := Exterior x ∧ eval x (zExpr true) ≠ 0 ∧ eval x (zExpr false) ≠ 0

private theorem factors_nonzero {x : X} (hx : Domain x) (i : Fin 5) : eval x (factors i) ≠ 0 := by
  fin_cases i
  · exact hx.1.2.2.ne'
  · exact hx.1.2.1.ne'
  · exact hx.1.1.ne'
  · exact hx.2.1
  · exact hx.2.2

/-- A successful certificate proves equality throughout the chart domain. -/
def same (a b : Expr) : Bool :=
  match normalize (a - b) with
  | none => false
  | some f => f.numerator.isEmpty

theorem same_sound {x : X} (hx : Domain x) {a b : Expr} (h : same a b = true) :
    eval x a = eval x b := by
  unfold same at h
  cases hf : normalize (a - b) with
  | none => simp [hf] at h
  | some f =>
    have hz : f.numerator = [] := by simpa [hf] using h
    have he := normalize_sound x (factors_nonzero hx) _ f hf
    simp only [Form.real, hz, value, List.map_nil, List.sum_nil, zero_div, eval_sub] at he
    linarith

end Certificate
end KKM.Kerr
