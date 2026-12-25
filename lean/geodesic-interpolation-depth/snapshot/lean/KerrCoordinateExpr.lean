import CoordinateRicci

/-! Rational expressions and their checked coordinate derivatives.
This small language keeps the Kerr matrix and its differentiated formulas exact. -/

open Filter
open scoped Topology

namespace KKM.Kerr

open CoordinateMetricJet

abbrev I := Fin 4
abbrev X := Coords I

inductive Expr where
  | num (q : ℚ)
  | coord (i : I)
  | plus (a b : Expr)
  | times (a b : Expr)
  | recip (a : Expr)

namespace Expr

instance : OfNat Expr n := ⟨.num n⟩

def add : Expr → Expr → Expr
  | .num a, .num b => .num (a + b)
  | a, b => .plus a b

def mul : Expr → Expr → Expr
  | .num a, .num b => .num (a * b)
  | .num a, b => if a = 0 then 0 else .times (.num a) b
  | a, .num b => if b = 0 then 0 else .times a (.num b)
  | a, b => .times a b

instance : Add Expr := ⟨add⟩
instance : Mul Expr := ⟨mul⟩
instance : Neg Expr := ⟨fun a => .num (-1) * a⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Inv Expr := ⟨.recip⟩
instance : Div Expr := ⟨fun a b => a * b⁻¹⟩

def eval {K : Type*} [DivisionRing K] (x : I → K) : Expr → K
  | .num q => (q : K)
  | .coord i => x i
  | .plus a b => eval x a + eval x b
  | .times a b => eval x a * eval x b
  | .recip a => (eval x a)⁻¹

@[simp] theorem eval_num (x : I → K) [DivisionRing K] (q : ℚ) :
    eval x (.num q) = (q : K) := rfl

@[simp] theorem eval_nat (x : I → K) [DivisionRing K] (n : ℕ) :
    eval x (OfNat.ofNat n : Expr) = (n : K) := by simp [OfNat.ofNat]

@[simp] theorem eval_zero (x : I → K) [DivisionRing K] : eval x (0 : Expr) = 0 :=
  Rat.cast_zero

@[simp] theorem eval_one (x : I → K) [DivisionRing K] : eval x (1 : Expr) = 1 :=
  Rat.cast_one

@[simp] theorem eval_add (x : I → K) [DivisionRing K] [CharZero K] (a b : Expr) :
    eval x (a + b) = eval x a + eval x b := by
  change eval x (add a b) = _
  cases a <;> cases b <;> simp [add, eval]

@[simp] theorem eval_mul (x : I → K) [DivisionRing K] [CharZero K] (a b : Expr) :
    eval x (a * b) = eval x a * eval x b := by
  change eval x (mul a b) = _
  cases a <;> cases b <;> simp [mul, eval] <;>
    (split <;> simp_all [eval])

@[simp] theorem eval_neg (x : I → K) [DivisionRing K] [CharZero K] (a : Expr) :
    eval x (-a) = -eval x a := by
  change eval x (.num (-1) * a) = _
  simp

@[simp] theorem eval_sub (x : I → K) [DivisionRing K] [CharZero K] (a b : Expr) :
    eval x (a - b) = eval x a - eval x b := by
  change eval x (a + -b) = _
  simp [sub_eq_add_neg]

@[simp] theorem eval_inv (x : I → K) [DivisionRing K] (a : Expr) :
    eval x a⁻¹ = (eval x a)⁻¹ := rfl

def definedAt (x : X) : Expr → Prop
  | .num _ | .coord _ => True
  | .plus a b | .times a b => definedAt x a ∧ definedAt x b
  | .recip a => definedAt x a ∧ eval x a ≠ 0

@[simp] theorem definedAt_num (x : X) (q : ℚ) : definedAt x (.num q) := trivial
@[simp] theorem definedAt_nat (x : X) (n : ℕ) : definedAt x (OfNat.ofNat n : Expr) := trivial
@[simp] theorem definedAt_coord (x : X) (i : I) : definedAt x (.coord i) := trivial

theorem definedAt_add {x : X} {a b : Expr} (ha : definedAt x a) (hb : definedAt x b) :
    definedAt x (a + b) := by
  cases a <;> cases b <;> simp_all [HAdd.hAdd, Add.add, add, definedAt]

theorem definedAt_mul {x : X} {a b : Expr} (ha : definedAt x a) (hb : definedAt x b) :
    definedAt x (a * b) := by
  cases a <;> cases b <;> simp_all [HMul.hMul, Mul.mul, mul, definedAt] <;>
    split <;> simp_all [definedAt]

theorem definedAt_neg {x : X} {a : Expr} (ha : definedAt x a) : definedAt x (-a) :=
  definedAt_mul trivial ha

theorem definedAt_sub {x : X} {a b : Expr} (ha : definedAt x a) (hb : definedAt x b) :
    definedAt x (a - b) := definedAt_add ha (definedAt_neg hb)

theorem definedAt_inv {x : X} {a : Expr} (ha : definedAt x a) (h : eval x a ≠ 0) :
    definedAt x a⁻¹ := ⟨ha, h⟩

theorem definedAt_div {x : X} {a b : Expr} (ha : definedAt x a) (hb : definedAt x b)
    (h : eval x b ≠ 0) : definedAt x (a / b) := definedAt_mul ha (definedAt_inv hb h)

theorem smooth {x : X} {e : Expr} (he : definedAt x e) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y => eval y e) x := by
  induction e with
  | num q => exact contDiffAt_const
  | coord i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).contDiff.contDiffAt
  | plus a b ha hb => exact (ha he.1).add (hb he.2)
  | times a b ha hb => exact (ha he.1).mul (hb he.2)
  | recip a ha => exact (ha he.1).inv he.2

theorem definedNear {x : X} {e : Expr} (he : definedAt x e) :
    ∀ᶠ y in 𝓝 x, definedAt y e := by
  induction e with
  | num _ | coord _ => exact Eventually.of_forall fun _ => trivial
  | plus _ _ ha hb | times _ _ ha hb => exact (ha he.1).and (hb he.2)
  | recip a ha =>
    have hc : ContinuousAt (fun y : X => eval y a) x :=
      (smooth (n := 0) he.1).continuousAt
    exact (ha he.1).and (hc.eventually_ne he.2)

def diff (i : I) : Expr → Expr
  | .num _ => 0
  | .coord j => if i = j then 1 else 0
  | .plus a b => diff i a + diff i b
  | .times a b => diff i a * b + a * diff i b
  | .recip a => -(diff i a) * a⁻¹ * a⁻¹

theorem definedAt_partial {x : X} {e : Expr} (he : definedAt x e) (i : I) :
    definedAt x (diff i e) := by
  induction e with
  | num _ => trivial
  | coord j => by_cases h : i = j <;> simp [diff, h, definedAt, OfNat.ofNat]
  | plus a b ha hb => exact definedAt_add (ha he.1) (hb he.2)
  | times a b ha hb =>
    exact definedAt_add (definedAt_mul (ha he.1) he.2) (definedAt_mul he.1 (hb he.2))
  | recip a ha =>
    have h := definedAt_inv he.1 he.2
    exact definedAt_mul (definedAt_mul (definedAt_neg (ha he.1)) h) h

theorem D_eval {x : X} {e : Expr} (he : definedAt x e) (i : I) :
    D i (fun y => eval y e) x = eval x (diff i e) := by
  induction e with
  | num q =>
    change D i (fun _ : X => (q : ℝ)) x = _
    simp [D_const, diff]
  | coord j =>
    change D i (fun y : X => y j) x = _
    let l : X →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change fderiv ℝ (⇑l) x (axis i) = _
    rw [l.fderiv]
    by_cases h : i = j <;> simp [l, axis, Pi.single_apply, diff, h, Ne.symm]
  | plus a b ha hb =>
    change D i (fun y => eval y a + eval y b) x = _
    rw [D_add i ((smooth (n := 1) he.1).differentiableAt le_rfl)
      ((smooth (n := 1) he.2).differentiableAt le_rfl), ha he.1, hb he.2]
    exact (eval_add x _ _).symm
  | times a b ha hb =>
    change D i (fun y => eval y a * eval y b) x = _
    rw [D_mul i ((smooth (n := 1) he.1).differentiableAt le_rfl)
      ((smooth (n := 1) he.2).differentiableAt le_rfl), ha he.1, hb he.2]
    simp [diff]
  | recip a ha =>
    change D i (fun y => (eval y a)⁻¹) x = _
    have hp := (smooth (n := 1) he.1).differentiableAt le_rfl
    have hnear : (fun y : X => eval y a * (eval y a)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (hp.continuousAt.eventually_ne he.2).mono fun _ h => mul_inv_cancel₀ h
    have hh := (D_congr i hnear).self_of_nhds
    rw [D_mul i hp (hp.inv he.2), D_const, ha he.1] at hh
    simp only [diff, eval_mul, eval_neg, eval_inv]
    field_simp [he.2] at hh ⊢
    linarith only [hh]

def sum (f : I → Expr) : Expr := f 0 + f 1 + f 2 + f 3

@[simp] theorem eval_sum (x : I → K) [DivisionRing K] [CharZero K] (f : I → Expr) :
    eval x (sum f) = ∑ i, eval x (f i) := by
  simp [sum, Fin.sum_univ_four, add_assoc]

theorem definedAt_sum {x : X} {f : I → Expr} (h : ∀ i, definedAt x (f i)) :
    definedAt x (sum f) :=
  definedAt_add (definedAt_add (definedAt_add (h 0) (h 1)) (h 2)) (h 3)

@[simp] theorem eval_real_rat (x : I → ℚ) (e : Expr) :
    eval (fun i => (x i : ℝ)) e = ((eval x e : ℚ) : ℝ) := by
  induction e <;> simp_all [eval, Rat.cast_inv]

end Expr
end KKM.Kerr
