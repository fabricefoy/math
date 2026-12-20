import ChenTeoPolynomial

/-! Soundness of integer Bernstein subdivision on the closed cube. -/

open scoped BigOperators

namespace ChenTeo
namespace Bernstein

open BernsteinMidpoint

private abbrev Multi := Fin 3 → ℕ
private abbrev Tensor := Multi → ℝ
abbrev Cube := {x : Fin 3 → ℝ | ∀ a, x a ∈ Set.Icc 0 1}

private def InGrid (d : Fin 3 → ℕ) (v : Multi) : Prop := ∀ a, v a ≤ d a

private theorem grid_update {d : Fin 3 → ℕ} {v : Multi} (hv : InGrid d v)
    (a : Fin 3) {k : ℕ} (hk : k ≤ d a) : InGrid d (Function.update v a k) := by
  intro b
  by_cases h : b = a
  · subst b
    simpa using hk
  · simpa [Function.update_of_ne h] using hv b

private noncomputable def slice (d : Fin 3 → ℕ) (a : Fin 3) (t : ℝ) (f : Tensor) : Tensor :=
  fun v => casteljau (d a) t (fun k => f (Function.update v a k)) 0

private theorem slice_congr {d : Fin 3 → ℕ} (a : Fin 3) (t : ℝ) (f g : Tensor)
    (h : ∀ v, InGrid d v → f v = g v) (v : Multi) (hv : InGrid d v) :
    slice d a t f v = slice d a t g v := by
  apply casteljau_congr
  intro k _ hk
  exact h _ (grid_update hv a (by simpa using hk))

private theorem slice_pos {d : Fin 3 → ℕ} (a : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (f : Tensor) (h : ∀ v, InGrid d v → 0 < f v) (v : Multi) (hv : InGrid d v) :
    0 < slice d a t f v := by
  apply casteljau_pos _ _ ht
  intro k _ hk
  exact h _ (grid_update hv a (by simpa using hk))

private theorem slice_scale (d : Fin 3 → ℕ) (a : Fin 3) (t r : ℝ) (f : Tensor) :
    slice d a t (fun v => r * f v) = fun v => r * slice d a t f v := by
  funext v
  simp only [slice, eval_casteljau, Nat.zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem slice_scale_at (d : Fin 3 → ℕ) (a : Fin 3) (t r : ℝ) (f : Tensor)
    (v : Multi) :
    r * slice d a t f v = slice d a t (fun w => r * f w) v :=
  (congrFun (slice_scale d a t r f) v).symm

private theorem update_commute (v : Multi) {a b : Fin 3} (hab : a ≠ b) (i j : ℕ) :
    Function.update (Function.update v a i) b j =
      Function.update (Function.update v b j) a i := by
  funext k
  by_cases ha : k = a
  · subst k
    simp [hab]
  by_cases hb : k = b
  · subst k
    simp [Ne.symm hab]
  · simp [Function.update_of_ne ha, Function.update_of_ne hb]

private theorem slice_comm (d : Fin 3 → ℕ) (a b : Fin 3) (hab : a ≠ b) (s t : ℝ) (f : Tensor) :
    slice d a s (slice d b t f) = slice d b t (slice d a s f) := by
  funext v
  simp only [slice, eval_casteljau, Nat.zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [update_commute v hab]
  ring

private theorem range_sum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n hn => simp [List.range_succ, Finset.sum_range_succ, hn]

private noncomputable def tensor (p : Bernstein) : Tensor := fun v => (p.coefficientsAt v : ℝ)

private theorem value_tensor (p : Bernstein) (x : Fin 3 → ℝ) :
    p.value x = slice p.degree 0 (x 0) (slice p.degree 1 (x 1) (slice p.degree 2 (x 2) p.tensor))
      (fun _ => 0) := by
  unfold Bernstein.value
  simp only [range_sum, slice, eval_casteljau, Nat.zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp [tensor, coefficientsAt, BernsteinMidpoint.basis, Bernstein.basisValue,
    degree, Function.update_of_ne, Matrix.cons_val_two]
  ring

private theorem gridOf_indices (p : Bernstein) (v : Multi) (hv : InGrid p.degree v) :
    (p.gridOf v hv).indices = v := by
  funext a
  fin_cases a
  · rfl
  · rfl
  · rfl

@[simp] private theorem child_degree (p : Bernstein) (a : Fin 3) (right : Bool) :
    (p.child a right).degree = p.degree := rfl

private theorem child_tensor (p : Bernstein) (a : Fin 3) (r : Bool) (v : Multi)
    (hv : InGrid p.degree v) :
    (p.child a r).tensor v = 2 ^ p.degree a *
      (if r then BernsteinMidpoint.right (p.degree a)
        (fun i => p.tensor (Function.update v a i)) (v a)
       else BernsteinMidpoint.left (fun i => p.tensor (Function.update v a i)) (v a)) := by
  have hc := p.entry_generate (childCoefficient p a r) (p.gridOf v hv)
  change (p.child a r).coefficientsAt v = _ at hc
  simp only [childCoefficient, gridOf_indices] at hc
  simp only [tensor, hc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, cast_addRow]
  cases r
  · simp only [Bool.false_eq_true, if_false, left]
    rw [show (2 : ℝ)^p.degree a = 2^(v a) * 2^(p.degree a-v a) by
      rw [← pow_add, Nat.add_sub_of_le (hv a)]]
    ring
  · simp only [if_true, right]
    rw [show (2 : ℝ)^p.degree a =
        2^(p.degree a-v a) * 2^(p.degree a-(p.degree a-v a)) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.sub_le _ _)]]
    ring

private theorem same_update (v : Multi) (a : Fin 3) (k l : ℕ) :
    Function.update (Function.update v a k) a l = Function.update v a l := by
  ext b
  by_cases hb : b = a
  · subst b; simp
  · simp [Function.update_of_ne hb]

noncomputable def halfPoint (x : Fin 3 → ℝ) (a : Fin 3) (r : Bool) : Fin 3 → ℝ :=
  Function.update x a (if r then (1 + x a)/2 else x a/2)

private theorem slice_child (p : Bernstein) (a : Fin 3) (r : Bool) (x : Fin 3 → ℝ)
    (v : Multi) (hv : InGrid p.degree v) :
    slice p.degree a (x a) (p.child a r).tensor v =
      2 ^ p.degree a * slice p.degree a (halfPoint x a r a) p.tensor v := by
  let f : ℕ → ℝ := fun i => p.tensor (Function.update v a i)
  let g := if r then BernsteinMidpoint.right (p.degree a) f else BernsteinMidpoint.left f
  have h₁ : slice p.degree a (x a) (p.child a r).tensor v =
      casteljau (p.degree a) (x a) (fun k => 2 ^ p.degree a * g k) 0 := by
    apply casteljau_congr
    intro k _ hk
    rw [child_tensor _ _ _ _ (grid_update hv a (by simpa using hk))]
    cases r <;> simp [Function.update_self, same_update, g, f]
  rw [h₁]
  have h₂ :
      casteljau (p.degree a) (x a) (fun k => 2 ^ p.degree a * g k) 0 =
        2 ^ p.degree a * casteljau (p.degree a) (x a) g 0 := by
    simp only [eval_casteljau, Finset.mul_sum, Nat.zero_add]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h₂]
  cases r
  · simp [g, value_left, halfPoint, slice, f]
  · simp [g, value_right, halfPoint, slice, f]

private noncomputable def ordered (d : Fin 3 → ℕ) (x : Fin 3 → ℝ) (a b c : Fin 3)
    (f : Tensor) (v : Multi) : ℝ :=
  slice d a (x a) (slice d b (x b) (slice d c (x c) f)) v

/-- Put the selected coordinate in the innermost slice. -/
private theorem order_for_axis (d : Fin 3 → ℕ) (x : Fin 3 → ℝ) (a : Fin 3) (f : Tensor)
    (v : Multi) :
    ordered d x 0 1 2 f v =
      ordered d x (![1,0,0] a) (![2,2,1] a) a f v := by
  fin_cases a
  · change slice d 0 (x 0) (slice d 1 (x 1) (slice d 2 (x 2) f)) v =
      slice d 1 (x 1) (slice d 2 (x 2) (slice d 0 (x 0) f)) v
    rw [slice_comm d 0 1 (by decide), slice_comm d 0 2 (by decide)]
  · change slice d 0 (x 0) (slice d 1 (x 1) (slice d 2 (x 2) f)) v =
      slice d 0 (x 0) (slice d 2 (x 2) (slice d 1 (x 1) f)) v
    rw [slice_comm d 1 2 (by decide)]
  · rfl

/-- The child evaluates to a positive power of two times the parent
evaluated on the corresponding half-cube. This identity holds on all of ℝ³. -/
theorem value_child (p : Bernstein) (a : Fin 3) (r : Bool) (x : Fin 3 → ℝ) :
    (p.child a r).value x = 2 ^ p.degree a * p.value (halfPoint x a r) := by
  let b : Fin 3 := ![1,0,0] a
  let c : Fin 3 := ![2,2,1] a
  have hb : b ≠ a := by fin_cases a <;> decide
  have hc : c ≠ a := by fin_cases a <;> decide
  let y := halfPoint x a r
  have hyv (j : Fin 3) (hj : j ≠ a) : y j = x j := by simp [y, halfPoint, Function.update_of_ne hj]
  have hv : InGrid p.degree (fun _ => 0) := fun _ => Nat.zero_le _
  rw [value_tensor, value_tensor, child_degree]
  change ordered p.degree x 0 1 2 (p.child a r).tensor (fun _ => 0) =
    2 ^ p.degree a * ordered p.degree y 0 1 2 p.tensor (fun _ => 0)
  rw [order_for_axis _ x a, order_for_axis _ y a]
  change slice p.degree b (x b) (slice p.degree c (x c) (slice p.degree a (x a) (p.child a r).tensor))
      (fun _ => 0) =
    2 ^ p.degree a * slice p.degree b (y b) (slice p.degree c (y c) (slice p.degree a (y a) p.tensor))
      (fun _ => 0)
  rw [hyv b hb, hyv c hc]
  simp only [slice_scale_at]
  apply slice_congr _ _ _ _ _ _ hv
  intro v hv
  apply slice_congr _ _ _ _ _ _ hv
  intro w hw
  rw [slice_scale]
  exact slice_child p a r x w hw

private theorem tensor_has_sign (p : Bernstein) (hs : p.coefficients.size = p.gridSize)
    (sign : ℝ) (h : ∀ (i : ℕ) (hi : i < p.coefficients.size),
      0 < sign * (p.coefficients[i] : ℝ)) (v : Multi)
    (hv : InGrid p.degree v) : 0 < sign * p.tensor v := by
  let g := p.gridOf v hv
  have hi : (p.flat g).val < p.coefficients.size := by
    rw [hs]
    exact (p.flat g).isLt
  have he := h _ hi
  have hv' : (p.flat g).val =
      (v 0 * (p.degrees.2.1 + 1) + v 1) * (p.degrees.2.2 + 1) + v 2 := p.flat_val g
  rw [tensor, coefficientsAt, entry, ← hv', getElem?_pos p.coefficients _ hi, Option.getD_some]
  exact he

private theorem value_pos_of_tensor_pos (p : Bernstein) (x : Cube) (sign : ℝ)
    (h : ∀ v, InGrid p.degree v → 0 < sign * p.tensor v) : 0 < sign * p.value x.val := by
  rw [value_tensor]
  simp only [slice_scale_at]
  apply slice_pos _ (x.property 0)
  · intro v hv
    apply slice_pos _ (x.property 1)
    · intro w hw
      exact slice_pos _ (x.property 2) _ h w hw
    · exact hv
  · exact fun _ => Nat.zero_le _

theorem oneSign_sound (p : Bernstein) (h : p.oneSign = true) (x : Cube) :
    p.value x.val ≠ 0 := by
  simp only [oneSign, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨hs, hp | hn⟩
  · have ht (i : ℕ) (hi : i < p.coefficients.size) :
        0 < (1 : ℝ) * (p.coefficients[i] : ℝ) := by
      have hci : (0 : ℤ) < p.coefficients[i] :=
        of_decide_eq_true ((Array.all_eq_true.mp hp) i hi)
      simpa using (show (0 : ℝ) < (p.coefficients[i] : ℝ) by exact_mod_cast hci)
    have hval := value_pos_of_tensor_pos p x 1 (tensor_has_sign p hs 1 ht)
    simpa using (ne_of_gt hval)
  · have ht (i : ℕ) (hi : i < p.coefficients.size) :
        0 < (-1 : ℝ) * (p.coefficients[i] : ℝ) := by
      have hci : p.coefficients[i] < (0 : ℤ) :=
        of_decide_eq_true ((Array.all_eq_true.mp hn) i hi)
      simpa using (neg_pos.mpr (show (p.coefficients[i] : ℝ) < 0 by exact_mod_cast hci))
    have hval := value_pos_of_tensor_pos p x (-1) (tensor_has_sign p hs (-1) ht)
    intro hz
    simp [hz] at hval

/-- Rescale the point in the chosen closed half back to the full cube. -/
private noncomputable def pullHalf (x : Fin 3 → ℝ) (a : Fin 3) (r : Bool) : Fin 3 → ℝ :=
  Function.update x a (if r then 2*x a - 1 else 2*x a)

private theorem halfPoint_pullHalf (x : Fin 3 → ℝ) (a : Fin 3) (r : Bool) :
    halfPoint (pullHalf x a r) a r = x := by
  funext b
  by_cases h : b = a
  · subst b
    cases r <;> simp [halfPoint, pullHalf]
  · simp [halfPoint, pullHalf, Function.update_of_ne h]

private theorem pullHalf_mem (x : Cube) (a : Fin 3) (r : Bool)
    (h : if r then (1/2 : ℝ) ≤ x.val a else x.val a ≤ 1/2) :
    ∀ b, pullHalf x.val a r b ∈ Set.Icc 0 1 := by
  intro b
  by_cases hb : b = a
  · subst b
    have hx := x.property a
    rcases hx with ⟨hx0, hx1⟩
    cases r <;> simp [pullHalf] at h ⊢ <;> constructor <;> linarith
  · simpa [pullHalf, Function.update_of_ne hb] using x.property b

private theorem leaf_sound (polys : Array Bernstein) (h : polys.any oneSign = true) (x : Cube) :
    ∃ p ∈ polys, p.value x.val ≠ 0 := by
  obtain ⟨i, hi, hs⟩ := Array.any_eq_true.mp h
  exact ⟨polys[i], Array.getElem_mem hi, oneSign_sound _ hs x⟩

/-- A successful checker certifies a nonzero input polynomial at every
point of the closed unit cube. The polynomial may depend on the point. -/
theorem verify_sound (fuel axis : ℕ) (polys : Array Bernstein)
    (h : verify fuel axis polys = true) (x : Cube) : ∃ p ∈ polys, p.value x.val ≠ 0 := by
  induction fuel generalizing axis polys x with
  | zero =>
    apply leaf_sound polys _ x
    simpa [verify] using h
  | succ n ih =>
    by_cases hleaf : polys.any oneSign = true
    · exact leaf_sound polys hleaf x
    have hs : verify n (axis+1) (polys.map fun p => p.child (axisOf axis) false) = true ∧
        verify n (axis+1) (polys.map fun p => p.child (axisOf axis) true) = true := by
      simpa [verify, hleaf, split, Array.map_map, Function.comp_def] using h
    let a := axisOf axis
    let r := if (1/2 : ℝ) < x.val a then true else false
    have hr : if r then (1/2 : ℝ) ≤ x.val a else x.val a ≤ 1/2 := by
      by_cases hc : (1/2 : ℝ) < x.val a
      · simpa only [r, hc, if_true] using hc.le
      · simpa only [r, hc, if_false, Bool.false_eq_true] using le_of_not_gt hc
    let y : Cube := ⟨pullHalf x.val a r, pullHalf_mem x a r hr⟩
    have hc : verify n (axis+1) (polys.map fun p => p.child a r) = true := by
      cases hr' : r
      · simpa [hr', a] using hs.1
      · simpa [hr', a] using hs.2
    obtain ⟨q, hq, hqv⟩ := ih _ _ hc y
    obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp hq
    refine ⟨p, hp, fun hz => hqv ?_⟩
    rw [value_child]
    change 2 ^ p.degree a * p.value (halfPoint (pullHalf x.val a r) a r) = 0
    rw [halfPoint_pullHalf, hz, mul_zero]

-- Degree zero in the first coordinate and a stride-three middle-axis split.
private def middle : Bernstein := ⟨(0,1,2), #[0,0,0,1,1,1]⟩
private def middleComplement : Bernstein := ⟨(0,1,2), #[1,1,1,0,0,0]⟩

example : verify 0 1 #[middle, middleComplement] = false ∧
    verify 1 1 #[middle, middleComplement] = true := by native_decide

example : verify 0 0 #[⟨(0,0,0), #[]⟩] = false := by native_decide

end Bernstein
end ChenTeo
