import InterpolationMeshCommutator

open scoped BigOperators

namespace InterpolationStationaryMesh

/-- Choose the positive jump to the left of zero and the negative jump otherwise. -/
theorem step_into_band (h : ℕ) {k l r : ℤ}
    (hl : 1 ≤ l ∧ l ≤ 2) (hr : 1 ≤ r ∧ r ≤ 2)
    (hk : -(h : ℤ) - 3 ≤ k ∧ k ≤ (h : ℤ) + 2) :
    let next := if k < 0 then k+r else k-l;
    -(h : ℤ) - 2 ≤ next ∧ next ≤ (h : ℤ) + 1 := by
  dsimp only
  split <;> omega

theorem iterate_into_strip {V : Type*} (x : V → ℤ) (step : V → V)
    (hstep : ∀ v (h : ℕ), (-(h : ℤ) - 3 ≤ x v ∧ x v ≤ (h : ℤ) + 2) →
      -(h : ℤ) - 2 ≤ x (step v) ∧ x (step v) ≤ (h : ℤ) + 1)
    (h : ℕ) (v : V) (hv : -(h : ℤ) - 2 ≤ x v ∧ x v ≤ (h : ℤ) + 1) :
    -2 ≤ x (step^[h] v) ∧ x (step^[h] v) ≤ 1 := by
  induction h generalizing v with
  | zero => simpa using hv
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    apply hstep
    push_cast at hv
    omega

theorem iterate_ordinate_change {V : Type*} (y : V → ℝ) (step : V → V) (B : ℝ)
    (hstep : ∀ v, |y (step v) - y v| ≤ B) (h : ℕ) (v : V) :
    |y (step^[h] v) - y v| ≤ h*B := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    calc
      _ ≤ |y (step^[h] (step v)) - y (step v)| + |y (step v) - y v| := abs_sub_le _ _ _
      _ ≤ h*B+B := add_le_add (ih (step v)) (hstep v)
      _ = (↑(h+1) : ℝ)*B := by push_cast; ring

theorem iterate_cut {V : Type*} (cut : V → ℕ) (step : V → V)
    (hstep : ∀ v, cut (step v) = cut v+1) (h : ℕ) (v : V) :
    cut (step^[h] v) = cut v+h := by
  induction h generalizing v with
  | zero => simp
  | succ h ih => rw [Function.iterate_succ_apply, ih, hstep]; omega

theorem three_in_strip (x : Fin 9 → ℤ) (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 1) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i = x j ∧ x i = x k := by
  classical
  let columns : Finset ℤ := {-2, -1, 0, 1}
  have hc : columns.card = 4 := by decide
  have hm (i : Fin 9) (_ : i ∈ Finset.univ) : x i ∈ columns := by
    have hi := hx i
    simp [columns]
    omega
  by_contra! hn
  have hcap (a : ℤ) (_ : a ∈ columns) :
      (Finset.univ.filter (fun i : Fin 9 => x i = a)).card ≤ 2 := by
    by_contra! ha
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
    exact hn i j k hij hik hjk (hi.trans hj.symm) (hi.trans hk.symm)
  have h := Finset.card_le_mul_card_image_of_maps_to hm 2 hcap
  norm_num [hc] at h

theorem separate_after_perturbation {x y x' y' E : ℝ}
    (hx : |x'-x| ≤ E) (hy : |y'-y| ≤ E) (h : 2*E < |x-y|) :
    x' ≠ y' := by
  intro heq
  have hxy : |x-y| ≤ |x-x'|+|x'-y| := abs_sub_le _ _ _
  rw [abs_sub_comm x x', heq] at hxy
  rw [heq] at hx
  linarith

/-- The exact terminal collision with the cut and all three ordinates recorded. -/
theorem three_returns {V : Type*} (x : V → ℤ) (y : V → ℝ) (cut : V → ℕ)
    (step : V → V) (B : ℝ) (h n : ℕ) (v : Fin 9 → V)
    (hband : ∀ a (m : ℕ), (-(m : ℤ) - 3 ≤ x a ∧ x a ≤ (m : ℤ) + 2) →
      -(m : ℤ) - 2 ≤ x (step a) ∧ x (step a) ≤ (m : ℤ) + 1)
    (hy : ∀ a, |y (step a) - y a| ≤ B)
    (ht : ∀ a, cut (step a) = cut a+1)
    (hx : ∀ i, -(h : ℤ) - 2 ≤ x (v i) ∧ x (v i) ≤ (h : ℤ) + 1)
    (hv : ∀ i, cut (v i) = n)
    (hsep : ∀ i j, i ≠ j → 2*(h*B) < |y (v i) - y (v j)|) :
    ∃ a b c, cut a = n+h ∧ cut b = n+h ∧ cut c = n+h ∧
      x a = x b ∧ x a = x c ∧ y a ≠ y b ∧ y a ≠ y c ∧ y b ≠ y c := by
  let w (i : Fin 9) := step^[h] (v i)
  obtain ⟨i, j, k, hij, hik, hjk, hxj, hxk⟩ :=
    three_in_strip (x ∘ w) (fun i => iterate_into_strip x step hband h (v i) (hx i))
  have hcut (r : Fin 9) : cut (w r) = n+h := by
    simp only [w, iterate_cut cut step ht, hv]
  have hdiff (r t : Fin 9) (hrt : r ≠ t) : y (w r) ≠ y (w t) :=
    separate_after_perturbation (iterate_ordinate_change y step B hy h (v r))
      (iterate_ordinate_change y step B hy h (v t)) (hsep r t hrt)
  exact ⟨w i, w j, w k, hcut i, hcut j, hcut k, hxj, hxk,
    hdiff i j hij, hdiff i k hik, hdiff j k hjk⟩

/-- A cut with nine separated histories forces a triple at one exact later column. -/
theorem three_mesh_returns {V : Type*} (x : V → ℤ) (y : V → ℝ) (cut : V → ℕ)
    (left right : V → V) (B : ℝ) (h n : ℕ) (v : Fin 9 → V)
    (hl : ∀ a, 1 ≤ x a-x (left a) ∧ x a-x (left a) ≤ 2)
    (hr : ∀ a, 1 ≤ x (right a)-x a ∧ x (right a)-x a ≤ 2)
    (hy : ∀ a, |y (left a)-y a| ≤ B ∧ |y (right a)-y a| ≤ B)
    (ht : ∀ a, cut (left a) = cut a+1 ∧ cut (right a) = cut a+1)
    (hx : ∀ i, -(h : ℤ) - 2 ≤ x (v i) ∧ x (v i) ≤ (h : ℤ) + 1)
    (hv : ∀ i, cut (v i) = n)
    (hsep : ∀ i j, i ≠ j → 2*(h*B) < |y (v i) - y (v j)|) :
    ∃ a b c, cut a = n+h ∧ cut b = n+h ∧ cut c = n+h ∧
      x a = x b ∧ x a = x c ∧ y a ≠ y b ∧ y a ≠ y c ∧ y b ≠ y c := by
  let step (a : V) := if x a < 0 then right a else left a
  apply three_returns x y cut step B h n v _ _ _ hx hv hsep
  · intro a m hm
    have hb := step_into_band m (hl a) (hr a) hm
    dsimp only at hb
    by_cases ha : x a < 0 <;> simp [step, ha] at hb ⊢ <;> omega
  · intro a
    by_cases ha : x a < 0
    · simpa [step, ha] using (hy a).2
    · simpa [step, ha] using (hy a).1
  · intro a
    by_cases ha : x a < 0
    · simpa [step, ha] using (ht a).2
    · simpa [step, ha] using (ht a).1

/-- Directional second moment of a centered binary chord. -/
theorem chord_variance (l r a b slope : ℝ) (h : l+r ≠ 0) :
    (r/(l+r)) * (-l*(a+b*slope))^2 + (l/(l+r)) * (r*(a+b*slope))^2 =
      l*r*(a+b*slope)^2 := by
  field_simp
  ring

theorem covariance_residual (a b c : ℝ) (ha : a ≠ 0) :
    c-2*(b/a)*b+(b/a)^2*a = (a*c-b^2)/a := by
  field_simp
  ring

end InterpolationStationaryMesh
