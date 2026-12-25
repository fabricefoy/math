import InterpolationCompatibleFitting

open scoped BigOperators

namespace InterpolationGcdFitting

def ShiftBound (f : ℤ → ℝ) (s : ℤ) (ε : ℝ) : Prop :=
  ∀ k, |f (k+s)-f k| ≤ ε

theorem shift_add {f : ℤ → ℝ} {s t : ℤ} {ε η : ℝ}
    (hs : ShiftBound f s ε) (ht : ShiftBound f t η) :
    ShiftBound f (s+t) (ε+η) := by
  intro k
  rw [← add_assoc, show f (k+s+t)-f k = (f (k+s+t)-f (k+s))+(f (k+s)-f k) by ring]
  exact (abs_add_le _ _).trans (by simpa [add_comm] using add_le_add (ht (k+s)) (hs k))

theorem shift_neg {f : ℤ → ℝ} {s : ℤ} {ε : ℝ}
    (hs : ShiftBound f s ε) : ShiftBound f (-s) ε := by
  intro k
  have h := hs (k-s)
  rw [sub_add_cancel, abs_sub_comm] at h
  simpa only [sub_eq_add_neg] using h

theorem shift_integer_multiple {f : ℤ → ℝ} {s : ℤ} {ε : ℝ}
    (hs : ShiftBound f s ε) (c : ℤ) : ShiftBound f (c*s) ((c.natAbs : ℝ)*ε) := by
  cases c with
  | ofNat m =>
    exact InterpolationFixedMesh.shift_multiple_bound f s ε hs m
  | negSucc m =>
    have h : (Int.negSucc m)*s = -(((m+1 : ℕ) : ℤ)*s) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [h]
    exact shift_neg (InterpolationFixedMesh.shift_multiple_bound f s ε hs (m+1))

/-- Bézout combines the individual smoothing bounds into a bound on the
shift by the greatest common divisor. -/
theorem shift_gcd {f : ℤ → ℝ} (s t : ℕ) {ε η : ℝ}
    (hs : ShiftBound f s ε) (ht : ShiftBound f t η) :
    ShiftBound f (Nat.gcd s t)
      (((Nat.gcdA s t).natAbs : ℝ)*ε + ((Nat.gcdB s t).natAbs : ℝ)*η) := by
  rw [Nat.gcd_eq_gcd_ab, mul_comm (s : ℤ), mul_comm (t : ℤ)]
  exact shift_add (shift_integer_multiple hs _) (shift_integer_multiple ht _)

theorem nesting_loss {I : Type*} (cuts : Finset I) (J S : ℕ)
    (size : ℕ → I → ℕ) (charge : ℕ → I → ℕ)
    (hchange : ∀ j i, charge j i + size j i ≤ size (j+1) i)
    (hcap : ∀ i, size J i ≤ S) :
    (∑ j ∈ Finset.range J, ∑ i ∈ cuts, charge j i) ≤ cuts.card*S := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ cuts, S := by
      apply Finset.sum_le_sum
      intro i _
      have hb : ∀ n, (∑ j ∈ Finset.range n, charge j i) + size 0 i ≤ size n i := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          have h := hchange n i
          omega
      exact (by have h := hb J; have hs := hcap i; omega)
    _ = _ := by simp

theorem residue_label_bound (D g : ℕ) (hD : 0 < g) (hg : g ≤ 2*D) (k : ℤ) :
    (k % (g : ℤ)).toNat < 2*D := by
  have h₁ := Int.emod_nonneg k (show (g : ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos k (show (0 : ℤ) < g by omega)
  omega

/-- Two consecutive saturated windows force a repeat at their outer sites. -/
theorem saturated_window_repeat {m : ℕ} (hm : 0 < m) (f : ℤ → Fin m) (k : ℤ)
    (hleft : Function.Injective (fun i : Fin m => f (k+(i.val : ℤ))))
    (hright : Function.Injective (fun i : Fin m => f (k+1+(i.val : ℤ)))) :
    f (k+(m : ℤ)) = f k := by
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hleft (f (k+(m : ℤ)))
  change f (k+(i.val : ℤ)) = _ at hi
  by_cases h : i.val = 0
  · simpa [h] using hi.symm
  · let a : Fin m := ⟨i.val-1, by have h' := i.isLt; omega⟩
    let b : Fin m := ⟨m-1, by omega⟩
    have ha : k+1+(a.val : ℤ) = k+(i.val : ℤ) := by dsimp [a]; omega
    have hb : k+1+(b.val : ℤ) = k+(m : ℤ) := by dsimp [b]; omega
    have he : a = b := hright (by
      change f (k+1+(a.val : ℤ)) = f (k+1+(b.val : ℤ))
      rw [ha,hb,hi])
    have he' := congrArg Fin.val he
    have hil := i.isLt
    dsimp [a,b] at he'
    omega

/-- In a saturated successor window two same-label endpoints can only be
separated by the full 2D span. -/
theorem saturated_stencil {f : ℤ → ℕ} {D l r k : ℤ}
    (hl : 1 ≤ l ∧ l ≤ D) (hr : 1 ≤ r ∧ r ≤ D)
    (hcolour : f (k-l) = f (k+r))
    (hdist : ∀ x y, x < y → y-x < 2*D → f x ≠ f y) :
    l = D ∧ r = D := by
  have hs : ¬ (k+r)-(k-l) < 2*D := fun h => hdist _ _ (by omega) h hcolour
  omega

theorem radius_two_residue_obstruction (leftMap : ℤ → ℤ) :
    ¬ (leftMap ((0 : ℤ) % 4) = ((0 : ℤ) - 1) % 4 ∧
       leftMap ((4 : ℤ) % 4) = ((4 : ℤ) - 2) % 4) := by
  norm_num
  omega

end InterpolationGcdFitting
