import InterpolationFiniteWindow

open scoped BigOperators

namespace InterpolationMeshWidth

open InterpolationStationaryMesh

/-- Four adjacent integer columns cannot store 4q+1 distinct arrivals
with at most q arrivals in any one column. -/
theorem crowded_strip (q : ℕ) (x : Fin (4*q+1) → ℤ)
    (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 1) :
    ∃ k : ℤ, -2 ≤ k ∧ k ≤ 1 ∧ q < (Finset.univ.filter fun i => x i = k).card := by
  classical
  let cols : Finset ℤ := {-2, -1, 0, 1}
  have hc : cols.card = 4 := by decide
  have hm (i : Fin (4*q+1)) (_ : i ∈ Finset.univ) : x i ∈ cols := by
    have hi := hx i
    simp [cols]
    omega
  by_contra! hn
  have hcap (k : ℤ) (hk : k ∈ cols) : (Finset.univ.filter fun i => x i = k).card ≤ q := by
    have hb : -2 ≤ k ∧ k ≤ 1 := by
      simp [cols] at hk
      omega
    exact hn k hb.1 hb.2
  have h := Finset.card_le_mul_card_image_of_maps_to hm q hcap
  simp only [Finset.card_univ, Fintype.card_fin, hc] at h
  omega

/-- Continuing for a common number of cuts forces q+1 distinct ordinates
over one exact column, even when the stencils differ between histories. -/
theorem mesh_returns (q : ℕ) {V : Type*} (x : V → ℤ) (y : V → ℝ) (cut : V → ℕ)
    (left right : V → V) (B gap : ℝ) (hgap : 0 ≤ gap) (h n : ℕ) (v : Fin (4*q+1) → V)
    (hl : ∀ a, 1 ≤ x a-x (left a) ∧ x a-x (left a) ≤ 2)
    (hr : ∀ a, 1 ≤ x (right a)-x a ∧ x (right a)-x a ≤ 2)
    (hy : ∀ a, |y (left a)-y a| ≤ B ∧ |y (right a)-y a| ≤ B)
    (ht : ∀ a, cut (left a) = cut a+1 ∧ cut (right a) = cut a+1)
    (hx : ∀ i, -(h : ℤ)-2 ≤ x (v i) ∧ x (v i) ≤ (h : ℤ)+1)
    (hv : ∀ i, cut (v i) = n)
    (hsep : ∀ i j, i ≠ j → 2*(h*B)+gap < |y (v i)-y (v j)|) :
    ∃ (k : ℤ) (ys : Finset ℝ), -2 ≤ k ∧ k ≤ 1 ∧ q < ys.card ∧
      (∀ z ∈ ys, ∃ a, cut a = n+h ∧ x a = k ∧ y a = z) ∧
      (∀ z ∈ ys, ∀ z' ∈ ys, z ≠ z' → gap < |z-z'|) := by
  classical
  let step (a : V) := if x a < 0 then right a else left a
  let w (i : Fin (4*q+1)) := step^[h] (v i)
  have hband (a : V) (m : ℕ) (hm : -(m : ℤ)-3 ≤ x a ∧ x a ≤ (m : ℤ)+2) :
      -(m : ℤ)-2 ≤ x (step a) ∧ x (step a) ≤ (m : ℤ)+1 := by
    have hb := step_into_band m (hl a) (hr a) hm
    dsimp only at hb
    by_cases ha : x a < 0 <;> simp [step, ha] at hb ⊢ <;> omega
  have hmove (a : V) : |y (step a)-y a| ≤ B := by
    by_cases ha : x a < 0
    · simpa [step, ha] using (hy a).2
    · simpa [step, ha] using (hy a).1
  have hnext (a : V) : cut (step a) = cut a+1 := by
    by_cases ha : x a < 0
    · simpa [step, ha] using (ht a).2
    · simpa [step, ha] using (ht a).1
  obtain ⟨k, hkL, hkR, hk⟩ := crowded_strip q (x ∘ w)
    (fun i => iterate_into_strip x step hband h (v i) (hx i))
  let ids := Finset.univ.filter (fun i => x (w i) = k)
  have hfinal (i j : Fin (4*q+1)) (hne : i ≠ j) : gap < |y (w i)-y (w j)| := by
    have hi : |y (w i)-y (v i)| ≤ h*B := iterate_ordinate_change y step B hmove h (v i)
    have hj : |y (w j)-y (v j)| ≤ h*B := iterate_ordinate_change y step B hmove h (v j)
    have h₁ := abs_sub_le (y (v i)) (y (w i)) (y (v j))
    have h₂ := abs_sub_le (y (w i)) (y (w j)) (y (v j))
    rw [abs_sub_comm (y (v i)) (y (w i))] at h₁
    linarith [hsep i j hne]
  have hinj : Function.Injective (y ∘ w) := by
    intro i j hij
    by_contra hne
    have hfin := hfinal i j hne
    change y (w i) = y (w j) at hij
    rw [hij, sub_self, abs_zero] at hfin
    exact (not_lt_of_ge hgap) hfin
  refine ⟨k, ids.image (y ∘ w), hkL, hkR, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hk
  · intro z hz
    obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hz
    refine ⟨w i, ?_, (Finset.mem_filter.mp hi).2, hiz⟩
    simp only [w, iterate_cut cut step hnext, hv]
  · intro z hz z' hz' hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz'
    exact hfinal i j fun heq => hne (congrArg (y ∘ w) heq)

/-- An occupation square bound converts marked mass into a count of
cut-column pairs. The input set indexes pairs, not histories. -/
theorem marked_pairs_bound {I : Type*} (s : Finset I) (p : I → ℝ) (U : ℝ)
    (h : ∑ i ∈ s, (p i)^2 ≤ U) :
    (∑ i ∈ s, p i)^2 ≤ (s.card : ℝ)*U := by
  have hc : (∑ i ∈ s, (1 : ℝ)) = s.card := by simp
  calc
    _ ≤ (∑ i ∈ s, (1 : ℝ)) * (∑ i ∈ s, (p i)^2) := by
      simpa using
        (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) p)
    _ ≤ _ := by rw [hc]; gcongr


/-- Two independent active steps from the same column separate in opposite
directions with two disjoint events of probability at least one ninth. -/
theorem paired_step_collision (p t ll rr lr rl : ℝ)
    (hp : 1/3 ≤ p) (hp' : p ≤ 2/3) (ht : 1/3 ≤ t) (ht' : t ≤ 2/3)
    (hll : 0 ≤ ll) (hrr : 0 ≤ rr) (hlr : 2 ≤ lr) (hrl : 2 ≤ rl) :
    (4/9 : ℝ) ≤ (1-p)*(1-t)*ll + p*t*rr + (1-p)*t*lr + p*(1-t)*rl := by
  have h₁ : (1/9 : ℝ) ≤ (1-p)*t := by
    calc
      (1/9 : ℝ) = (1/3)*(1/3) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) ht (by norm_num) (by linarith)
  have h₂ : (1/9 : ℝ) ≤ p*(1-t) := by
    calc
      (1/9 : ℝ) = (1/3)*(1/3) := by norm_num
      _ ≤ _ := mul_le_mul hp (by linarith) (by norm_num) (by linarith)
  have h₃ := mul_le_mul h₁ hlr (by norm_num) (by linarith : 0 ≤ (1-p)*t)
  have h₄ := mul_le_mul h₂ hrl (by norm_num) (by linarith : 0 ≤ p*(1-t))
  have h₅ : 0 ≤ (1-p)*(1-t)*ll := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hll
  have h₆ : 0 ≤ p*t*rr := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hrr
  linarith

theorem occupation_square_telescope (p P : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, (4/9 : ℝ)*p j ≤ P (j+1)-P j) :
    (4/9 : ℝ)*(∑ j ∈ Finset.range n, p j) ≤ P n-P 0 := by
  rw [Finset.mul_sum, ← Finset.sum_range_sub P n]
  exact Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)

end InterpolationMeshWidth
