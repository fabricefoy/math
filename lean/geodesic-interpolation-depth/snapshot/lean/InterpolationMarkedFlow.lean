import InterpolationIntervalOverlap

namespace InterpolationMarkedFlow

/-- The transported root averages the reciprocal normalized load by gate count. -/
theorem reciprocal_moment {G : Type*} (gates : Finset G) (w : G → ℝ)
    {s W : ℝ} (hs : 0 < s) (hW : 0 < W)
    (hw : ∀ g ∈ gates, 0 < w g) :
    (∑ g ∈ gates, (w g/W) * (s*w g)⁻¹) = (gates.card : ℝ)/(s*W) := by
  calc
    _ = ∑ g ∈ gates, (s*W)⁻¹ := by
      apply Finset.sum_congr rfl
      intro g hg
      have hw' := hw g hg
      field_simp
      ring
    _ = _ := by simp [div_eq_mul_inv]

/-- The other two transported moments come from the square and mixed budgets. -/
theorem load_moments {G : Type*} (gates : Finset G) (w u : G → ℝ) (s W : ℝ) :
    (∑ g ∈ gates, (w g/W)*(s*w g)) = (s/W)*(∑ g ∈ gates, w g^2) ∧
    (∑ g ∈ gates, (w g/W)*(s*u g)) = (s/W)*(∑ g ∈ gates, w g*u g) := by
  constructor <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
    intro g _ <;> ring

/-- A positive mass below the first K incoming edges is at most the total
incoming mass divided by K. The source load is at most three times the edge
flow, by the lower bound on each nominal fraction. -/
theorem source_load_of_tail {source flow target K M : ℝ}
    (hK : 0 < K) (hsrc : source ≤ 3*flow) (hflow : K*flow ≤ target)
    (htarget : target ≤ M) : source ≤ 3*M/K := by
  apply (le_div_iff₀ hK).2
  nlinarith [mul_le_mul_of_nonneg_right hsrc hK.le]

theorem markov_large {E : Type*} (edges : Finset E) (f h : E → ℝ)
    {M : ℝ} (hM : 0 < M) (hf : ∀ e ∈ edges, 0 ≤ f e)
    (hh : ∀ e ∈ edges, 0 ≤ h e) :
    (∑ e ∈ edges, if M < h e then f e else 0) ≤ (∑ e ∈ edges, f e*h e)/M := by
  classical
  apply (le_div_iff₀ hM).2
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  split_ifs with he'
  · exact mul_le_mul_of_nonneg_left he'.le (hf e he)
  · simpa using mul_nonneg (hf e he) (hh e he)

theorem markov_small {E : Type*} (edges : Finset E) (f h : E → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ e ∈ edges, 0 ≤ f e)
    (hh : ∀ e ∈ edges, 0 < h e) :
    (∑ e ∈ edges, if h e ≤ a then f e else 0) ≤ a*(∑ e ∈ edges, f e/(h e)) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  split_ifs with he'
  · rw [← mul_div_assoc, mul_comm a (f e)]
    apply (le_div_iff₀ (hh e he)).2
    exact mul_le_mul_of_nonneg_left he' (hf e he)
  · exact mul_nonneg ha (div_nonneg (hf e he) (hh e he).le)

/-- A rank tail for incoming flow, using edge-unit probability as the weights. -/
theorem incoming_tail {E : Type*} (edges : Finset E)
    (f source target : E → ℝ) (tail : E → Prop) [DecidablePred tail]
    {K M : ℝ} (hK : 0 < K) (hM : 0 < M)
    (hf : ∀ e ∈ edges, 0 ≤ f e) (hsrc : ∀ e ∈ edges, 0 < source e)
    (htgt : ∀ e ∈ edges, 0 ≤ target e)
    (hrank : ∀ e ∈ edges, tail e → source e ≤ 3*target e/K) :
    (∑ e ∈ edges, if tail e then f e else 0) ≤
      (∑ e ∈ edges, f e*target e)/M + (3*M/K)*(∑ e ∈ edges, f e/source e) := by
  classical
  have hl := markov_large edges f target hM hf htgt
  have hs := markov_small edges f source (a := 3*M/K) (by positivity) hf hsrc
  refine le_trans ?_ (add_le_add hl hs)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  by_cases ht : tail e
  · by_cases hm : M < target e
    · rw [if_pos ht, if_pos hm]
      split_ifs <;> linarith [hf e he]
    · have hh : source e ≤ 3*M/K := (hrank e he ht).trans
        (div_le_div_of_nonneg_right (by linarith) hK.le)
      simp [ht, hm, hh]
  · rw [if_neg ht]
    split_ifs <;> linarith [hf e he]

/-- An atom of probability p contributes at most 1/(k+1) to the expected
undiscovered share after k independent samples. -/
theorem unseen_atom {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    p*(1-p)^k ≤ 1/((k : ℝ)+1) := by
  have hx : 0 ≤ 1-p := sub_nonneg.mpr hp₁
  have hx₁ : 1-p ≤ 1 := by linarith
  have hgeom : ∀ n : ℕ, (∑ j ∈ Finset.range n, p*(1-p)^j) = 1-(1-p)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hb : (∑ _ ∈ Finset.range (k+1), p*(1-p)^k) ≤
      ∑ j ∈ Finset.range (k+1), p*(1-p)^j := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx hx₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hp
  rw [hgeom] at hb
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hb
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).2
  have h := pow_nonneg hx (k+1)
  nlinarith

theorem unseen_finite {E : Type*} [DecidableEq E] (all head : Finset E) (p : E → ℝ) (k : ℕ)
    (hsub : head ⊆ all) (hp : ∀ e ∈ all, 0 ≤ p e ∧ p e ≤ 1) :
    (∑ e ∈ all, p e*(1-p e)^k) ≤
      (head.card : ℝ)/((k : ℝ)+1) + ∑ e ∈ all \ head, p e := by
  classical
  have he : (∑ e ∈ all, p e*(1-p e)^k) =
      (∑ e ∈ head, p e*(1-p e)^k) + ∑ e ∈ all \ head, p e*(1-p e)^k := by
    rw [add_comm, Finset.sum_sdiff hsub]
  rw [he]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ head, (1:ℝ)/((k : ℝ)+1) := by
        apply Finset.sum_le_sum
        intro e he
        exact unseen_atom (hp e (hsub he)).1 (hp e (hsub he)).2 k
      _ = _ := by simp [div_eq_mul_inv]
  · apply Finset.sum_le_sum
    intro e he
    obtain ⟨h₀, h₁⟩ := hp e (Finset.mem_sdiff.mp he).1
    exact mul_le_of_le_one_right h₀ (pow_le_one₀ (by linarith) (by linarith))

end InterpolationMarkedFlow
