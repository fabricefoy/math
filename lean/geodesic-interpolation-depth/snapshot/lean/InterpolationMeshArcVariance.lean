import InterpolationMeshReturns

open scoped BigOperators

namespace InterpolationMeshArcVariance

/-- Radius-two moves preserve the separation of the two launched residues. -/
theorem disjoint_live_columns (j : ℤ) {k l : ℤ}
    (hk : k % 4 = (-1+2*j) % 4) (hl : l % 4 = (1+2*j) % 4) : k ≠ l := by
  omega

theorem radius_two_residue (k j : ℤ) (hk : k % 4 = j % 4) (right : Bool) :
    (if right then k+2 else k-2) % 4 = (j+2) % 4 := by
  cases right <;> simp <;> omega

theorem split_fraction_product {t : ℝ} (hl : 1/4 ≤ t) (hr : t ≤ 3/4) :
    (3/16 : ℝ) ≤ t*(1-t) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

/-- At least one of the two arc slopes is distance one from any entrance slope. -/
theorem one_arc_far (σ : ℝ) : 1 ≤ |1-σ| ∨ 1 ≤ |-1-σ| := by
  rcases le_total σ 0 with h | h
  · left
    exact (show (1 : ℝ) ≤ 1-σ by linarith).trans (le_abs_self _)
  · right
    exact (show (1 : ℝ) ≤ -(-1-σ) by linarith).trans (neg_le_abs _)

theorem remote_arc_energy {T t s a σ : ℝ}
    (hl : 1/4 ≤ t) (hr : t ≤ 3/4) (hgap : 1 ≤ |a-σ|) (hclose : |s-a| ≤ 1/4) :
    (27/16 : ℝ)*T^2 ≤ t*(1-t)*((4*T)*(s-σ))^2 := by
  have hs : (3/4 : ℝ) ≤ |s-σ| := by
    have h := abs_add_le (a-s) (s-σ)
    rw [show a-s+(s-σ) = a-σ by ring, abs_sub_comm a s] at h
    linarith
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/4) hs 2
  rw [sq_abs] at hh
  have hscale : 9*T^2 ≤ ((4*T)*(s-σ))^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg T)]
  have h := mul_le_mul (split_fraction_product hl hr) hscale
    (show 0 ≤ 9*T^2 by positivity) (mul_nonneg (by linarith) (by linarith) : 0 ≤ t*(1-t))
  linarith only [h]

theorem split_lane_energy {I : Type*} (s : Finset I) (w t secant : I → ℝ)
    {T a σ n : ℝ} (hn : 3*n/8 ≤ ∑ i ∈ s, w i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 1/4 ≤ t i ∧ t i ≤ 3/4)
    (hgap : 1 ≤ |a-σ|) (hsec : ∀ i ∈ s, |secant i-a| ≤ 1/4) (hn₀ : 0 ≤ n) :
    n*T^2/2 ≤ ∑ i ∈ s, w i*(t i*(1-t i)*((4*T)*(secant i-σ))^2) := by
  calc
    n*T^2/2 ≤ (∑ i ∈ s, w i)*((27/16)*T^2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg T),
        mul_nonneg hn₀ (sq_nonneg T)]
    _ = ∑ i ∈ s, w i*((27/16)*T^2) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (remote_arc_energy (ht i hi).1 (ht i hi).2 hgap (hsec i hi)) (hw i hi)

theorem two_arc_stopped_mass {R T n variance p : ℝ}
    (hR : 0 < R) (hstop : R^2*p ≤ variance) (henergy : variance ≤ 16*n*T^2)
    (hcut : n*T^2 ≤ R^2/64) : p ≤ 1/4 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  nlinarith only [hstop,henergy,hcut]

/-- Away from a crossing the absolute-distance potential loses at most the
horizontal coordinate defect. -/
theorem absolute_defect_drift {x l r c t : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    |x-c| - |x-((1-t)*l+t*r)| ≤ (1-t)*|l-c|+t*|r-c| := by
  have he : x-c = (x-((1-t)*l+t*r))+((1-t)*(l-c)+t*(r-c)) := by ring
  have h := abs_add_le (x-((1-t)*l+t*r)) ((1-t)*(l-c)+t*(r-c))
  rw [← he] at h
  have hh := abs_add_le ((1-t)*(l-c)) (t*(r-c))
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg ht] at hh
  linarith only [h,hh]

theorem slope_path_total_variation (slope : ℕ → ℝ) (k : ℕ) :
    |slope k-slope 0| ≤ ∑ i ∈ Finset.range k, |slope (i+1)-slope i| := by
  rw [← Finset.sum_range_sub slope k]
  exact Finset.abs_sum_le_sum_abs _ _

/-- A single entrance slope charges every later squared error to the sum
of the intervening turns. -/
theorem slope_path_square (slope : ℕ → ℝ) {M : ℝ} (hcap : ∀ i, |slope i| ≤ M)
    {j n : ℕ} (hjn : j ≤ n) :
    (slope j-slope 0)^2 ≤ 2*M*(∑ i ∈ Finset.range n, |slope (i+1)-slope i|) := by
  have hM := (abs_nonneg _).trans (hcap 0)
  have h₀ : |slope j-slope 0| ≤ 2*M := (abs_sub _ _).trans (by linarith [hcap j,hcap 0])
  have hvar := (slope_path_total_variation slope j).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn) (fun i _ _ => abs_nonneg _))
  have hh := mul_le_mul h₀ hvar (abs_nonneg _) (show 0 ≤ 2*M by positivity)
  rwa [← sq, sq_abs] at hh

theorem one_block_turning_budget (slope loading : ℕ → ℝ) (n : ℕ) {M T : ℝ}
    (hs : ∀ i, |slope i| ≤ M) (hw : ∀ i < n, 0 ≤ loading i ∧ loading i ≤ 4*T^2) :
    (∑ j ∈ Finset.range n, loading j*(slope j-slope 0)^2) ≤
      8*M*T^2*(n : ℝ)*(∑ i ∈ Finset.range n, |slope (i+1)-slope i|) := by
  let V := ∑ i ∈ Finset.range n, |slope (i+1)-slope i|
  have hM := (abs_nonneg _).trans (hs 0)
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (4*T^2)*(2*M*V) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      exact mul_le_mul (hw j hjn).2 (slope_path_square slope hs hjn.le)
        (sq_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

theorem weighted_large_turns {I : Type*} (s : Finset I)
    (w turn : I → ℝ) (large : I → Bool) {ε M : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hcap : ∀ i ∈ s, turn i ≤ 2*M)
    (hsmall : ∀ i ∈ s, large i = false → turn i ≤ ε) :
    (∑ i ∈ s, w i*turn i) ≤
      ε*(∑ i ∈ s, w i)+2*M*(∑ i ∈ s, w i*(if large i then 1 else 0)) := by
  calc
    _ ≤ ∑ i ∈ s, w i*(ε+2*M*(if large i then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      cases hl : large i with
      | false => simpa [hl] using hsmall i hi hl
      | true => simpa [hl] using (hcap i hi).trans (le_add_of_nonneg_left hε)
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- If a large turn can only be charged at a bounded rate in any one
column, witness-scale variation forces many charged columns. -/
theorem large_turns_need_columns {V L ε n M mass C columns : ℝ}
    (hM : 0 ≤ M) (hV : L ≤ V) (hsmall : 2*ε*n ≤ L)
    (hsplit : V ≤ ε*n+2*M*mass) (hvisits : mass ≤ C*columns) :
    L ≤ 4*M*(C*columns) := by
  have h := mul_le_mul_of_nonneg_left hvisits (show 0 ≤ 2*M by positivity)
  nlinarith only [hV,hsmall,hsplit,h]

end InterpolationMeshArcVariance

namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

open InterpolationMeshArcVariance
open private blend from InterpolationGateBudget

/-- Weighted visits to a fixed crossing are paid for by terminal horizontal
radius and the absolute affine defects. -/
theorem crossing_visit_budget {A : Type} [Fintype A] [DecidableEq A]
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    (x : ℕ → A → ℝ) (cross : ℕ → A → Bool) {T B c : ℝ}
    (hterminal : ∀ i, |x 0 i-c| ≤ B)
    (hc : ∀ j i, cross j i = true → x (j+1) i = c ∧
      T ≤ |x j (step j i).left-c| ∧ T ≤ |x j (step j i).right-c|) :
    T * gateSum step n (targetWeight out) (fun j i w => w*(if cross j i then 1 else 0)) ≤
      B + gateSum step n (targetWeight out) (fun j i w => w*|scalarDefect step x j i|) := by
  let cost j i := T*(if cross j i then 1 else 0)-|scalarDefect step x j i|
  have h := scalar_replay_budget step n out (fun j i => |x j i-c|) cost B hterminal (by
    intro j i
    let t : ℝ := (step j i).fraction
    have ht := (step j i).fraction.2.1
    have h₁ := (step j i).fraction.2.2
    by_cases hflag : cross j i = true
    · obtain ⟨hx, hl, hr⟩ := hc j i hflag
      have hh := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left hr ht)
      simp only [cost, hflag, if_true, mul_one, hx, sub_self, abs_zero, add_zero, blend]
      linarith only [hh, abs_nonneg (scalarDefect step x j i)]
    · simpa [cost,hflag,scalarDefect,blend,sub_eq_add_neg,add_comm] using
        absolute_defect_drift (x := x (j+1) i) (l := x j (step j i).left)
          (r := x j (step j i).right) (c := c) ht h₁)
  have hcst (j : ℕ) (i : A) (w : ℝ) :
      w*cost j i = T*(w*(if cross j i then 1 else 0))-w*|scalarDefect step x j i| := by
    dsimp [cost]
    ring
  simp only [gateSum,hcst,Finset.sum_sub_distrib,← Finset.mul_sum] at h ⊢
  linarith only [h, abs_nonneg (x n out-c)]

end KKM.InterpolationTreeClipping.Oracle.ReplayFlow
