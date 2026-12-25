import InterpolationGeometricHeight

open Set InterpolationGeometricStencils InterpolationGeometricHeight

namespace InterpolationMeshReturns

/-- The three paths already reach the same column before their last left step. -/
theorem four_step_columns :
    [false,false,true,true].foldl destination 0 = 1 ∧
    [true,false,false,true].foldl destination 0 = 1 ∧
    [true,true,false,false].foldl destination 0 = 1 := by
  decide

theorem four_step_responses (c : ℤ → ℝ) :
    transversePath c [false,false,true,true] 0 = -c 0+c (-1)+c (-2) ∧
    transversePath c [true,false,false,true] 0 = 2*c (-1)-c 1 ∧
    transversePath c [true,true,false,false] 0 = c 0+2*c 1-c 3-c 2 := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [transversePath, destination, rightJump] <;> ring

theorem four_step_gaps {η : ℝ} (hη : 0 < η) (hπ : 3*η ≤ Real.pi) :
    let c := fun k : ℤ => Real.cos ((k : ℝ)*η)
    let lo := transversePath c [false,false,true,true] 0
    let mid := transversePath c [true,false,false,true] 0
    let hi := transversePath c [true,true,false,false] 0
    (1-Real.cos (2*η)) ≤ mid-lo ∧ (1-Real.cos (2*η)) ≤ hi-mid := by
  dsimp only
  obtain ⟨hl,hm,hh⟩ := four_step_responses (fun k => Real.cos ((k : ℝ)*η))
  rw [hl,hm,hh]
  norm_num [Real.cos_neg]
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi hη.le hπ (show η < 3*η by linarith)
  constructor <;> linarith

/-- If actual endpoint values coincide, their two path errors pay the predicted gap. -/
theorem coincidence_cost {x u v : ℝ} : |u-v| ≤ |x-u|+|x-v| := by
  have h := abs_sub (x-v) (x-u)
  rw [show x-v-(x-u) = u-v by ring, add_comm] at h
  exact h

theorem phase_difference_no_pair {A B x y : ℝ} (hA : A ≠ 0)
    (hxy : x < y) (hspan : y-x < Real.pi)
    (hx : A*Real.cos x+B*Real.sin x = 0) (hy : A*Real.cos y+B*Real.sin y = 0) :
    False := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hspan
  have hzero : A*Real.sin (y-x) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin y * hx - Real.sin x * hy
  exact (mul_ne_zero hA hsin.ne') hzero

/-- Three pairwise tests each exclude at most one of the four shifted phases. -/
theorem one_shift_separates (difference : Fin 3 → Fin 4 → ℝ)
    (hunique : ∀ k i j, difference k i = 0 → difference k j = 0 → i = j) :
    ∃ j, ∀ k, difference k j ≠ 0 := by
  classical
  by_contra! h
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j hij
    exact hunique (f i) i j (hf i) (by simpa only [hij] using hf j)
  have hcard := Fintype.card_le_of_injective f hi
  norm_num at hcard

theorem four_phases_separate (A B : Fin 3 → ℝ) (hA : ∀ k, A k ≠ 0)
    (θ η : ℝ) (hη : 0 < η) (hspan : 6*η < Real.pi) :
    ∃ j : Fin 4, ∀ k, A k*Real.cos (θ+2*(j.val : ℝ)*η) +
      B k*Real.sin (θ+2*(j.val : ℝ)*η) ≠ 0 := by
  let phase (j : Fin 4) := θ+2*(j.val : ℝ)*η
  apply one_shift_separates (fun k j => A k*Real.cos (phase j)+B k*Real.sin (phase j))
  have ordered (i j : Fin 4) (hij : i.val < j.val) : phase i < phase j ∧
      phase j-phase i < Real.pi := by
    have hi : 0 ≤ (i.val : ℝ) := by positivity
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    dsimp [phase]
    constructor
    · nlinarith only [mul_pos (sub_pos.mpr hlt) hη]
    · nlinarith only [hspan,mul_nonneg (show 0 ≤ 3-(j.val : ℝ)+(i.val : ℝ) by linarith) hη.le]
  intro k i j hi hj
  rcases lt_trichotomy i.val j.val with hl | he | hg
  · exact (phase_difference_no_pair (hA k) (ordered i j hl).1 (ordered i j hl).2 hi hj).elim
  · exact Fin.ext he
  · exact (phase_difference_no_pair (hA k) (ordered j i hg).1 (ordered j i hg).2 hj hi).elim

/-- Mixed cubic terms from composing the four projected hyperbolic steps. -/
theorem cubic_middle_difference (c : ℝ) :
    let B := (1+4*c^2)/2
    let left := -(0*(-5/2)+(-2)*(-4*B)+(-2+4*c)*(-B)+(-2+2*c)*(-5/2))
    let right := -(0*(-5/2)+2*(-B)+(2-2*c)*(-5/2)+(-2*c)*(-4*B))
    left-right = (c-1)*(16+24*c^2) := by
  dsimp
  ring

theorem four_parents_use_all_pairs (pair : Fin 4 → Fin 2 × Fin 2)
    (h : Function.Injective pair) : Function.Surjective pair := by
  exact ((Fintype.bijective_iff_injective_and_card pair).2 ⟨h, by simp⟩).2

/-- The rectangular chord pairing requires a near equality of opposite sums. -/
theorem rectangle_error {x₀₀ x₀₁ x₁₀ x₁₁ a₀ a₁ b₀ b₁ ε : ℝ}
    (h₀₀ : |x₀₀-(a₀+b₀)| ≤ ε) (h₀₁ : |x₀₁-(a₀+b₁)| ≤ ε)
    (h₁₀ : |x₁₀-(a₁+b₀)| ≤ ε) (h₁₁ : |x₁₁-(a₁+b₁)| ≤ ε) :
    |x₀₀+x₁₁-x₀₁-x₁₀| ≤ 4*ε := by
  obtain ⟨a,b⟩ := abs_le.mp h₀₀
  obtain ⟨c,d⟩ := abs_le.mp h₀₁
  obtain ⟨e,f⟩ := abs_le.mp h₁₀
  obtain ⟨g,h⟩ := abs_le.mp h₁₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ordered_parent_pairings {p q r s gap : ℝ} (hpq : p ≤ q) (hqr : q ≤ r)
    (hg : gap ≤ p+s-q-r) :
    gap ≤ |p+q-r-s| ∧ gap ≤ |p+r-q-s| ∧ gap ≤ |p+s-q-r| := by
  have h₁ : -(p+q-r-s) ≤ |p+q-r-s| := neg_le_abs _
  have h₂ : -(p+r-q-s) ≤ |p+r-q-s| := neg_le_abs _
  exact ⟨by linarith,by linarith,hg.trans (le_abs_self _)⟩

theorem zero_column_parent {k : ℤ} {b : Bool} (h : destination k b = 0) :
    k = 1 ∧ b = false := by
  cases b
  · exact ⟨by simpa only [destination, Bool.false_eq_true, if_false, sub_eq_zero] using h, rfl⟩
  · have hp := parity_advance k true
    rw [h] at hp
    simp [advance] at hp

/-- Extending a chord beyond its point in column one hits column three. -/
theorem extension_hits_column_three (x : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn x (Icc 1 4)) (h₁ : x 1 = T) (h₄ : |x 4-4*T| ≤ T/2) :
    ∃ s ∈ Icc (1 : ℝ) 4, 1 < s ∧ x s = 3*T := by
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) hc
    (show 3*T ∈ Icc (x 1) (x 4) from
      ⟨by linarith, by linarith [(abs_le.mp h₄).1]⟩)
  have hh : 1 < s := lt_of_le_of_ne hs.1 (by
    intro h
    rw [← h, h₁] at he
    linarith)
  exact ⟨s,hs,hh,he⟩

/-- A geometric prefix in the smaller disk can use the original collar
splits with the radius enlarged to three halves. -/
theorem prefix_live_margin {ax d R height : ℝ} (hax : 0 < ax) (hd : d ≤ (2*R/3)^2)
    (hR : 0 < R) (hlo : (7/8)*ax*R^2 ≤ height) (hhi : height ≤ (9/8)*ax*R^2) :
    0 < height ∧ height ≤ ax*((3*R/2)^2-d) := by
  constructor
  · have hp : 0 < (7/8 : ℝ)*ax*R^2 := by positivity
    linarith
  · have h := mul_le_mul_of_nonneg_left hd hax.le
    have hp := mul_nonneg hax.le (sq_nonneg R)
    nlinarith only [hhi,h,hp]

def alternating : ℕ → List Bool
  | 0 => []
  | n+1 => true :: false :: alternating n

theorem alternating_returns (n : ℕ) : (alternating n).foldl destination 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [alternating, destination, rightJump] using ih

theorem fixed_slope_residual_lower {dx dy σ : ℝ} (hσ : 0 ≤ σ)
    (h : |dy| ≤ σ/2*|dx|) : σ/2*|dx| ≤ |dy-σ*dx| := by
  have htriangle := abs_sub (dy-σ*dx) dy
  rw [show dy-σ*dx-dy = -(σ*dx) by ring, abs_neg, abs_mul, abs_of_nonneg hσ] at htriangle
  linarith only [htriangle,h]

end InterpolationMeshReturns
