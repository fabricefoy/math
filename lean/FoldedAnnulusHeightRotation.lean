import FoldedAnnulusHeightBoundary

/-! Quarter turns on the height cube boundary. -/

open Set Metric
open scoped unitInterval Topology

namespace KKM.FoldedAnnulus.HeightBoundary

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def turn (i j : ι) (v : ι → ℝ) (k : ι) : ℝ :=
  if k = j then -v (Equiv.swap i j k) else v (Equiv.swap i j k)

private theorem turn_norm (i j : ι) (v : ι → ℝ) : ‖turn i j v‖ = ‖v‖ := by
  have hn (k : ι) : ‖turn i j v k‖ = ‖v (Equiv.swap i j k)‖ := by
    by_cases h : k = j <;> simp [turn,h]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro k
    rw [hn]
    exact norm_le_pi_norm v _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (turn i j v))).mpr
    intro k
    have h := norm_le_pi_norm (turn i j v) (Equiv.swap i j k)
    rw [hn, ← Equiv.trans_apply, Equiv.swap_swap, Equiv.refl_apply] at h
    exact h

def quarterTurn (i j : ι) (y : Boundary ι) : Boundary ι :=
  ⟨turn i j y.1, mem_sphere_zero_iff_norm.mpr ((turn_norm i j _).trans (norm_boundary y))⟩

theorem quarterTurn_left {i j : ι} (hij : i ≠ j) (y : Boundary ι) :
    (quarterTurn i j y).1 i = y.1 j := by simp [quarterTurn, turn, hij]

@[simp] theorem quarterTurn_right (i j : ι) (y : Boundary ι) :
    (quarterTurn i j y).1 j = -y.1 i := by simp [quarterTurn, turn]

theorem quarterTurn_other {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (y : Boundary ι) :
    (quarterTurn i j y).1 k = y.1 k := by simp [quarterTurn, turn, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

private def lerpTurn (i j : ι) (t : I) (y : Boundary ι) : ι → ℝ :=
  (1-(t:ℝ)) • y.1 + (t:ℝ) • turn i j y.1

private theorem lerpTurn_ne_zero {i j : ι} (hij : i ≠ j) (t : I) (y : Boundary ι) :
    lerpTurn i j t y ≠ 0 := by
  intro h
  have hz (k : ι) : (1-(t:ℝ))*y.1 k + (t:ℝ)*turn i j y.1 k = 0 := congrFun h k
  have hi := hz i
  have hj := hz j
  simp [turn, hij] at hi hj
  have hn : 0 < (1-(t:ℝ))^2 + (t:ℝ)^2 := by
    nlinarith only [sq_nonneg (2*(t:ℝ)-1)]
  have h0 : y.1 i = 0 := by
    have H : ((1-(t:ℝ))^2 + (t:ℝ)^2) * y.1 i = 0 := by
      linear_combination (1-(t:ℝ))*hi - (t:ℝ)*hj
    exact (mul_eq_zero.mp H).resolve_left hn.ne'
  have h1 : y.1 j = 0 := by
    have H : ((1-(t:ℝ))^2 + (t:ℝ)^2) * y.1 j = 0 := by
      linear_combination (t:ℝ)*hi + (1-(t:ℝ))*hj
    exact (mul_eq_zero.mp H).resolve_left hn.ne'
  have hY : y.1 = 0 := by
    ext k
    by_cases hk : k = i
    · simpa [hk] using h0
    by_cases hjk : k = j
    · simpa [hjk] using h1
    have hK := hz k
    simp only [turn, if_neg hjk, Equiv.swap_apply_of_ne_of_ne hk hjk] at hK
    change y.1 k = 0
    linear_combination hK
  have hNorm := norm_boundary y
  rw [hY, norm_zero] at hNorm
  norm_num at hNorm

def quarterTurnPath {i j : ι} (hij : i ≠ j) (t : I) (y : Boundary ι) : Boundary ι :=
  ⟨‖lerpTurn i j t y‖⁻¹ • lerpTurn i j t y, by
    have hn := norm_pos_iff.mpr (lerpTurn_ne_zero hij t y)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']⟩

theorem continuous_quarterTurnPath {i j : ι} (hij : i ≠ j) :
    Continuous (fun q : I × Boundary ι => quarterTurnPath hij q.1 q.2) := by
  have hc : Continuous (fun q : I × Boundary ι => lerpTurn i j q.1 q.2) := by
    unfold lerpTurn
    apply Continuous.add
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)
    · apply (continuous_subtype_val.comp continuous_fst).smul
      apply continuous_pi
      intro k
      by_cases hk : k = j
      · simp only [turn, if_pos hk]
        exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)).neg
      · simp only [turn, if_neg hk]
        exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  exact ((hc.norm.inv₀ fun q => norm_ne_zero_iff.mpr (lerpTurn_ne_zero hij q.1 q.2)).smul hc).subtype_mk _

@[simp] theorem quarterTurnPath_zero {i j : ι} (hij : i ≠ j) (y : Boundary ι) :
    quarterTurnPath hij 0 y = y := by
  apply Subtype.ext
  change ‖lerpTurn i j 0 y‖⁻¹ • lerpTurn i j 0 y = y.1
  simp [lerpTurn, norm_boundary y]

@[simp] theorem quarterTurnPath_one {i j : ι} (hij : i ≠ j) (y : Boundary ι) :
    quarterTurnPath hij 1 y = quarterTurn i j y := by
  apply Subtype.ext
  change ‖lerpTurn i j 1 y‖⁻¹ • lerpTurn i j 1 y = turn i j y.1
  simp [lerpTurn, turn_norm, norm_boundary y]

set_option maxHeartbeats 1200000 in
/-- Rotate the negative face indexed by `i` to the positive face indexed
by `k`, through a homotopy from the identity. -/
theorem exists_rotate_bottom [Nontrivial ι] (i k : ι) :
    ∃ R : I × Boundary ι → Boundary ι, Continuous R ∧
      (∀ y, R (0,y) = y) ∧ (∀ y, (R (1,y)).1 k = -y.1 i) ∧
      (∀ y j, j ≠ i → ∃ l ≠ k, |(R (1,y)).1 l| = |y.1 j|) := by
  by_cases hik : i = k
  · subst k
    obtain ⟨j,hj⟩ := exists_ne i
    have hij := hj.symm
    let R (q : I × Boundary ι) := quarterTurnPath hij q.1 (quarterTurnPath hij q.1 q.2)
    have hcomp : Continuous (fun q : I × Boundary ι => (q.1,quarterTurnPath hij q.1 q.2)) :=
      continuous_fst.prodMk (continuous_quarterTurnPath hij)
    have hp := (continuous_quarterTurnPath hij).comp hcomp
    have hR : Continuous R := hp
    refine ⟨R, hR, by simp [R], ?_, ?_⟩
    · intro y
      simp [R, quarterTurn_left hij]
    · intro y l hl
      by_cases hlj : l = j
      · subst l
        exact ⟨j,hj,by simp [R, quarterTurn_left hij]⟩
      · exact ⟨l,hl,by simp [R, quarterTurn_other hl hlj]⟩
  · refine ⟨fun q => quarterTurnPath hik q.1 q.2, continuous_quarterTurnPath hik,
      by simp, by simp, ?_⟩
    intro y j hj
    by_cases hjk : j = k
    · subst j
      exact ⟨i,hik,by simp [quarterTurn_left hik]⟩
    · exact ⟨j,hjk,by simp [quarterTurn_other hj hjk]⟩

end

end KKM.FoldedAnnulus.HeightBoundary
