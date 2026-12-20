import GibbonsHawkingRankAlgebra
import GibbonsHawkingRotatedAlgebra

/-! Generator-plane and branch calculations for the singular cubic C₀. -/

open scoped BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open GibbonsHawkingCubic

def singularCubic : CubicJet := ⟨1, 0, 1, 0, -1, 0, -1⟩
def singularBase : X := ![1, -2, 0, 0]
def singularApex : X := ![-2, -1, 5, -5]
def singularNormal : X := ![0, 0, 1, 1]
def singularChord : X := ![1, 1, 0, 0]
def singularTest : X := ![0, 0, -1, 1]

theorem singular_generator_data :
    coordinateDot singularBase singularBase = 5 ∧ coordinateDot singularApex singularApex = 55 ∧
    coordinateDot singularApex singularBase = 0 ∧
    bivector singularApex singularBase 0 = 5 ∧ bivector singularApex singularBase 1 = 5 ∧
    bivector singularApex singularBase 2 = 15 := by
  norm_num [bivector, coordinateDot, selfDualDirection, singularBase, singularApex,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem singular_row_rank_one (x : Fin 3 → ℝ) :
    cubicRowMap singularCubic 2 x = ![-x 2, -x 2] := by
  funext a
  fin_cases a <;>
    norm_num [cubicRowMap, singularCubic, complement, spatialThird, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem singular_rank_deficient : ¬ CubicRowRankTwo singularCubic := by
  intro h
  obtain ⟨x, hx⟩ := h 2 ![0, 1]
  rw [singular_row_rank_one] at hx
  have h₀ := congrFun hx (0 : Fin 2)
  have h₁ := congrFun hx (1 : Fin 2)
  change -x 2 = 0 at h₀
  change -x 2 = 1 at h₁
  linarith

set_option maxHeartbeats 800000 in
/-- After the first derivative, the only remaining branch admits
the normal and chord lines stated in Proposition 5. -/
theorem singular_surviving_branch (u n : X)
    (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1) (hnu : coordinateDot n u = 0)
    (hnv : coordinateDot n singularBase = 0) (hnw : coordinateDot n singularApex = 0)
    (hR : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual rotatedQuadratic.coeff) w u n = 0)
    (hD : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual (derivativeBlock singularCubic u)) w u n = 0) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ n = a • singularNormal ∧ u = b • singularChord := by
  have hev : Function.Injective rotatedEigenvalues := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [rotatedEigenvalues, Matrix.cons_val_two] at h ⊢
  obtain ⟨i, k, hk, hdir, hi⟩ := origin_chord_admissible_with_direction rotatedQuadratic singularCubic
    rotatedEigenvalues hev (fun i j => Matrix.diagonal_apply rotatedEigenvalues i j)
    u n hu hn hnu hR hD
  have hnv' : n 0 - 2 * n 1 = 0 := by
    simpa [coordinateDot, singularBase, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg, mul_comm] using hnv
  have hnw' : -2 * n 0 - n 1 + 5 * n 2 - 5 * n 3 = 0 := by
    simp only [coordinateDot, singularApex, Fin.sum_univ_four] at hnw
    change n 0 * (-2) + n 1 * (-1) + n 2 * 5 + n 3 * (-5) = 0 at hnw
    linarith
  have no (h₀ : n 0 = 0) (h₁ : n 1 = 0) (h₂ : n 2 = 0) (h₃ : n 3 = 0) : False := by
    norm_num [coordinateDot, Fin.sum_univ_four, h₀, h₁, h₂, h₃] at hn
  have hm₀ : cubicSlice singularCubic 0 = 0 := rfl
  have hm₁ : cubicSlice singularCubic 1 = spatialThird singularCubic 0 := rfl
  have hm₂ : cubicSlice singularCubic 2 = spatialThird singularCubic 1 := rfl
  have hm₃ : cubicSlice singularCubic 3 = spatialThird singularCubic 2 := rfl
  have h₀ := hi 0
  have h₁ := hi 1
  fin_cases i <;>
    simp only [derivativeBlock, Fin.sum_univ_four, hm₀, hm₁, hm₂, hm₃] at h₀ h₁ <;>
    norm_num [singularCubic, spatialThird, complement, selfDualDirection,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h₀ h₁
  · exact (no (by linarith) (by linarith) (by linarith) (by linarith)).elim
  · exact (no (by linarith) (by linarith) (by linarith) (by linarith)).elim
  · have hn₀ : n 0 = 0 := by linarith
    have hn₁ : n 1 = 0 := by linarith
    have hn₂ : n 2 = n 3 := by linarith
    have ha : n 3 ≠ 0 := fun h => no hn₀ hn₁ (hn₂.trans h) h
    have he : n = n 3 • singularNormal := by
      funext j
      fin_cases j <;> simp [singularNormal, hn₀, hn₁, hn₂, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    refine ⟨n 3, k * n 3, ha, mul_ne_zero hk ha, he, ?_⟩
    rw [hdir, ← smul_smul]
    congr 1
    funext j
    fin_cases j <;>
      simp [selfDualDirection, singularChord, hn₀, hn₁, hn₂, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.singular_surviving_branch
