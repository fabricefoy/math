import GibbonsHawkingChordJets

/-! An exact rotated triangle for a cubic whose prescribed-plane test is singular. -/

open scoped BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CovariantJacobi ParallelJacobi ShortGeodesicChart GibbonsHawkingCubic

def rotatedBase : X := ![0, 1, 1, 1]
def rotatedApex : X := ![5, 1, 2, -3]
def rotatedCubic : CubicJet := ⟨1, 1, 0, 0, 1, 1, 1⟩
def rotatedEigenvalues : Fin 3 → ℝ := ![1, 0, -1]

private theorem eig₀ : rotatedEigenvalues 0 = 1 := rfl
private theorem eig₁ : rotatedEigenvalues 1 = 0 := rfl
private theorem eig₂ : rotatedEigenvalues 2 = -1 := rfl

def rotatedQuadratic : QuadraticPart where
  coeff := Matrix.diagonal rotatedEigenvalues
  symmetric := by
    intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [Matrix.diagonal_apply, h, Ne.symm h]
  trace_zero := by
    norm_num [Fin.sum_univ_three, Matrix.diagonal_apply, eig₀, eig₁, eig₂]

theorem rotated_plane_orthogonal : coordinateDot rotatedBase rotatedApex = 0 := by
  norm_num [coordinateDot, Fin.sum_univ_four, rotatedBase, rotatedApex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem rotated_cubic_prescribed_test_singular : (transverseBlock rotatedCubic 0).det = 0 := by
  norm_num [determinant_formula, firstDiagonal, secondDiagonal, rotatedCubic]

/-- On each branch the two differentiated constraints have zero kernel
on the normal plane of the rotated triangle. -/
theorem rotated_branch_kernel (n : X) (hv : coordinateDot n rotatedBase = 0)
    (hw : coordinateDot n rotatedApex = 0) (i : Fin 3)
    (h : ∀ a : Fin 2,
      derivativeBlock rotatedCubic (selfDualDirection n i) (complement i a) i = 0) :
    n = 0 := by
  have hm₀ : cubicSlice rotatedCubic 0 = 0 := rfl
  have hm₁ : cubicSlice rotatedCubic 1 = spatialThird rotatedCubic 0 := rfl
  have hm₂ : cubicSlice rotatedCubic 2 = spatialThird rotatedCubic 1 := rfl
  have hm₃ : cubicSlice rotatedCubic 3 = spatialThird rotatedCubic 2 := rfl
  have h₀ := h 0
  have h₁ := h 1
  rw [coordinateDot, Fin.sum_univ_four] at hv hw
  change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 1 = 0 at hv
  change n 0 * 5 + n 1 * 1 + n 2 * 2 + n 3 * (-3) = 0 at hw
  have hs : n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 ∧ n 3 = 0 := by
    fin_cases i <;>
      simp only [derivativeBlock, Fin.sum_univ_four, hm₀, hm₁, hm₂, hm₃] at h₀ h₁ <;>
      norm_num [rotatedCubic, spatialThird, selfDualDirection, complement,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h₀ h₁ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  funext k
  fin_cases k
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

theorem rotated_origin_chord_obstruction (u n : X)
    (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
    (hnu : coordinateDot n u = 0)
    (hv : coordinateDot n rotatedBase = 0) (hw : coordinateDot n rotatedApex = 0)
    (hR : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual rotatedQuadratic.coeff) w u n = 0)
    (hD : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual (derivativeBlock rotatedCubic u)) w u n = 0) :
    False := by
  have he : Function.Injective rotatedEigenvalues := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [rotatedEigenvalues] at hij ⊢
  obtain ⟨i, hi⟩ := origin_chord_admissible rotatedQuadratic rotatedCubic rotatedEigenvalues he
    (Matrix.diagonal_apply rotatedEigenvalues) u n hu hn hnu hR hD
  have hz := rotated_branch_kernel n hv hw i hi
  simp [hz, coordinateDot] at hn

private noncomputable def J : X →L[ℝ] X :=
  curvatureOperator (metricChristoffel (metric rotatedQuadratic rotatedCubic)) 0 rotatedBase

private def b (i : Fin 3) : X := selfDualDirection rotatedBase i

private theorem J_apply (u : X) :
    J u = (coordinateDot u (b 0) / 2) • b 0 - (coordinateDot u (b 2) / 2) • b 2 := by
  have h (n : X) := contract_tensor rotatedQuadratic.coeff u rotatedBase n
  simp_rw [← jacobi_origin_eq rotatedQuadratic rotatedCubic] at h
  change ∀ n : X, 2 * coordinateDot n (J u) = _ at h
  have hA (n : X) (i : Fin 3) :
      rotatedQuadratic.coeff.mulVec (bivector n rotatedBase) i =
        rotatedEigenvalues i * coordinateDot n (b i) := by
    simp [rotatedQuadratic, bivector, b, Matrix.mulVec_diagonal]
  funext k
  have haxis (z : X) : coordinateDot (axis k) z = z k := by
    simp [coordinateDot, axis, Pi.single_apply]
  have hh := h (axis k)
  rw [haxis] at hh
  simp only [hA, haxis, Fin.sum_univ_three, eig₀, eig₁, eig₂, zero_mul, one_mul, mul_zero, add_zero] at hh
  change J u k = (coordinateDot u (b 0) / 2) * b 0 k - (coordinateDot u (b 2) / 2) * b 2 k
  change 2 * J u k = coordinateDot u (b 0) * b 0 k + coordinateDot u (b 2) * (-1 * b 2 k) at hh
  nlinarith only [hh]

/-- The rotated apex is cyclic for the transverse Jacobi operator of the
actual metric at the origin. -/
theorem rotated_origin_span (S : Submodule ℝ X)
    (hv : rotatedBase ∈ S) (hw : rotatedApex ∈ S)
    (hJ : Set.MapsTo J S S) : S = ⊤ := by
  have hj := hJ hw
  have hjj := hJ hj
  have hjEq : J rotatedApex = (5 : ℝ) • b 0 - (2 : ℝ) • b 2 := by
    rw [J_apply]
    have h₀ : coordinateDot rotatedApex (b 0) = 10 := by
      norm_num [coordinateDot, Fin.sum_univ_four, rotatedApex, rotatedBase, selfDualDirection, b, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    have h₂ : coordinateDot rotatedApex (b 2) = 4 := by
      norm_num [coordinateDot, Fin.sum_univ_four, rotatedApex, rotatedBase, selfDualDirection, b, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    rw [h₀, h₂]
    norm_num
  have hjjEq : J (J rotatedApex) = (15 / 2 : ℝ) • b 0 + (3 : ℝ) • b 2 := by
    rw [J_apply, hjEq]
    have h₀ : coordinateDot ((5 : ℝ) • b 0 - (2 : ℝ) • b 2) (b 0) = 15 := by
      norm_num [coordinateDot, Fin.sum_univ_four, rotatedBase, selfDualDirection, b, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    have h₂ : coordinateDot ((5 : ℝ) • b 0 - (2 : ℝ) • b 2) (b 2) = -6 := by
      norm_num [coordinateDot, Fin.sum_univ_four, rotatedBase, selfDualDirection, b, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    rw [h₀, h₂]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb₀ : b 0 ∈ S := by
    have hm := S.smul_mem (1 / 15 : ℝ) (S.add_mem hjj (S.smul_mem (3 / 2 : ℝ) hj))
    rw [hjjEq, hjEq] at hm
    convert hm using 1
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hb₂ : b 2 ∈ S := by
    have hm := S.smul_mem (1 / 6 : ℝ) (S.sub_mem hjj (S.smul_mem (3 / 2 : ℝ) hj))
    rw [hjjEq, hjEq] at hm
    convert hm using 1
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hb₁ : b 1 ∈ S := by
    have hm := S.sub_mem (S.sub_mem (S.smul_mem (3 : ℝ) hw) (S.smul_mem (10 : ℝ) hb₀))
      (S.smul_mem (4 : ℝ) hb₂)
    convert hm using 1
    ext i
    fin_cases i <;> norm_num [rotatedBase, rotatedApex, selfDualDirection, b, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  apply top_unique
  intro u _
  have hm := S.smul_mem (1 / 3 : ℝ)
    (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (coordinateDot u rotatedBase) hv)
      (S.smul_mem (coordinateDot u (b 0)) hb₀)) (S.smul_mem (coordinateDot u (b 1)) hb₁))
      (S.smul_mem (coordinateDot u (b 2)) hb₂))
  convert hm using 1
  ext i
  fin_cases i <;>
    norm_num [coordinateDot, Fin.sum_univ_four, rotatedBase, selfDualDirection, b, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring <;> rfl

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.rotated_origin_chord_obstruction
#print axioms KKM.GibbonsHawkingFamily.rotated_origin_span
