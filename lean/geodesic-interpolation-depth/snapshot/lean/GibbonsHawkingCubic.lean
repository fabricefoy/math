import GibbonsHawkingJet
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The three transverse derivative blocks of a harmonic-cubic Gibbons–Hawking
jet for the fixed triangle. The pure diagonal third derivatives are
determined by the trace equations and do not enter these blocks.
-/

namespace KKM.GibbonsHawkingCubic

open scoped BigOperators

/-- The seven mixed entries of the symmetric third derivative of the cubic. -/
structure CubicJet where
  t112 : ℝ
  t113 : ℝ
  t122 : ℝ
  t123 : ℝ
  t133 : ℝ
  t223 : ℝ
  t233 : ℝ

/-- Diagonal entries of the transverse blocks in cyclic spatial order. -/
def firstDiagonal (T : CubicJet) : Fin 3 → ℝ := ![T.t122, T.t233, T.t113]

def secondDiagonal (T : CubicJet) : Fin 3 → ℝ := ![T.t133, T.t112, T.t223]

def transverseBlock (T : CubicJet) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![firstDiagonal T i, T.t123; T.t123, secondDiagonal T i]

def branchCoordinates (i : Fin 3) (x y z : ℝ) : Fin 2 → ℝ :=
  (![![-z, y], ![-x, z], ![-y, x]] : Fin 3 → Fin 2 → ℝ) i

/-- The full symmetric spatial tensor. Its pure entries are recovered
from harmonicity by setting each trace to zero. -/
def spatialThird (T : CubicJet) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![!![-T.t122 - T.t133, T.t112, T.t113;
        T.t112, T.t122, T.t123;
        T.t113, T.t123, T.t133],
    !![T.t112, T.t122, T.t123;
        T.t122, -T.t112 - T.t233, T.t223;
        T.t123, T.t223, T.t233],
    !![T.t113, T.t123, T.t133;
        T.t123, T.t223, T.t233;
        T.t133, T.t233, -T.t113 - T.t223]]

theorem spatialThird_trace (T : CubicJet) (i : Fin 3) :
    (∑ j, spatialThird T i j j) = 0 := by
  fin_cases i <;> simp [spatialThird, Fin.sum_univ_three] <;> ring

theorem spatialThird_swap (T : CubicJet) (i j k : Fin 3) :
    spatialThird T i j k = spatialThird T j i k ∧
      spatialThird T i j k = spatialThird T i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> exact ⟨rfl, rfl⟩

/-- The two spatial indices used by the branch, in cyclic order. -/
def complement (i : Fin 3) : Fin 2 → Fin 3 :=
  ![![1, 2], ![2, 0], ![0, 1]] i

theorem transverseBlock_eq_spatialThird (T : CubicJet) (i : Fin 3) (a b : Fin 2) :
    transverseBlock T i a b = spatialThird T i (complement i a) (complement i b) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

/-- The two complementary spatial coordinates of Jᵢν, in cyclic order. -/
theorem branchCoordinates_eq (i : Fin 3) (x y z : ℝ) (a : Fin 2) :
    branchCoordinates i x y z a =
      KKM.GibbonsHawkingJet.admissibleDirection i x y z (complement i a).succ := by
  fin_cases i <;> fin_cases a <;> rfl

def transverseDerivative (T : CubicJet) (i : Fin 3) (x y z : ℝ) : Fin 2 → ℝ :=
  (transverseBlock T i).mulVec (branchCoordinates i x y z)

theorem determinant_formula (T : CubicJet) (i : Fin 3) :
    (transverseBlock T i).det = firstDiagonal T i * secondDiagonal T i - T.t123 ^ 2 := by
  rw [transverseBlock, Matrix.det_fin_two]
  simp [pow_two]

private theorem branchCoordinates_ne_zero {x y z : ℝ} (i : Fin 3)
    (hsum : x + y + z = 0) (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    branchCoordinates i x y z ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := by
    fin_cases i
    · change -z = 0 at h0
      change y = 0 at h1
      exact ⟨by linarith, h1, by linarith⟩
    · change -x = 0 at h0
      change z = 0 at h1
      exact ⟨by linarith, by linarith, h1⟩
    · change -y = 0 at h0
      change x = 0 at h1
      exact ⟨h1, by linarith, by linarith⟩
  simp [hxyz.1, hxyz.2.1, hxyz.2.2] at hnonzero

private theorem determinant_nonzero_mulVec_nonzero {a b c : ℝ} {u : Fin 2 → ℝ}
    (hd : a * c - b ^ 2 ≠ 0) (hu : u ≠ 0) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec u ≠ 0 := by
  intro h
  have h0 : a * u 0 + b * u 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h1 : b * u 0 + c * u 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  have hleft : (a * c - b ^ 2) * u 0 = c * (a * u 0 + b * u 1) -
      b * (b * u 0 + c * u 1) := by ring
  have hright : (a * c - b ^ 2) * u 1 = a * (b * u 0 + c * u 1) -
      b * (a * u 0 + b * u 1) := by ring
  rw [h0, h1, mul_zero, mul_zero, sub_self] at hleft hright
  apply hu
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp hleft).resolve_left hd
  · exact (mul_eq_zero.mp hright).resolve_left hd

private theorem determinant_zero_has_kernel {a b c : ℝ} (h : a * c - b ^ 2 = 0) :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec u = 0 := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [ha, zero_mul, zero_sub, neg_eq_zero] at h
      nlinarith
    refine ⟨![1, 0], fun hz => ?_, ?_⟩
    · have hz0 := congrFun hz 0
      change (1 : ℝ) = 0 at hz0
      exact one_ne_zero hz0
    · subst a
      subst b
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![-b, a], fun hz => ?_, ?_⟩
    · exact ha (congrFun hz 1)
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- Each projected branch uses all of the two-dimensional coordinate plane. -/
private theorem branchCoordinates_surjective (i : Fin 3) (u : Fin 2 → ℝ) :
    ∃ x y z : ℝ, x + y + z = 0 ∧ branchCoordinates i x y z = u := by
  have hu : (![u 0, u 1] : Fin 2 → ℝ) = u := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · exact ⟨u 0 - u 1, u 1, -u 0, by ring, by simpa [branchCoordinates] using hu⟩
  · exact ⟨-u 0, u 0 - u 1, u 1, by ring, by simpa [branchCoordinates] using hu⟩
  · exact ⟨u 1, -u 0, u 0 - u 1, by ring, by simpa [branchCoordinates] using hu⟩

/-- The determinant test is exact for every nonzero normal in the
plane x+y+z=0. Homogeneity gives the test on unit normals. -/
theorem determinant_ne_zero_iff (T : CubicJet) (i : Fin 3) :
    (transverseBlock T i).det ≠ 0 ↔
      ∀ x y z : ℝ, x + y + z = 0 → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        transverseDerivative T i x y z ≠ 0 := by
  rw [determinant_formula]
  constructor
  · intro hd x y z hsum hn
    exact determinant_nonzero_mulVec_nonzero hd (branchCoordinates_ne_zero i hsum hn)
  · intro h hd
    obtain ⟨u, hu, hker⟩ := determinant_zero_has_kernel hd
    obtain ⟨x, y, z, hsum, hcoords⟩ := branchCoordinates_surjective i u
    have hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
      by_contra! hz
      obtain ⟨rfl, rfl, rfl⟩ := hz
      apply hu
      rw [← hcoords]
      funext j
      fin_cases i <;> fin_cases j <;> simp [branchCoordinates]
    apply h x y z hsum hn
    simpa only [transverseDerivative, transverseBlock, hcoords] using hker

/-- The normalization from the nonzero plane to its unit circle does
not change which branch has zero transverse derivative. -/
theorem determinant_ne_zero_iff_unit (T : CubicJet) (i : Fin 3) :
    (transverseBlock T i).det ≠ 0 ↔
      ∀ x y z : ℝ, x + y + z = 0 → x ^ 2 + y ^ 2 + z ^ 2 = 1 →
        transverseDerivative T i x y z ≠ 0 := by
  rw [determinant_ne_zero_iff]
  constructor
  · intro h x y z hsum hunit
    apply h x y z hsum
    by_contra! hzero
    simp [hzero.1, hzero.2.1, hzero.2.2] at hunit
  · intro h x y z hsum hn hzero
    let s := x ^ 2 + y ^ 2 + z ^ 2
    have hs : 0 < s := by
      rcases hn with hx | hy | hz
      · have := sq_pos_of_ne_zero hx
        dsimp [s]
        positivity
      · have := sq_pos_of_ne_zero hy
        dsimp [s]
        positivity
      · have := sq_pos_of_ne_zero hz
        dsimp [s]
        positivity
    let k := (Real.sqrt s)⁻¹
    have hk : k ^ 2 * s = 1 := by
      dsimp [k]
      rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
    apply h (k * x) (k * y) (k * z)
    · rw [← mul_add, ← mul_add, hsum, mul_zero]
    · calc
        (k * x) ^ 2 + (k * y) ^ 2 + (k * z) ^ 2 = k ^ 2 * s := by dsimp [s]; ring
        _ = 1 := hk
    · have hcoords : branchCoordinates i (k * x) (k * y) (k * z) =
          k • branchCoordinates i x y z := by
        funext j
        fin_cases i <;> fin_cases j <;> simp [branchCoordinates, neg_mul, mul_neg]
      rw [transverseDerivative, hcoords, Matrix.mulVec_smul, ← transverseDerivative, hzero,
        smul_zero]

/-- Adding ε x₁ x₂ x₃ changes just the common off-diagonal entry. -/
def perturb (T : CubicJet) (ε : ℝ) : CubicJet :=
  { T with t123 := T.t123 + ε }

theorem perturb_determinant (T : CubicJet) (ε : ℝ) (i : Fin 3) :
    (transverseBlock (perturb T ε) i).det =
      firstDiagonal T i * secondDiagonal T i - (T.t123 + ε) ^ 2 := by
  rw [determinant_formula]
  rfl

/-- A set of at most six parameters contains all determinant zeros
along the mixed-monomial perturbation. -/
theorem at_most_six_exceptional (T : CubicJet) :
    ∃ s : Finset ℝ, s.card ≤ 6 ∧
      ∀ ε : ℝ, ε ∉ s → ∀ i : Fin 3, (transverseBlock (perturb T ε) i).det ≠ 0 := by
  classical
  let r (i : Fin 3) := Real.sqrt (firstDiagonal T i * secondDiagonal T i)
  let roots (i : Fin 3) : Finset ℝ := {r i - T.t123, -r i - T.t123}
  refine ⟨Finset.univ.biUnion roots, ?_, ?_⟩
  · have hcard (i : Fin 3) (_ : i ∈ Finset.univ) : (roots i).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    simpa using Finset.card_biUnion_le_card_mul Finset.univ roots 2 hcard
  · intro ε hε i hi
    rw [perturb_determinant, sub_eq_zero] at hi
    have hr : (r i) ^ 2 = (T.t123 + ε) ^ 2 := by
      dsimp [r]
      rw [Real.sq_sqrt (hi ▸ sq_nonneg _), hi]
    apply hε
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr.symm with h | h
    · have hroot : ε = r i - T.t123 := by linarith
      exact Finset.mem_insert.mpr (Or.inl hroot)
    · have hroot : ε = -r i - T.t123 := by linarith
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hroot))

/-- The cubic x₁(x₂²-x₃²)/2 + x₂(x₁²-x₃²)/2 + ε x₁x₂x₃. -/
def testCubic (ε : ℝ) : CubicJet := ⟨1, 0, 1, ε, -1, 0, -1⟩

theorem testCubic_determinants (ε : ℝ) :
    (transverseBlock (testCubic ε) 0).det = -1 - ε ^ 2 ∧
    (transverseBlock (testCubic ε) 1).det = -1 - ε ^ 2 ∧
    (transverseBlock (testCubic ε) 2).det = -ε ^ 2 := by
  simp [determinant_formula, firstDiagonal, secondDiagonal, testCubic]

theorem testCubic_nonzero {ε : ℝ} (he : ε ≠ 0) (i : Fin 3) :
    (transverseBlock (testCubic ε) i).det ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := testCubic_determinants ε
  fin_cases i
  · rw [show (transverseBlock (testCubic ε) ⟨0, by decide⟩).det = -1 - ε ^ 2 from h0]
    nlinarith [sq_nonneg ε]
  · rw [show (transverseBlock (testCubic ε) ⟨1, by decide⟩).det = -1 - ε ^ 2 from h1]
    nlinarith [sq_nonneg ε]
  · rw [show (transverseBlock (testCubic ε) ⟨2, by decide⟩).det = -ε ^ 2 from h2]
    exact neg_ne_zero.mpr (pow_ne_zero _ he)

/-- The singular control is attained by the unit normal (1,-1,0)/√2. -/
theorem testCubic_zero_unit : ∃ x y z : ℝ, x + y + z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
    transverseDerivative (testCubic 0) 2 x y z = 0 := by
  let a := (Real.sqrt 2)⁻¹
  have ha : a ^ 2 = 1 / 2 := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨a, -a, 0, by ring, by nlinarith [ha], ?_⟩
  funext i
  fin_cases i <;> simp [transverseDerivative, transverseBlock, firstDiagonal, secondDiagonal,
    branchCoordinates, testCubic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end KKM.GibbonsHawkingCubic

#print axioms KKM.GibbonsHawkingCubic.spatialThird_trace
#print axioms KKM.GibbonsHawkingCubic.transverseBlock_eq_spatialThird
#print axioms KKM.GibbonsHawkingCubic.determinant_ne_zero_iff_unit
#print axioms KKM.GibbonsHawkingCubic.at_most_six_exceptional
#print axioms KKM.GibbonsHawkingCubic.testCubic_nonzero
#print axioms KKM.GibbonsHawkingCubic.testCubic_zero_unit
