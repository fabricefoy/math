import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import HullSpectralAlgebra

/-!
Rational curvature and first curvature derivative for the Gibbons–Hawking
potential 1 + (x₁² - x₃²)/2 + x₁ x₂ x₃, in the radial gauge at the origin.
The Christoffel symbols vanish there. The coordinate curvature formula and
the identification of these arrays with the smooth metric are used in the paper.
-/

open scoped BigOperators

namespace KKM.GibbonsHawkingJet

/-- Spatial Levi-Civita symbol, extended by zero on the time index. -/
def epsilon (i j k : Fin 4) : ℚ :=
  if (i, j, k) = (1, 2, 3) ∨ (i, j, k) = (2, 3, 1) ∨ (i, j, k) = (3, 1, 2) then 1
  else if (i, j, k) = (1, 3, 2) ∨ (i, j, k) = (3, 2, 1) ∨ (i, j, k) = (2, 1, 3) then -1
  else 0

/-- The Hessian and third derivative of the displayed potential at the origin. -/
def hess (i j : Fin 4) : ℚ :=
  if i = j then (![0, 1, 0, -1] : Fin 4 → ℚ) i else 0

def third (i j k : Fin 4) : ℚ :=
  if i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then 1 else 0

/-- The trace of the potential Hessian and its linear part vanish. -/
theorem potential_traces :
    (∑ i, hess i i) = 0 ∧ ∀ k, (∑ i, third i i k) = 0 := by decide +kernel

/-- Derivatives of the one-form in radial gauge. The factors 1/3 and 1/4
come from contracting the degree-one and degree-two parts of ⋆dV with the
radial vector field. -/
def gaugeSecond (i j k : Fin 4) : ℚ :=
  (∑ l, (epsilon j i l * hess l k + epsilon k i l * hess l j)) / 3

def gaugeThird (i j k m : Fin 4) : ℚ :=
  (∑ l, (epsilon j i l * third l k m + epsilon k i l * third l j m +
    epsilon m i l * third l j k)) / 4

/-- Metric derivatives through order three. At this order the spatial
block is V times the identity, the mixed block is the radial gauge
one-form, and the time-time entry is V⁻¹. -/
def metricDerivative (i j : Fin 4) (scalar : ℚ) (gauge : Fin 4 → ℚ) : ℚ :=
  if i = 0 then if j = 0 then -scalar else gauge j
  else if j = 0 then gauge i else if i = j then scalar else 0

def metricSecond (i j k l : Fin 4) : ℚ :=
  metricDerivative i j (hess k l) (fun u => gaugeSecond u k l)

def metricThird (i j k l m : Fin 4) : ℚ :=
  metricDerivative i j (third k l m) (fun u => gaugeThird u k l m)

/-- Convention: the entry (a,b,c,d) is ⟨R(eₐ,e_b)e_d,e_c⟩. -/
def curvatureFrom (jet : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℚ)
    (a b c d : Fin 4) : ℚ :=
  (jet b c a d - jet a c b d - jet b d a c + jet a d b c) / 2

def curvature := curvatureFrom metricSecond

def curvatureDerivative (m : Fin 4) :=
  curvatureFrom (fun i j k l => metricThird i j k l m)

theorem curvature_mixed_sign : curvature 0 1 2 3 = 1 / 2 := by decide +kernel

/-- Components in the normalized bases
(e⁰∧eⁱ ± eʲ∧eᵏ)/√2 for (i,j,k) cyclic. -/
def weylBlock (tensor : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℚ)
    (s t : ℚ) (i j : Fin 3) : ℚ :=
  let left : Fin 3 → Fin 4 := ![2, 3, 1]
  let right : Fin 3 → Fin 4 := ![3, 1, 2]
  (tensor 0 i.succ 0 j.succ + t * tensor 0 i.succ (left j) (right j) +
   s * tensor (left i) (right i) 0 j.succ +
   s * t * tensor (left i) (right i) (left j) (right j)) / 2

/-- All four blocks of the curvature operator, including its chirality. -/
theorem curvature_blocks : ∀ i j,
    weylBlock curvature 1 1 i j = hess i.succ j.succ ∧
    weylBlock curvature 1 (-1) i j = 0 ∧
    weylBlock curvature (-1) 1 i j = 0 ∧
    weylBlock curvature (-1) (-1) i j = 0 := by decide +kernel

/-- All four directional derivatives of both Weyl blocks and the mixed block. -/
theorem derivative_blocks : ∀ m i j,
    weylBlock (curvatureDerivative m) 1 1 i j = third m i.succ j.succ ∧
    weylBlock (curvatureDerivative m) 1 (-1) i j = 0 ∧
    weylBlock (curvatureDerivative m) (-1) 1 i j = 0 ∧
    weylBlock (curvatureDerivative m) (-1) (-1) i j = 0 := by decide +kernel

/-- The apex direction is cyclic for the base Jacobi operator. A common nonzero
factor in its coordinates, such as the unit normalization, preserves the test. -/
theorem base_cyclic {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun i j : Fin 3 => c *
      (![1 / 2, 0, -1 / 2] : Fin 3 → ℝ) i ^ (j : ℕ)).det ≠ 0 := by
  apply KKM.HullSpectralAlgebra.cyclic_det_ne_zero
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h ⊢
  · exact fun _ => hc

/-- The three directions Jᵢν for a normal ν = (0,x,y,z), with the sign
convention ⟨Jᵢν,U⟩ = √2 ωᵢ(ν,U). -/
def admissibleDirection (i : Fin 3) (x y z : ℝ) : Fin 4 → ℝ :=
  (![![-x, 0, -z, y], ![-y, z, 0, -x], ![-z, -y, x, 0]] :
    Fin 3 → Fin 4 → ℝ) i

/-- A column of the directional derivative of the self-dual block, using
the coefficients identified by `derivative_blocks`. -/
def derivativeColumn (U : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ m, U m * (third m j.succ i.succ : ℝ)

def transverseDerivativeSq (U : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, if j = i then 0 else (derivativeColumn U i j) ^ 2

theorem transverseDerivativeSq_admissible (x y z : ℝ) (i : Fin 3) :
    transverseDerivativeSq (admissibleDirection i x y z) i =
      x ^ 2 + y ^ 2 + z ^ 2 - (![x, y, z] : Fin 3 → ℝ) i ^ 2 := by
  fin_cases i <;>
    simp [transverseDerivativeSq, derivativeColumn, admissibleDirection, third,
      Fin.sum_univ_succ, Fin.succ] <;> ring

/-- On the three admissible lines, the derivative contribution to the
squared Jacobi residual is one quarter of one minus the squared corresponding
coordinate of the unit normal. This scalar bound handles all three lines. -/
theorem admissible_derivative_margin {x y z : ℝ}
    (hsum : x + y + z = 0) (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∀ i : Fin 3, (1 : ℝ) / 12 ≤ (1 - (![x, y, z] : Fin 3 → ℝ) i ^ 2) / 4 := by
  intro i
  fin_cases i
  · change (1 : ℝ) / 12 ≤ (1 - x ^ 2) / 4
    have h : x ^ 2 = (y + z) ^ 2 := by rw [show x = -(y + z) by linarith]; ring
    nlinarith [sq_nonneg (y - z)]
  · change (1 : ℝ) / 12 ≤ (1 - y ^ 2) / 4
    have h : y ^ 2 = (x + z) ^ 2 := by rw [show y = -(x + z) by linarith]; ring
    nlinarith [sq_nonneg (x - z)]
  · change (1 : ℝ) / 12 ≤ (1 - z ^ 2) / 4
    have h : z ^ 2 = (x + y) ^ 2 := by rw [show z = -(x + y) by linarith]; ring
    nlinarith [sq_nonneg (x - y)]

theorem transverseDerivativeSq_margin {x y z : ℝ}
    (hsum : x + y + z = 0) (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1) (i : Fin 3) :
    (1 : ℝ) / 12 ≤ transverseDerivativeSq (admissibleDirection i x y z) i / 4 := by
  rw [transverseDerivativeSq_admissible, hunit]
  exact admissible_derivative_margin hsum hunit i

end KKM.GibbonsHawkingJet

#print axioms KKM.GibbonsHawkingJet.potential_traces
#print axioms KKM.GibbonsHawkingJet.curvature_mixed_sign
#print axioms KKM.GibbonsHawkingJet.curvature_blocks
#print axioms KKM.GibbonsHawkingJet.derivative_blocks
#print axioms KKM.GibbonsHawkingJet.base_cyclic
#print axioms KKM.GibbonsHawkingJet.admissible_derivative_margin
#print axioms KKM.GibbonsHawkingJet.transverseDerivativeSq_margin
