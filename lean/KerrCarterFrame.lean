import EuclideanKerrCurvature
import KerrBranchAlgebra
import GibbonsHawkingChordJets

/-! The Carter frame in the rational Kerr chart. -/

open scoped BigOperators Matrix

namespace KKM.Kerr
open Expr CoordinateMetricJet CoordinateCurvature ShortGeodesicChart
open Matrix

/-- The four unnormalized Carter frame vectors, as columns. -/
def rawExpr (i j : I) : Expr :=
  if i = 0 ∧ j = 0 then radialBlock
  else if i = 0 ∧ j = 3 then spin * band
  else if i = 1 ∧ j = 1 then 1
  else if i = 2 ∧ j = 2 then -1
  else if i = 3 ∧ j = 0 then -spin
  else if i = 3 ∧ j = 3 then 1
  else 0

noncomputable def rawFrame (q : X) : Matrix I I ℝ := fun i j => eval q (rawExpr i j)

def rawGramExpr (i : I) : Expr :=
  if i = 0 then sigma * delta
  else if i = 1 then sigma / delta
  else if i = 2 then sigma / band
  else sigma * band

private theorem eval_div_R (x : X) (a b : Expr) :
    eval x (a / b) = eval x a / eval x b := eval_mul x a b⁻¹

private theorem sigma_eval (x : X) :
    eval x sigma = eval x radialBlock + eval x spin * eval x spin * eval x band := by
  simp [sigma]

set_option maxHeartbeats 1800000 in
/-- The Gram matrix of the actual Kerr metric in the unnormalized Carter frame. -/
theorem raw_gram {q : X} (hq : Exterior q) :
    (rawFrame q)ᵀ * metric q * rawFrame q = diagonal fun i => eval q (rawGramExpr i) := by
  have hs := hq.1.ne'
  have hd := hq.2.1.ne'
  have hx := hq.2.2.ne'
  have he := sigma_eval q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, rawFrame, rawExpr, metric, metricExpr, rawGramExpr, eval_div_R] <;>
    field_simp [hs, hd, hx] <;> (try rw [he]) <;> ring

/-- The complex-structure matrices in unnormalized Carter coordinates. -/
def rawJExpr (s : Bool) (i j : I) : Expr :=
  let ε : Expr := if s then 1 else -1
  if i = 0 ∧ j = 1 then delta⁻¹
  else if i = 1 ∧ j = 0 then -delta
  else if i = 2 ∧ j = 3 then -ε * band
  else if i = 3 ∧ j = 2 then ε / band
  else 0

noncomputable def rawJ (s : Bool) (q : X) : Matrix I I ℝ := fun i j => eval q (rawJExpr s i j)

set_option maxHeartbeats 2000000 in
theorem raw_complex {q : X} (hq : Exterior q) (s : Bool) :
    complexStructure s q * rawFrame q =
      rawFrame q * rawJ s q := by
  have hs := hq.1.ne'
  have hx := hq.2.2.ne'
  have he := sigma_eval q
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Matrix.mul_apply, Fin.sum_univ_four, complexStructure, complexExpr,
      rawFrame, rawExpr, rawJ, rawJExpr, eval_div_R] <;>
    field_simp [hs, hx] <;> (try rw [he]) <;> ring

/-- The Lee form in the unnormalized Carter frame. The minus in the third
coordinate comes from using x = cos θ. -/
def rawLeeExpr (s : Bool) (i : I) : Expr :=
  if i = 1 then (zExpr s)⁻¹
  else if i = 2 then (if s then spin else -spin) / zExpr s
  else 0

theorem raw_lee (q : X) (s : Bool) (i : I) :
    ∑ j, eval q (leeExpr s j) * rawFrame q j i = eval q (rawLeeExpr s i) := by
  cases s <;> fin_cases i <;>
    simp (disch := decide) [Fin.sum_univ_four, leeExpr, rawFrame, rawExpr, rawLeeExpr, eval_div_R, neg_div, neg_neg]

/-- The components of the stationary coordinate vector in the unnormalized frame. -/
def rawStationaryExpr (i : I) : Expr :=
  if i = 0 then sigma⁻¹
  else if i = 3 then spin / sigma
  else 0

theorem raw_stationary {q : X} (hq : Exterior q) :
    rawFrame q *ᵥ (fun i => eval q (rawStationaryExpr i)) = axis 0 := by
  have hs := hq.1.ne'
  have he := sigma_eval q
  ext i
  fin_cases i <;> simp (disch := decide) [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rawFrame,
    rawExpr, rawStationaryExpr, eval_div_R, axis, Pi.single_apply] <;>
    field_simp [hs]
  rw [he]
  ring

private theorem rawGram_pos {q : X} (hq : Exterior q) (i : I) :
    0 < eval q (rawGramExpr i) := by
  fin_cases i <;> simp (disch := decide) [rawGramExpr, eval_div_R]
  · exact mul_pos hq.1 hq.2.1
  · exact div_pos hq.1 hq.2.1
  · exact div_pos hq.1 hq.2.2
  · exact mul_pos hq.1 hq.2.2

noncomputable def rawNorm (q : X) (i : I) : ℝ := Real.sqrt (eval q (rawGramExpr i))

theorem rawNorm_pos {q : X} (hq : Exterior q) (i : I) : 0 < rawNorm q i :=
  Real.sqrt_pos.2 (rawGram_pos hq i)

private theorem rawNorm_radial {q : X} (hq : Exterior q) :
    rawNorm q 0 = eval q delta * rawNorm q 1 := by
  have h : eval q (rawGramExpr 0) = eval q delta ^ 2 * eval q (rawGramExpr 1) := by
    simp (disch := decide) [rawGramExpr, eval_div_R]
    field_simp [hq.2.1.ne']
    ring
  rw [rawNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.2.1.le, ← rawNorm]

private theorem rawNorm_angular {q : X} (hq : Exterior q) :
    rawNorm q 3 = eval q band * rawNorm q 2 := by
  have h : eval q (rawGramExpr 3) = eval q band ^ 2 * eval q (rawGramExpr 2) := by
    simp (disch := decide) [rawGramExpr, eval_div_R]
    field_simp [hq.2.2.ne']
    ring
  rw [rawNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.2.2.le, ← rawNorm]

/-- The orthonormal Carter frame, with vectors as columns in the Kerr chart. -/
noncomputable def carter (q : X) : Matrix I I ℝ :=
  rawFrame q * diagonal fun i => (rawNorm q i)⁻¹

theorem carter_gram {q : X} (hq : Exterior q) : (carter q)ᵀ * metric q * carter q = 1 := by
  let D : Matrix I I ℝ := diagonal fun i => (rawNorm q i)⁻¹
  calc
    _ = D * ((rawFrame q)ᵀ * metric q * rawFrame q) * D := by
      simp only [carter, D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = _ := by
      rw [raw_gram hq]
      simp only [D, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      have hn := rawNorm_pos hq i
      have hsq : rawNorm q i ^ 2 = eval q (rawGramExpr i) :=
        Real.sq_sqrt (rawGram_pos hq i).le
      rw [← hsq]
      field_simp [hn.ne']
      ring

def standardJ (s : Bool) : Matrix I I ℝ := fun i j =>
  let ε : ℝ := if s then 1 else -1
  if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 0 then -1
  else if i = 2 ∧ j = 3 then -ε
  else if i = 3 ∧ j = 2 then ε
  else 0

set_option maxHeartbeats 1000000 in
private theorem rawJ_rescale {q : X} (hq : Exterior q) (s : Bool) :
    rawJ s q * diagonal (fun i => (rawNorm q i)⁻¹) =
      diagonal (fun i => (rawNorm q i)⁻¹) * standardJ s := by
  have hr := rawNorm_radial hq
  have ha := rawNorm_angular hq
  have h₁ := (rawNorm_pos hq 1).ne'
  have h₂ := (rawNorm_pos hq 2).ne'
  have hD := hq.2.1.ne'
  have hS := hq.2.2.ne'
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Matrix.mul_diagonal, Matrix.diagonal_mul, rawJ, rawJExpr,
      standardJ, eval_div_R, hr, ha] <;>
    field_simp [h₁, h₂, hD, hS] <;> ring

/-- Both principal structures in the orthonormal Carter frame. -/
theorem carter_complex {q : X} (hq : Exterior q) (s : Bool) :
    complexStructure s q * carter q = carter q * standardJ s := by
  rw [carter, ← Matrix.mul_assoc, raw_complex hq, Matrix.mul_assoc, rawJ_rescale hq,
    ← Matrix.mul_assoc]

theorem carter_pairing {q : X} (hq : Exterior q) (u v : X) :
    metricPairing metric q (carter q *ᵥ u) (carter q *ᵥ v) = dotProduct u v := by
  rw [metricPairing_eq_dotProduct, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have ht : u ᵥ* (carter q)ᵀ = carter q *ᵥ u := vecMul_transpose _ _
  rw [← ht, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, carter_gram hq, Matrix.vecMul_one]

end KKM.Kerr
