import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite-dimensional checks for the two Ricci compressions and the continuation
estimate in the all-dimensional three-point hull theorem.
-/

namespace KKM.HullSpectralAlgebra

/-- The terms in the secular equation strictly increase on a pole-free interval. -/
theorem secular_term_lt {a b pole weight : ℝ} (hab : a < b) (hw : 0 < weight)
    (hpole : pole < a ∨ b < pole) :
    weight / (pole - a) < weight / (pole - b) := by
  have hden : pole - b < pole - a := by linarith
  simp only [div_eq_mul_inv]
  apply mul_lt_mul_of_pos_left _ hw
  rcases hpole with hpole | hpole
  · simpa only [one_div] using one_div_lt_one_div_of_neg_of_lt (sub_neg.mpr hpole) hden
  · simpa only [one_div] using one_div_lt_one_div_of_lt (sub_pos.mpr hpole) hden

/-- In a gap between eigenvalues, the secular equation has at most one root. -/
theorem secular_sum_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (pole weight : ι → ℝ) {a b : ℝ} (hab : a < b)
    (hw : ∀ i, 0 < weight i) (hpole : ∀ i, pole i < a ∨ b < pole i) :
    (∑ i, weight i / (pole i - a)) < ∑ i, weight i / (pole i - b) := by
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact secular_term_lt hab (hw i) (hpole i)

/-- Off the poles, the compression equation fixes all coordinates in terms of one
scalar. This is the weighted resolvent expression in the secular argument. -/
theorem resolvent_coordinates {ι : Type*} (pole v x : ι → ℝ) (t c : ℝ)
    (ht : ∀ i, pole i ≠ t) (h : ∀ i, (pole i - t) * x i = c * v i) :
    ∀ i, x i = c * v i / (pole i - t) := by
  intro i
  exact (eq_div_iff (sub_ne_zero.mpr (ht i))).mpr (by simpa [mul_comm] using h i)

/-- At a pole with nonzero chosen coordinate, the Lagrange multiplier is zero.
The compressed eigenvector is then supported in that pole's eigenspace. -/
theorem compression_at_pole {ι : Type*} (pole v x : ι → ℝ) (t c : ℝ)
    (h : ∀ i, (pole i - t) * x i = c * v i) {j : ι}
    (ht : pole j = t) (hv : v j ≠ 0) :
    c = 0 ∧ ∀ i, pole i ≠ t → x i = 0 := by
  have hc : c = 0 := (mul_eq_zero.mp (by simpa [ht] using (h j).symm)).resolve_right hv
  refine ⟨hc, fun i hi => ?_⟩
  exact (mul_eq_zero.mp (by simpa [hc] using h i)).resolve_left (sub_ne_zero.mpr hi)

/-- The columns are the coordinates of \(w,Aw,\ldots,A^{n-1}w\) in
an eigenbasis with eigenvalues \(\lambda_i\) and vector coordinates \(w_i\). -/
theorem cyclic_det_ne_zero {n : ℕ} (eigenvalue coordinate : Fin n → ℝ)
    (hinjective : Function.Injective eigenvalue) (hw : ∀ i, coordinate i ≠ 0) :
    (Matrix.of fun i j : Fin n => coordinate i * eigenvalue i ^ (j : ℕ)).det ≠ 0 := by
  have hmat : (Matrix.of fun i j : Fin n => coordinate i * eigenvalue i ^ (j : ℕ)) =
      Matrix.diagonal coordinate * Matrix.vandermonde eigenvalue := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.vandermonde_apply]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hw i)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinjective)

/-- With equal weights on the distinct poles of the spectrum \(0,0,1,1,2\),
the two additional compression eigenvalues solve \(3(t-1)^2=1\). -/
theorem five_dimensional_secular {t : ℝ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) (h₂ : t ≠ 2) :
    (1 / 3 : ℝ) / (0 - t) + (1 / 3 : ℝ) / (1 - t) + (1 / 3 : ℝ) / (2 - t) = 0 ↔
      3 * (t - 1) ^ 2 = 1 := by
  have h₀' : 0 - t ≠ 0 := sub_ne_zero.mpr h₀.symm
  have h₁' : 1 - t ≠ 0 := sub_ne_zero.mpr h₁.symm
  have h₂' : 2 - t ≠ 0 := sub_ne_zero.mpr h₂.symm
  have hrat : (1 / 3 : ℝ) / (0 - t) + (1 / 3 : ℝ) / (1 - t) + (1 / 3 : ℝ) / (2 - t) =
      (3 * (t - 1) ^ 2 - 1) / (3 * (0 - t) * (1 - t) * (2 - t)) := by
    field_simp [h₀', h₁', h₂', h₀]
    ring
  rw [hrat, div_eq_zero_iff]
  have hden : 3 * (0 - t) * (1 - t) * (2 - t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₀') h₁') h₂'
  simp only [hden, or_false, sub_eq_zero]

/-- A positive defect gives a uniformly oriented component after excluding a
small perpendicular error. The last inequality includes transport error. -/
theorem continuation_margin {q along transverse drift weyl : ℝ}
    (hq : 0 < q) (halong : 0 ≤ along)
    (htransverse : 0 ≤ transverse) (hbound : transverse ≤ q / 8)
    (hdefect : (3 * q / 4) ^ 2 ≤ along ^ 2 + transverse ^ 2)
    (hdrift : drift ≤ q / 4) (hweyl : weyl < q / 8) :
    weyl < along - drift := by
  have htransverse2 : transverse ^ 2 ≤ (q / 8) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound)
      (show 0 ≤ q / 8 + transverse by linarith)]
  have hlarge : q / 2 < along := by
    by_contra! hsmall
    have halong2 : along ^ 2 ≤ (q / 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsmall)
        (show 0 ≤ q / 2 + along by linarith)]
    nlinarith [sq_pos_of_pos hq]
  linarith

/-- The power estimate used to perturb the cyclic determinant requires no
commutation hypothesis on the two operators. -/
theorem norm_power_perturbation {R : Type*} [NormedRing R] {x y : R} {bound err : ℝ}
    (hx : ‖x‖ ≤ bound) (hy : ‖y‖ ≤ bound) (hxy : ‖x - y‖ ≤ err) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ ((k : ℝ) + 1) * bound ^ k * err := by
  have hbound : 0 ≤ bound := (norm_nonneg x).trans hx
  have herr : 0 ≤ err := (norm_nonneg (x - y)).trans hxy
  induction k with
  | zero => simpa using hxy
  | succ k hk =>
    have hsplit : x ^ (k + 1 + 1) - y ^ (k + 1 + 1) =
        x ^ (k + 1) * (x - y) + (x ^ (k + 1) - y ^ (k + 1)) * y := by
      rw [pow_succ x (k + 1), pow_succ y (k + 1), mul_sub, sub_mul]
      abel
    have hpow : ‖x ^ (k + 1)‖ ≤ bound ^ (k + 1) :=
      (norm_pow_le' x (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg x) hx _)
    rw [hsplit]
    calc
      _ ≤ ‖x ^ (k + 1) * (x - y)‖ + ‖(x ^ (k + 1) - y ^ (k + 1)) * y‖ :=
        norm_add_le _ _
      _ ≤ bound ^ (k + 1) * err + (((k : ℝ) + 1) * bound ^ k * err) * bound :=
        add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul hpow hxy (norm_nonneg _) (pow_nonneg hbound _)))
          ((norm_mul_le _ _).trans
            (mul_le_mul hk hy (norm_nonneg _) (by positivity)))
      _ = ((k.succ : ℝ) + 1) * bound ^ k.succ * err := by
        rw [Nat.cast_succ, pow_succ]
        ring

end KKM.HullSpectralAlgebra

#print axioms KKM.HullSpectralAlgebra.secular_sum_lt
#print axioms KKM.HullSpectralAlgebra.resolvent_coordinates
#print axioms KKM.HullSpectralAlgebra.compression_at_pole
#print axioms KKM.HullSpectralAlgebra.cyclic_det_ne_zero
#print axioms KKM.HullSpectralAlgebra.five_dimensional_secular
#print axioms KKM.HullSpectralAlgebra.continuation_margin
#print axioms KKM.HullSpectralAlgebra.norm_power_perturbation
