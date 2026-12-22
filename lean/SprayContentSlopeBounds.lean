import Mathlib

open Set

namespace KKM.SprayContentSlopeBounds

noncomputable section

def slopeValue (θ u : ℝ → ℝ) (t : ℝ) := (1+t^2) * u (θ t)
def slopeFirst (θ u u₁ : ℝ → ℝ) (σ t : ℝ) := 2*t*u (θ t) + σ*u₁ (θ t)
def slopeSecond (θ u u₁ u₂ : ℝ → ℝ) (σ t : ℝ) :=
  2*u (θ t) + (2*t*σ/(1+t^2))*u₁ (θ t) + (1/(1+t^2))*u₂ (θ t)

theorem slope_derivatives {θ u u₁ u₂ : ℝ → ℝ} {σ : ℝ} (hs : σ^2 = 1)
    (hθ : ∀ t, HasDerivAt θ (σ/(1+t^2)) t)
    (hu : ∀ t, HasDerivAt u (u₁ t) t) (hu₁ : ∀ t, HasDerivAt u₁ (u₂ t) t) :
    (∀ t, HasDerivAt (slopeValue θ u) (slopeFirst θ u u₁ σ t) t) ∧
    (∀ t, HasDerivAt (slopeFirst θ u u₁ σ) (slopeSecond θ u u₁ u₂ σ t) t) := by
  have hn (t : ℝ) : 1+t^2 ≠ 0 := by positivity
  constructor
  · intro t
    have h := (((hasDerivAt_const t 1).add ((hasDerivAt_id t).pow 2)).mul
      ((hu (θ t)).comp t (hθ t)))
    convert h using 1 <;> dsimp [slopeValue, slopeFirst] at *
    field_simp
    <;> ring
  · intro t
    have h := ((((hasDerivAt_id t).const_mul 2).mul
      ((hu (θ t)).comp t (hθ t))).add
      (((hu₁ (θ t)).comp t (hθ t)).const_mul σ))
    convert h using 1 <;> dsimp [slopeFirst, slopeSecond] at *
    field_simp [hn t]
    <;> linear_combination -(u₂ (θ t)) * hs

theorem finite_angle_deriv (t : ℝ) :
    HasDerivAt Real.arctan (1/(1+t^2)) t := by
  simpa using Real.hasDerivAt_arctan t

theorem reciprocal_angle_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.pi/2 - Real.arctan x) (-1/(1+t^2)) t := by
  simpa only [zero_sub, neg_div, one_div] using
    ((hasDerivAt_const t (Real.pi/2)).sub (Real.hasDerivAt_arctan t))

/-- Uniform C² control of a weighted angular profile on a bounded slope
interval. Apply this to the difference of two angular profiles. -/
theorem slope_bounds {θ u u₁ u₂ : ℝ → ℝ} {σ M δ : ℝ}
    (hs : σ^2 = 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hu : ∀ t, |u (θ t)| ≤ δ) (hu₁ : ∀ t, |u₁ (θ t)| ≤ δ)
    (hu₂ : ∀ t, |u₂ (θ t)| ≤ δ) {t : ℝ} (ht : |t| ≤ M) :
    |slopeValue θ u t| ≤ (4+2*M+M^2)*δ ∧
    |slopeFirst θ u u₁ σ t| ≤ (4+2*M+M^2)*δ ∧
    |slopeSecond θ u u₁ u₂ σ t| ≤ (4+2*M+M^2)*δ := by
  have hs' : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have ht' : t^2 ≤ M^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hi : 0 < 1+t^2 := by positivity
  have hi' : 1 ≤ 1+t^2 := by nlinarith [sq_nonneg t]
  have hc : |2*t*σ/(1+t^2)| ≤ 2*M := by
    rw [abs_div, abs_mul, abs_mul, hs', abs_of_pos hi]
    norm_num
    apply (div_le_iff₀ hi).2
    nlinarith [mul_nonneg hM (sq_nonneg t)]
  have hc' : |(1:ℝ)/(1+t^2)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_le_one hi).2 hi'
  have h0 : |slopeValue θ u t| ≤ (1+M^2)*δ := by
    unfold slopeValue
    rw [abs_mul, abs_of_pos hi]
    gcongr
    · exact hu t
  have h1 : |slopeFirst θ u u₁ σ t| ≤ (2*M+1)*δ := by
    unfold slopeFirst
    calc
      _ ≤ |2*t*u (θ t)| + |σ*u₁ (θ t)| := abs_add_le _ _
      _ ≤ (2*M)*δ + δ := by
        rw [abs_mul (2*t), abs_mul σ, abs_mul 2, hs']
        norm_num
        gcongr
        · exact hu t
        · exact hu₁ t
      _ = _ := by ring
  have h2 : |slopeSecond θ u u₁ u₂ σ t| ≤ (3+2*M)*δ := by
    unfold slopeSecond
    calc
      _ ≤ |2*u (θ t)| + |(2*t*σ/(1+t^2))*u₁ (θ t)| +
          |(1/(1+t^2))*u₂ (θ t)| := (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ 2*δ + (2*M)*δ + δ := by
        rw [abs_mul 2, abs_mul (2*t*σ/(1+t^2)), abs_mul (1/(1+t^2))]
        norm_num
        gcongr
        · exact hu t
        · exact hu₁ t
        · simpa using (mul_le_mul hc' (hu₂ t) (abs_nonneg _) (by positivity : (0:ℝ) ≤ 1))
      _ = _ := by ring
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩ <;>
    nlinarith [mul_nonneg hδ (sq_nonneg M), mul_nonneg hδ hM]

theorem finite_chart_bounds {u u₁ u₂ : ℝ → ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ s, |u s| ≤ δ ∧ |u₁ s| ≤ δ ∧ |u₂ s| ≤ δ)
    {t : ℝ} (ht : |t| ≤ M) :
    |slopeValue Real.arctan u t| ≤ (4+2*M+M^2)*δ ∧
    |slopeFirst Real.arctan u u₁ 1 t| ≤ (4+2*M+M^2)*δ ∧
    |slopeSecond Real.arctan u u₁ u₂ 1 t| ≤ (4+2*M+M^2)*δ :=
  slope_bounds (by norm_num) hM hδ (fun s => (h _).1)
    (fun s => (h _).2.1) (fun s => (h _).2.2) ht

theorem reciprocal_chart_bounds {u u₁ u₂ : ℝ → ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ s, |u s| ≤ δ ∧ |u₁ s| ≤ δ ∧ |u₂ s| ≤ δ)
    {t : ℝ} (ht : |t| ≤ M) :
    let θ := fun x : ℝ => Real.pi/2 - Real.arctan x
    |slopeValue θ u t| ≤ (4+2*M+M^2)*δ ∧
    |slopeFirst θ u u₁ (-1) t| ≤ (4+2*M+M^2)*δ ∧
    |slopeSecond θ u u₁ u₂ (-1) t| ≤ (4+2*M+M^2)*δ :=
  slope_bounds (by norm_num) hM hδ (fun s => (h _).1)
    (fun s => (h _).2.1) (fun s => (h _).2.2) ht

#print axioms slope_derivatives
#print axioms finite_angle_deriv
#print axioms reciprocal_angle_deriv
#print axioms slope_bounds
#print axioms finite_chart_bounds
#print axioms reciprocal_chart_bounds

end
end KKM.SprayContentSlopeBounds
