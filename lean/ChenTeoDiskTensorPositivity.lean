import ChenTeoFivePair

noncomputable section
set_option maxHeartbeats 3000000
namespace ChenTeo.FivePair

private theorem normalize_plane (x y u v : ℝ) :
    let r := Real.sqrt (x^2+y^2)
    let w := (x*v-y*u)/r
    r*w = x*v-y*u ∧ w^2 ≤ u^2+v^2 := by
  dsimp only
  let r := Real.sqrt (x^2+y^2)
  have hsq : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · have hx : x = 0 := by rw [hr,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq; nlinarith [sq_nonneg y]
    have hy : y = 0 := by rw [hr,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq; nlinarith [sq_nonneg x]
    simp [hx,hy]
    positivity
  · change r*((x*v-y*u)/r) = _ ∧ ((x*v-y*u)/r)^2 ≤ _
    refine ⟨by field_simp [hr],?_⟩
    rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero hr),hsq]
    nlinarith only [sq_nonneg (x*u+y*v)]

/-- The Cartesian double polar metric is positive when its radial and
normalized angular blocks are positive. This includes zero radii. -/
theorem pair_positive_of_blocks (a b k l m : Z → ℝ) (z v : Z)
    (ha : 0 < a z) (hb : 0 < b z) (hv : v ≠ 0)
    (hY : 0 < b z + (z 2^2+z 3^2)*l z)
    (hD : 0 < (a z+(z 0^2+z 1^2)*k z)*(b z+(z 2^2+z 3^2)*l z) -
      (z 0^2+z 1^2)*(z 2^2+z 3^2)*(m z)^2) :
    0 < pair a b k l m z v v := by
  let r := Real.sqrt (z 0^2+z 1^2)
  let s := Real.sqrt (z 2^2+z 3^2)
  let u := (z 0*v 1-z 1*v 0)/r
  let w := (z 2*v 3-z 3*v 2)/s
  let A := a z+r^2*k z
  let B := b z+s^2*l z
  let C := r*s*m z
  have hr : r^2 = z 0^2+z 1^2 := Real.sq_sqrt (by positivity)
  have hs : s^2 = z 2^2+z 3^2 := Real.sq_sqrt (by positivity)
  obtain ⟨hu,hu'⟩ : r*u = z 0*v 1-z 1*v 0 ∧ u^2 ≤ v 0^2+v 1^2 :=
    normalize_plane (z 0) (z 1) (v 0) (v 1)
  obtain ⟨hw,hw'⟩ : s*w = z 2*v 3-z 3*v 2 ∧ w^2 ≤ v 2^2+v 3^2 :=
    normalize_plane (z 2) (z 3) (v 2) (v 3)
  have hB : 0 < B := by unfold B; rwa [hs]
  have hΔ : 0 < A*B-C^2 := by unfold A B C; rw [mul_pow,mul_pow,hr,hs]; exact hD
  have eq : pair a b k l m z v v =
      a z*(v 0^2+v 1^2-u^2) + b z*(v 2^2+v 3^2-w^2) +
      ((A*B-C^2)/B)*u^2 + B*(w+(C/B)*u)^2 := by
    unfold pair ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
    rw [← hu,← hw]
    field_simp [hB.ne']
    unfold A B C
    ring
  have hD' := div_pos hΔ hB
  have h₁ := mul_nonneg ha.le (sub_nonneg.mpr hu')
  have h₂ := mul_nonneg hb.le (sub_nonneg.mpr hw')
  have h₃ := mul_nonneg hD'.le (sq_nonneg u)
  have h₄ := mul_nonneg hB.le (sq_nonneg (w+(C/B)*u))
  by_contra! hn
  rw [eq] at hn
  have hsum : a z*(v 0^2+v 1^2-u^2) + b z*(v 2^2+v 3^2-w^2) +
      ((A*B-C^2)/B)*u^2 + B*(w+(C/B)*u)^2 = 0 := by linarith only [h₁,h₂,h₃,h₄,hn]
  obtain ⟨⟨⟨h₀,h₁'⟩,h₂'⟩,h₃'⟩ :=
    (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄).mp hsum |>.imp
      (fun h₀ => ((add_eq_zero_iff_of_nonneg (add_nonneg h₁ h₂) h₃).mp h₀).imp
        ((add_eq_zero_iff_of_nonneg h₁ h₂).mp) id) id
  have hu₀ := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂').resolve_left hD'.ne')
  have hw₀ : w = 0 := by
    have h' := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₃').resolve_left hB.ne')
    simpa [hu₀] using h'
  have hh₀ : v 0^2+v 1^2 = 0 := by
    simpa [hu₀] using (mul_eq_zero.mp h₀).resolve_left ha.ne'
  have hh₁ : v 2^2+v 3^2 = 0 := by
    simpa [hw₀] using (mul_eq_zero.mp h₁').resolve_left hb.ne'
  apply hv
  have hz0 : v 0 = 0 := by nlinarith only [hh₀,sq_nonneg (v 0),sq_nonneg (v 1)]
  have hz1 : v 1 = 0 := by nlinarith only [hh₀,sq_nonneg (v 0),sq_nonneg (v 1)]
  have hz2 : v 2 = 0 := by nlinarith only [hh₁,sq_nonneg (v 2),sq_nonneg (v 3)]
  have hz3 : v 3 = 0 := by nlinarith only [hh₁,sq_nonneg (v 2),sq_nonneg (v 3)]
  funext i
  fin_cases i <;> assumption

#print axioms pair_positive_of_blocks

end ChenTeo.FivePair
