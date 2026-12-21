import SymmetricNegativeTrace
import SymmetricProductRealization

open Set
open scoped InnerProductSpace ContDiff

namespace KKM.KleinPolarMetric

open SymmetricNegativeTrace SymmetricProductRealization ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The metric of the Klein model in its polar normal coordinates. -/
theorem polar_metric (k : ℝ) (hk : k < 0) (v w z : E) (hv : v ≠ 0) :
    (RealSpaceFormChart.model k).g (kleinRadial k v)
      (fderiv ℝ (kleinRadial k) v w) (fderiv ℝ (kleinRadial k) v z) =
    ⟪w,z⟫_ℝ + ((modeFactor (k * ⟪v,v⟫_ℝ))^2-1) *
      (⟪w,z⟫_ℝ - ⟪v,w⟫_ℝ * ⟪v,z⟫_ℝ / ⟪v,v⟫_ℝ) := by
  let s := Real.sqrt (-k)
  let l := s * ‖v‖
  let a := Real.tanh l / l
  let d := (Real.cosh l)⁻¹^2
  let A := (Real.sinh l / l)^2
  let b := ((d*l - Real.tanh l)/l^2) * (s/‖v‖)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hl : 0 < l := mul_pos hs hn
  have hc : Real.cosh l ≠ 0 := (Real.cosh_pos _).ne'
  have hd : d ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
  have hab : a + b * ⟪v,v⟫_ℝ = d := by
    dsimp only [a,b,l]
    rw [real_inner_self_eq_norm_sq]
    field_simp
    ring
  have ha : a^2 = d * A := by
    dsimp only [a,d,A]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hφ : kleinRadial k v = a • v := rfl
  have hden : RealSpaceFormChart.density k (kleinRadial k v) = d :=
    kleinRadial_density k hk v
  have hkd : d = 1 + k*a^2*⟪v,v⟫_ℝ := by
    rw [← hden,hφ,RealSpaceFormChart.density]
    simp only [real_inner_smul_left,real_inner_smul_right]
    ring
  have hder (x : E) : fderiv ℝ (kleinRadial k) v x = a • x + (b * ⟪v,x⟫_ℝ) • v := by
    rw [(kleinRadial_fderiv k hk v hv).fderiv]
    change (((a • ContinuousLinearMap.id ℝ E +
      (((d*l - Real.tanh l)/l^2) • ((s/‖v‖) • innerSL ℝ v)).smulRight v) :
      E →L[ℝ] E) x) = _
    simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,smulRight_apply,
      innerSL_apply,smul_eq_mul]
    dsimp only [b]
    congr 1
    congr 1
    ring
  have hz : k * ⟪v,v⟫_ℝ ≠ 0 := mul_ne_zero hk.ne (real_inner_self_pos.mpr hv).ne'
  have hsqrt : Real.sqrt (-(k * ⟪v,v⟫_ℝ)) = l := by
    rw [← neg_mul,Real.sqrt_mul (neg_nonneg.mpr hk.le),real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hfactor : modeFactor (k * ⟪v,v⟫_ℝ) ^ 2 = A := by
    rw [modeFactor,if_neg hz,hsqrt]
  rw [RealSpaceFormChart.g_apply,hden,hφ,hder,hder,
    klein_radial_pairing v w z a b d A k hv hd hab ha hkd,hfactor]
  ring

#print axioms polar_metric

end KKM.KleinPolarMetric
