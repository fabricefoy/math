import SprayRecipeCovariance

/-! Rotation of the scalar profile and auxiliary separation at a fixed
recipe ratio bound. -/

open scoped BigOperators

namespace KKM.SprayAngularSeparation

noncomputable section

open KKM.SprayAuxiliaryOverlap (speedSq scalarProfile auxProfile)

/-- If c and s are the cosine and sine of the horizontal rotation, this
is the scalar height contribution after rotating one split. -/
theorem rotated_scalar (x y c s : ℝ) (hcs : c^2+s^2=1) :
    scalarProfile (c*x-s*y) (s*x+c*y) =
      speedSq x y/8+(scalarProfile x y-speedSq x y/8)*((c^2-s^2)^2-(2*c*s)^2)+
        (x*y/2-auxProfile x y)*(4*c*s*(c^2-s^2)) := by
  have hS : speedSq (c*x-s*y) (s*x+c*y) = speedSq x y := by
    unfold speedSq
    linear_combination (x^2+y^2)*hcs
  by_cases hz : speedSq x y = 0
  · have hx₂ : x^2=0 := by
      unfold speedSq at hz
      nlinarith only [hz, sq_nonneg x, sq_nonneg y]
    have hy₂ : y^2=0 := by
      unfold speedSq at hz
      nlinarith only [hz, sq_nonneg x, sq_nonneg y]
    simp [pow_eq_zero hx₂, pow_eq_zero hy₂, scalarProfile, auxProfile, speedSq]
  · unfold scalarProfile auxProfile
    rw [hS]
    field_simp [hz]
    unfold speedSq
    ring_nf
    linear_combination
      (16*(x^2+y^2)^4:ℝ) * (c^2+s^2+1) * hcs

/-- All split weights are preserved. At the root the fourth harmonic of
the angular scalar response recovers the actual auxiliary height. -/
theorem weighted_rotation {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (c s : ℝ) (hcs : c^2+s^2=1) :
    (∑ i ∈ I, w i*scalarProfile (c*x i-s*y i) (s*x i+c*y i)) =
      (∑ i ∈ I, w i*speedSq (x i) (y i))/8+
        ((∑ i ∈ I, w i*scalarProfile (x i) (y i))-
          (∑ i ∈ I, w i*speedSq (x i) (y i))/8)*((c^2-s^2)^2-(2*c*s)^2)+
        ((∑ i ∈ I, w i*x i*y i)/2-(∑ i ∈ I, w i*auxProfile (x i) (y i)))*
          (4*c*s*(c^2-s^2)) := by
  calc
    _ = (∑ i ∈ I, (w i*speedSq (x i) (y i)/8+
        (w i*scalarProfile (x i) (y i)-w i*speedSq (x i) (y i)/8)*
          ((c^2-s^2)^2-(2*c*s)^2)+
        (w i*x i*y i/2-w i*auxProfile (x i) (y i))*(4*c*s*(c^2-s^2)))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rotated_scalar _ _ _ _ hcs]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]

/-- Two opposite tilted support bounds control the auxiliary jump of two
near-maximal lifts. The covariance correction (B=C/2) is fixed by the
leaf law at each projection. -/
theorem separation_of_tilt_bounds
    {am ap zm zp Bm Bp hm hp Um Vm Up Vp ηm ηp M t : ℝ}
    (ht : 0 < t)
    (hlom : hm-ηm ≤ zm) (hlop : hp-ηp ≤ zp)
    (hUm : zm+t*(Bm-am) ≤ Um) (hVm : zm-t*(Bm-am) ≤ Vm)
    (hUp : zp+t*(Bp-ap) ≤ Up) (hVp : zp-t*(Bp-ap) ≤ Vp)
    (hm₁ : Um+Vp-hm-hp ≤ M) (hm₂ : Vm+Up-hm-hp ≤ M) :
    |ap-am| ≤ |Bp-Bm|+(M+ηm+ηp)/t := by
  have hb : |(Bp-ap)-(Bm-am)| ≤ (M+ηm+ηp)/t := by
    rw [le_div_iff₀ ht]
    rcases le_total 0 ((Bp-ap)-(Bm-am)) with h|h
    · rw [abs_of_nonneg h]
      linarith only [hlom, hlop, hVm, hUp, hm₂]
    · rw [abs_of_nonpos h]
      linarith only [hlom, hlop, hUm, hVp, hm₁]
  have ident : ap-am = (Bp-Bm)-((Bp-ap)-(Bm-am)) := by ring
  rw [ident]
  calc
    _ ≤ |Bp-Bm|+|(Bp-ap)-(Bm-am)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Bp-Bm) 0 ((Bp-ap)-(Bm-am))
    _ ≤ _ := add_le_add_left hb _

/-- Ratios of scalar and auxiliary differences can be tested with their
sum, which bounds the Euclidean normal displacement. -/
theorem fixed_ratio_of_quadratic_response
    {am ap zm zp Bm Bp M ηm ηp d A K C L : ℝ}
    (hd : 0 < d)
    (hsep : |ap-am| ≤ |Bp-Bm|+(M+ηm+ηp)/d)
    (hB : |Bp-Bm| ≤ 2*A*d)
    (hscalar : |zp-zm| ≤ 2*K*d+ηm+ηp)
    (hloss : ηm+ηp ≤ d^2) (hd₁ : d ≤ 1)
    (hM : M ≤ C*d^2) (hL : 2*A+2*K+C+2 < 2*L) :
    |ap-am|+|zp-zm| < 2*L*d := by
  have hquot : (M+ηm+ηp)/d ≤ (C+1)*d := by
    apply (div_le_iff₀ hd).2
    nlinarith only [hM, hloss]
  have hsmall := mul_le_mul_of_nonneg_right hd₁ hd.le
  linarith only [hsep, hB, hscalar, hloss, hquot, hsmall, mul_lt_mul_of_pos_right hL hd]

/-- At a contact with forced auxiliary separation, opposite phase
responses must already differ at quadratic scale. -/
theorem contact_response_lower_bound
    {a b B D M A K L d : ℝ}
    (hKd : 0 ≤ K*d) (hd : 0 < d) (hL : K < L)
    (ha : (2*L*d)^2-(2*K*d)^2 < (b-a)^2)
    (hB : |D-B| ≤ 2*A*d)
    (hsep : |b-a| ≤ |D-B|+M/d) :
    2*(√(L^2-K^2)-A)*d^2 < M := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left hKd hd
  have hS : 0 ≤ L^2-K^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL.le) (show 0 ≤ L+K by linarith)]
  have hsq : (2*d*√(L^2-K^2))^2 < |b-a|^2 := by
    rw [mul_pow, Real.sq_sqrt hS, sq_abs]
    nlinarith only [ha]
  have hlt : 2*d*√(L^2-K^2) < |b-a| := by
    by_contra! h
    exact not_lt_of_ge (pow_le_pow_left₀ (abs_nonneg _) h 2) hsq
  have hh : 2*(√(L^2-K^2)-A)*d < M/d := by
    linarith only [hlt, hsep, hB]
  have hmul := (lt_div_iff₀ hd).mp hh
  nlinarith only [hmul]

/-- The exact height slice dual uses the ordering of the two slopes of
any chord crossing the prescribed scalar level. -/
theorem cap_slope_order {r zm zp bm bp M : ℝ}
    (hbm : M < bm) (hbp : bp < M)
    (hcross : (zp-r)*bm+(r-zm)*bp ≤ (zp-zm)*M) :
    (zp-r)/(M-bp) ≤ (r-zm)/(bm-M) := by
  apply (div_le_div_iff₀ (sub_pos.mpr hbp) (sub_pos.mpr hbm)).2
  nlinarith only [hcross]

/-- The equal-scalar barycenter regression from the two reflected fan
outputs and the apex fan. The vertical midpoint leaves a nonzero gap. -/
theorem barycenter_equal_scalar_gap :
    (128/7395+(-128/7395:ℝ))/2=0 ∧
      (49/72-(101969/177480+101969/177480)/2 : ℝ)/8=98/7395 := by
  norm_num

end

end KKM.SprayAngularSeparation

#print axioms KKM.SprayAngularSeparation.rotated_scalar
#print axioms KKM.SprayAngularSeparation.weighted_rotation
#print axioms KKM.SprayAngularSeparation.separation_of_tilt_bounds
#print axioms KKM.SprayAngularSeparation.fixed_ratio_of_quadratic_response
#print axioms KKM.SprayAngularSeparation.cap_slope_order
#print axioms KKM.SprayAngularSeparation.barycenter_equal_scalar_gap
#print axioms KKM.SprayAngularSeparation.contact_response_lower_bound
