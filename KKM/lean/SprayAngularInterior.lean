import SprayAngularFanBound
import SprayContactLoss

/-! Fixed-center angular response estimates and an exact coefficient
calculation in the smooth affine comparison model. -/

open scoped BigOperators

namespace KKM.SprayAngularInterior

noncomputable section

open KKM.SprayAuxiliaryOverlap (speedSq auxProfile)

/-- The auxiliary coordinate after subtraction of half the mixed quadratic
moment is a fourth harmonic with amplitude S/8. -/
theorem harmonic_amplitude (x y : ℝ) :
    |x*y/2-auxProfile x y| ≤ speedSq x y/8 := by
  by_cases h : speedSq x y=0
  · have hx₂ : x^2=0 := by
      unfold speedSq at h
      nlinarith only [h, sq_nonneg x, sq_nonneg y]
    have hy₂ : y^2=0 := by
      unfold speedSq at h
      nlinarith only [h, sq_nonneg x, sq_nonneg y]
    simp [pow_eq_zero hx₂, pow_eq_zero hy₂, auxProfile, speedSq]
  · have hS : 0 < speedSq x y :=
      lt_of_le_of_ne (by unfold speedSq; positivity) (Ne.symm h)
    have he : x*y/2-auxProfile x y = x*y*(x^2-y^2)/(2*speedSq x y) := by
      unfold auxProfile
      field_simp [h]
      unfold speedSq
      ring
    have hxy : 4*(|x*y*(x^2-y^2)|) ≤ (speedSq x y)^2 := by
      have h := sq_nonneg (|2*x*y|-|x^2-y^2|)
      have hid : |2*x*y| * |x^2-y^2| = 2*|x*y*(x^2-y^2)| := by
        rw [show 2*x*y=2*(x*y) by ring, abs_mul (2:ℝ) (x*y),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_assoc, ← abs_mul]
      rw [show (|2*x*y|-|x^2-y^2|)^2 =
          |2*x*y|^2+|x^2-y^2|^2-2*(|2*x*y| * |x^2-y^2|) by ring,
        hid, sq_abs, sq_abs] at h
      unfold speedSq
      nlinarith only [h]
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*speedSq x y)]
    apply (div_le_iff₀ (by positivity : 0 < 2*speedSq x y)).2
    nlinarith only [hxy]

/-- The weighted angular coordinate of a recipe is bounded by V/8. -/
theorem weighted_amplitude {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    |∑ i ∈ I, w i*(x i*y i/2-auxProfile (x i) (y i))| ≤
      (∑ i ∈ I, w i*speedSq (x i) (y i))/8 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, w i*(speedSq (x i) (y i)/8) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (harmonic_amplitude _ _) (hw i hi)
    _ = _ := by simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

/-- A supported tilted optimizer lies within t/4 of the scalar height
when both angular coordinates have absolute value at most 1/8. -/
theorem tilted_deficit {z h b b₀ t : ℝ}
    (ht : 0 ≤ t) (hb : |b| ≤ 1/8) (h₀ : |b₀| ≤ 1/8)
    (hbest : h+t*b₀ ≤ z+t*b) : h-z ≤ t/4 := by
  have hd : b-b₀ ≤ 1/4 := by
    linarith only [(le_abs_self b).trans hb, (neg_le_abs b₀).trans h₀]
  linarith only [mul_le_mul_of_nonneg_left hd ht,hbest]

/-- Transfer a tilted optimizer to the center using scalar and auxiliary
Lipschitz transport, without changing the ratio class. -/
theorem center_cap_transport {h₀ h z z₀ d t K : ℝ}
    (hroof : h₀-K*d ≤ h) (horig : h-z ≤ t/4) (hmove : z-K*d ≤ z₀) :
    h₀-(2*K*d+t/4) ≤ z₀ := by
  linarith only [hroof,horig,hmove]

/-- The unconditional linear bound uses only the harmonic amplitude. -/
theorem paired_amplitude_bound {t hp hm zp zm bp bm : ℝ}
    (ht : 0 ≤ t) (hzp : zp ≤ hp) (hzm : zm ≤ hm)
    (hbp : |bp| ≤ 1/8) (hbm : |bm| ≤ 1/8) :
    zp+zm+t*(bp-bm)-hp-hm ≤ t/4 := by
  have h : bp-bm ≤ 1/4 := by
    linarith only [(le_abs_self bp).trans hbp,(neg_le_abs bm).trans hbm]
  linarith only [mul_le_mul_of_nonneg_left h ht,hzp,hzm]

/-- Transporting the two tilted optimizers to the same projection controls
their difference by the diameter of a scalar upper slice there. -/
theorem paired_width_bound {t d E W hp hm zp zm bp bm cp cm : ℝ}
    (ht : 0 ≤ t) (hzp : zp ≤ hp) (hzm : zm ≤ hm)
    (hp' : |bp-cp| ≤ E*d) (hm' : |bm-cm| ≤ E*d)
    (hwidth : |cp-cm| ≤ W) :
    zp+zm+t*(bp-bm)-hp-hm ≤ t*(W+2*E*d) := by
  have h1 := (le_abs_self (bp-cp)).trans hp'
  have h2 := (neg_le_abs (bm-cm)).trans hm'
  have h3 := (le_abs_self (cp-cm)).trans hwidth
  have hh : bp-bm ≤ W+2*E*d := by linarith only [h1,h2,h3]
  linarith only [mul_le_mul_of_nonneg_left hh ht,hzp,hzm]

/-- A quadratic exposure estimate centered at an upper lift bounds each
tilted support value by its linear term plus the sharp square completion. -/
theorem tilted_value_of_exposure {z h b b₀ Q t : ℝ}
    (hz : z ≤ h)
    (he : |b-b₀| ≤ Q*√(h-z)) :
    z+t*b ≤ h+t*b₀+Q^2*t^2/4 := by
  have hh : t*(b-b₀) ≤ |t| * |b-b₀| := by rw [← abs_mul]; exact le_abs_self _
  have hb := mul_le_mul_of_nonneg_left he (abs_nonneg t)
  have hs := sq_nonneg (√(h-z)-Q * |t|/2)
  ring_nf at hs
  rw [Real.sq_sqrt (sub_nonneg.mpr hz), sq_abs] at hs
  nlinarith only [hh,hb,hs]

/-- Combine the two exposure bounds and the difference of the upper
auxiliary values at projections separated by 2d. -/
theorem paired_exposure_budget {z₁ z₂ h₁ h₂ a₁ a₂ b₁ b₂ Q J d : ℝ}
    (hd : 0 ≤ d)
    (hz₁ : z₁ ≤ h₁) (hz₂ : z₂ ≤ h₂)
    (he₁ : |a₁-b₁| ≤ Q*√(h₁-z₁)) (he₂ : |a₂-b₂| ≤ Q*√(h₂-z₂))
    (hspatial : |b₁-b₂| ≤ 2*J*d) :
    z₁+d*a₁+(z₂-d*a₂)-h₁-h₂ ≤ (2*J+Q^2/2)*d^2 := by
  have hp := tilted_value_of_exposure (t := d) hz₁ he₁
  have hm := tilted_value_of_exposure (t := -d) hz₂ he₂
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self (b₁-b₂)).trans hspatial) hd
  linarith only [hp,hm,hb]

/-- For a joint second-order expansion in position and tilt, the diagonal
response cancels the pure spatial and first-order angular terms. -/
theorem quadratic_response (a v w X Y Z d : ℝ) :
    let f := fun x t : ℝ ↦ a+v*x+w*t+(X/2)*x^2+Y*x*t+(Z/2)*t^2
    max (f d d+f (-d) (-d)) (f d (-d)+f (-d) d)-f d 0-f (-d) 0 =
      (2*|Y|+Z)*d^2 := by
  let f := fun x t : ℝ ↦ a+v*x+w*t+(X/2)*x^2+Y*x*t+(Z/2)*t^2
  change max (f d d+f (-d) (-d)) (f d (-d)+f (-d) d)-f d 0-f (-d) 0 =
    (2*|Y|+Z)*d^2
  rcases le_total 0 Y with h | h
  · have hh : f d (-d)+f (-d) d ≤ f d d+f (-d) (-d) := by
      dsimp [f]
      nlinarith only [mul_nonneg h (sq_nonneg d)]
    rw [max_eq_left hh,abs_of_nonneg h]
    dsimp [f]
    ring
  · have hh : f d d+f (-d) (-d) ≤ f d (-d)+f (-d) d := by
      dsimp [f]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg d)]
    rw [max_eq_right hh,abs_of_nonpos h]
    dsimp [f]
    ring


namespace AffineExample

open KKM.SprayContactLoss (roof top width InFiber roof_and_edge_bounds)

/-- The existing smooth comparison model has an exact tilted quadratic
roof. Its exposure and spatial constants both grow with the ratio bound. -/
theorem tilted_roof_identity {k : ℝ} (hk : k ≠ 0) (x a t : ℝ) :
    roof k x a+t*a =
      top k x+8*x*t/k+4*t^2/k^2-(k*a-8*x-8*t/k)^2/16 := by
  unfold roof top width
  field_simp [hk]
  ring

/-- The tilted roof formula is sharp whenever its stationary auxiliary
coordinate lies in the allowed interval. -/
theorem tilted_roof_attained {k x t : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1/2)
    (hx : |x| ≤ 1) (ha : |(8*x+8*t/k)/k| ≤ width x) :
    let a := (8*x+8*t/k)/k
    InFiber k x a (roof k x a) ∧
      roof k x a+t*a = top k x+8*x*t/k+4*t^2/k^2 ∧
      ∀ b z, InFiber k x b z → z+t*b ≤ top k x+8*x*t/k+4*t^2/k^2 := by
  dsimp only
  refine ⟨⟨hx, ha, (roof_and_edge_bounds (z := 0) hk.le hk₁ hx ha).1, le_rfl⟩, ?_, ?_⟩
  · rw [tilted_roof_identity hk.ne']
    have he : k*((8*x+8*t/k)/k)-8*x-8*t/k=0 := by field_simp; ring
    simp [he]
  · intro b z hb
    calc
      _ ≤ roof k x b+t*b := add_le_add_right hb.2.2.2 _
      _ ≤ _ := by rw [tilted_roof_identity hk.ne']; nlinarith only [sq_nonneg (k*b-8*x-8*t/k)]

/-- In the smooth example the maxima of the two opposite tilts add to a
quadratic response with a coefficient of order L squared. -/
theorem paired_model_response {k : ℝ} (hk : k ≠ 0) (d : ℝ) :
    (top k d+8*d*d/k+4*d^2/k^2) +
      (top k (-d)+8*(-d)*(-d)/k+4*(-d)^2/k^2)-top k d-top k (-d) =
        (16/k+8/k^2)*d^2 := by
  field_simp [hk]
  ring

/-- This smooth model beats the allowed coefficient on the wrong side
for every positive reciprocal ratio. -/
theorem exceeds_threshold {k K : ℝ} (hk : 0 < k) :
    2*√((1/k)^2-K^2) < 16/k+8/k^2 := by
  have hh : √((1/k)^2-K^2) ≤ 1/k := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith only [sq_nonneg K]⟩
  have h₁ : 0 < 1/k := by positivity
  have h₂ : 0 ≤ 8/k^2 := by positivity
  have h₃ : 16/k = 16*(1/k) := by ring
  linarith only [hh,h₁,h₂,h₃]

end AffineExample

end

end KKM.SprayAngularInterior

#print axioms KKM.SprayAngularInterior.harmonic_amplitude
#print axioms KKM.SprayAngularInterior.weighted_amplitude
#print axioms KKM.SprayAngularInterior.tilted_deficit
#print axioms KKM.SprayAngularInterior.paired_width_bound
#print axioms KKM.SprayAngularInterior.tilted_value_of_exposure
#print axioms KKM.SprayAngularInterior.paired_exposure_budget
#print axioms KKM.SprayAngularInterior.AffineExample.tilted_roof_identity
#print axioms KKM.SprayAngularInterior.AffineExample.tilted_roof_attained
#print axioms KKM.SprayAngularInterior.AffineExample.exceeds_threshold
#print axioms KKM.SprayAngularInterior.center_cap_transport
#print axioms KKM.SprayAngularInterior.paired_amplitude_bound
#print axioms KKM.SprayAngularInterior.AffineExample.paired_model_response
#print axioms KKM.SprayAngularInterior.quadratic_response
