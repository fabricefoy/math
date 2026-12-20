import SprayAngularSeparation

/-! A quadratic angular response bound near the matching generator fan. -/

namespace KKM.SprayAngularFanBound

noncomputable section

open KKM.SprayAuxiliaryOverlap (speedSq scalarQuad scalarProfile auxProfile)
open KKM.SprayRecipeCovariance (scalar_defect)

/-- The clockwise rotation by π/8 makes the base a contact direction. -/
theorem base_defect (c s : ℝ) (h : c^2+s^2=1) :
    scalarQuad (s^2) c (-s)-scalarProfile c (-s)=0 := by
  have hS : speedSq c (-s)=1 := by simpa [speedSq] using h
  have hh := scalar_defect (s^2) c (-s)
  rw [hS] at hh
  simpa using hh

/-- The Euclidean normal profile has norm at most the squared horizontal
speed. In particular the base foot's normal height is at most one. -/
theorem profile_norm_sq_bound (x y : ℝ) :
    auxProfile x y ^ 2+scalarProfile x y ^ 2 ≤ speedSq x y ^ 2 := by
  by_cases h : speedSq x y = 0
  · have hx : x^2=0 := by
      unfold speedSq at h
      nlinarith only [h, sq_nonneg x, sq_nonneg y]
    have hy : y^2=0 := by
      unfold speedSq at h
      nlinarith only [h, sq_nonneg x, sq_nonneg y]
    simp [pow_eq_zero hx, pow_eq_zero hy, speedSq, auxProfile, scalarProfile]
  · have hS : 0 < speedSq x y :=
      lt_of_le_of_ne (by unfold speedSq; positivity) (Ne.symm h)
    have hx : x^2 ≤ speedSq x y := by unfold speedSq; linarith only [sq_nonneg y]
    have hy : y^2 ≤ speedSq x y := by unfold speedSq; linarith only [sq_nonneg x]
    have he : auxProfile x y ^ 2+scalarProfile x y ^ 2=x^2*y^4/speedSq x y := by
      unfold auxProfile scalarProfile
      field_simp [h]
      unfold speedSq
      ring
    rw [he]
    calc
      _ ≤ y^4 := (div_le_iff₀ hS).2 (by
        have hh := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ y^4)
        simpa [mul_comm] using hh)
      _ ≤ _ := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg y) hy 2


/-- The base bend has norm at most one, and every apex join has horizontal
length at least 1/4. The same ratio permits every fan recipe. -/
theorem fan_ratio_four {t q h : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hq : q ≤ 4) (hh : 1/4 ≤ h) :
    t*(1-t)*q ≤ 4*h := by
  have hb := mul_le_mul_of_nonneg_left hq (mul_nonneg ht (sub_nonneg.mpr ht₁))
  nlinarith only [hb, hh, sq_nonneg (2*t-1)]


/-- The deficit of an apex displacement is quadratic in the displacement
of its base foot from the matching foot at `-b`. -/
theorem apex_defect_bound {b x c s m : ℝ} (hb : 0 < b)
    (hn : c^2+s^2=1) (hd : c^2-s^2=m) (hc : 2*c*s=m) (hm : m^2=1/2) :
    scalarQuad (s^2) (-c*x+s*b) (s*x+c*b)-
      scalarProfile (-c*x+s*b) (s*x+c*b) ≤ (x+b)^2/2 := by
  have hS : speedSq (-c*x+s*b) (s*x+c*b)=x^2+b^2 := by
    unfold speedSq
    linear_combination (x^2+b^2)*hn
  have hline : s^2*(x^2+b^2)-(s*x+c*b)^2 = -m*b*(x+b) := by
    linear_combination -b^2*hd-b*x*hc
  have h := scalar_defect (s^2) (-c*x+s*b) (s*x+c*b)
  rw [hS, hline] at h
  have he : (-m*b*(x+b))^2 = b^2*((x+b)^2/2) := by
    linear_combination (b^2*(x+b)^2)*hm
  rw [he] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0<x^2+b^2)
  have hnon := mul_nonneg (sq_nonneg x) (show 0 ≤ (x+b)^2/2 by positivity)
  nlinarith only [h, hnon]

/-- The vanishing leaf variance cancels the inverse distance fraction from
the apex. The right side is D squared times the squared line distance. -/
theorem variance_times_deficit {V δ D ρ x b : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hvar : V ≤ D^2*ρ) (hfan : δ ≤ ρ*(1-ρ)*(x+b)^2/2) :
    V*δ ≤ D^2*(ρ*(x+b))^2/2 := by
  calc
    _ ≤ (D^2*ρ)*(ρ*(1-ρ)*(x+b)^2/2) :=
      mul_le_mul hvar hfan hδ (by positivity)
    _ = (1-ρ)*(D^2*(ρ*(x+b))^2/2) := by ring
    _ ≤ _ := by nlinarith only [
      mul_nonneg hρ (show 0 ≤ D^2*(ρ*(x+b))^2/2 by positivity)]

/-- The tilt pays for the square root of the variance times the gap to the
quadratic cap. No square-root loss in the scalar deficit of a lift remains. -/
theorem tilted_value_from_tube {V U h z t b b₀ : ℝ}
    (hV : 0 ≤ V) (hU : h ≤ U) (hz : z ≤ h)
    (htube : 4*(b-b₀)^2 ≤ V*(U-z)) :
    z+t*b ≤ h+t*b₀+|t| * √(V*(U-h))/2+V*t^2/16 := by
  have ha : 0 ≤ V*(U-h) := mul_nonneg hV (sub_nonneg.mpr hU)
  have hb : 0 ≤ V*(h-z) := mul_nonneg hV (sub_nonneg.mpr hz)
  have hconc : √(V*(U-z)) ≤ √(V*(U-h))+√(V*(h-z)) := by
    apply Real.sqrt_le_iff.2
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg (V*(U-h))) (Real.sqrt_nonneg (V*(h-z)))]
  have hs : 2*|b-b₀| ≤ √(V*(U-z)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs]
    norm_num
    exact htube
  have habs := mul_le_mul_of_nonneg_left (hs.trans hconc) (abs_nonneg t)
  have hh : t*(b-b₀) ≤ |t| * |b-b₀| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hYoung : |t| * √(V*(h-z))/2 ≤ h-z+V*t^2/16 := by
    rw [Real.sqrt_mul hV]
    have hsq := sq_nonneg (√(h-z)-|t| * √V/4)
    have hη := sub_nonneg.mpr hz
    ring_nf at hsq
    rw [Real.sq_sqrt hη, Real.sq_sqrt hV, sq_abs] at hsq
    nlinarith only [hsq]
  linarith only [habs, hh, hYoung]

/-- The geometric defect bound gives the claimed linear cost in the
distance to the fan line, with a uniform quadratic tilt remainder. -/
theorem fan_tilt_bound {D s V U h z t b b₀ : ℝ}
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hU : h ≤ U) (hz : z ≤ h)
    (hcap : V*(U-h) ≤ D^2*s^2) (hvariance : V ≤ D^2)
    (htube : 4*(b-b₀)^2 ≤ V*(U-z)) :
    z+t*b ≤ h+t*b₀+|t| * D*|s| /2+D^2*t^2/16 := by
  have hs : √(V*(U-h)) ≤ D*|s| := by
    apply Real.sqrt_le_iff.2
    refine ⟨mul_nonneg hD (abs_nonneg _), ?_⟩
    rw [mul_pow, sq_abs]
    exact hcap
  have h₁ := mul_le_mul_of_nonneg_left hs (abs_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_right hvariance (sq_nonneg t)
  linarith only [tilted_value_from_tube (t := t) hV hU hz htube,h₁,h₂]


/-- An upper bound for the paired response from the cap estimate at the two
projections. The two signed tilts may optimize over different recipes. -/
theorem paired_response_upper {d D J q r bu bv hm hp gmm gmp gpm gpp : ℝ}
    (hd : 0 ≤ d)
    (hreference : |bv-bu| ≤ 2*J*d)
    (hgm : gmp ≤ hm+d*bu+d*D*q/2+D^2*d^2/16)
    (hgn : gmm ≤ hm-d*bu+d*D*q/2+D^2*d^2/16)
    (hgp : gpp ≤ hp+d*bv+d*D*r/2+D^2*d^2/16)
    (hgq : gpm ≤ hp-d*bv+d*D*r/2+D^2*d^2/16) :
    max (gpp+gmm) (gpm+gmp)-hm-hp ≤
      D*d*(q+r)/2+(2*J+D^2/8)*d^2 := by
  have hplus := mul_le_mul_of_nonneg_left ((le_abs_self (bv-bu)).trans hreference) hd
  have hminus := mul_le_mul_of_nonneg_left ((neg_le_abs (bv-bu)).trans hreference) hd
  rcases le_total (gpp+gmm) (gpm+gmp) with h | h
  · rw [max_eq_right h]
    nlinarith only [hgm, hgq, hminus]
  · rw [max_eq_left h]
    nlinarith only [hgn, hgp, hplus]

/-- The sum of the distances to the matching line at the two symmetric
endpoints is twice the larger of the center distance and normal movement. -/
theorem symmetric_line_distance (s r : ℝ) :
    |s+r|+|s-r| = 2*max |s| |r| := by
  rcases le_total 0 (s+r) with h₁ | h₁ <;> rcases le_total 0 (s-r) with h₂ | h₂
  · have hs : 0 ≤ s := by linarith only [h₁,h₂]
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg hs, max_eq_left
      (abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩)]
    ring
  · have hr : 0 ≤ r := by linarith only [h₁,h₂]
    rw [abs_of_nonneg h₁, abs_of_nonpos h₂, abs_of_nonneg hr, max_eq_right
      (abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩)]
    ring
  · have hr : r ≤ 0 := by linarith only [h₁,h₂]
    rw [abs_of_nonpos h₁, abs_of_nonneg h₂, abs_of_nonpos hr, max_eq_right
      (abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩)]
    ring
  · have hs : s ≤ 0 := by linarith only [h₁,h₂]
    rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos hs, max_eq_left
      (abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩)]
    ring

/-- A gain test above the fan response coefficient forces its separation
scale to be smaller than a multiple of the center's distance to the line. -/
theorem gain_scale_localization {D E d s r R T : ℝ}
    (hD : 0 ≤ D) (hd : 0 < d) (hn : |r| ≤ d) (hT : D < T)
    (hupper : R ≤ D*d*max |s| |r|+E*d^2)
    (hlower : (T+E)*d^2 < R) :
    T*d < D*|s| := by
  have hh : T*d < D*max |s| |r| := by
    apply (lt_of_mul_lt_mul_left ?_ hd.le)
    nlinarith only [hupper, hlower]
  rcases le_total |s| |r| with h | h
  · rw [max_eq_right h] at hh
    have hb := mul_le_mul_of_nonneg_left hn hD
    linarith only [hh, hb, mul_lt_mul_of_pos_right hT hd]
  · simpa only [max_eq_left h] using hh


/-- Numerical bounds for the two quadratic reference functions in the
thin triangle, using ∥∇ell_xy∥ = 17√2/16 and ∥u∥ ≤ 1. -/
theorem reference_lipschitz_budgets :
    (17*(√(2:ℝ))/16+1)/2 ≤ 3/2 ∧
    (√(2:ℝ)/4)*(17*(√(2:ℝ))/16+1) ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu : √(2:ℝ) ≤ 3/2 := by
    apply Real.sqrt_le_iff.2
    norm_num
  constructor <;> nlinarith only [hs, hu]


/-- A single strict linear budget in L is sufficient for the Euclidean
compatibility threshold at every small separation. -/
theorem below_compatibility_threshold {L K A C : ℝ}
    (hK : 0 ≤ K) (hLK : K ≤ L) (h : C < 2*(L-K-A)) :
    C < 2*(√(L^2-K^2)-A) := by
  have hroot : L-K ≤ √(L^2-K^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_nonneg hK (sub_nonneg.mpr hLK)])
  linarith only [h, hroot]

/-- One fixed L suffices for the entire strip of width d about the matched
fan line. The constant 9/2 is strictly below the contact threshold. -/
theorem strip_response_below {R d s r A K L : ℝ}
    (hd : 0 ≤ d) (hs : |s| ≤ d) (hr : |r| ≤ d)
    (hR : R ≤ 2*d*max |s| |r|+(5/2)*d^2)
    (hK : 0 ≤ K) (hL : K+4 ≤ L) (hA : A ≤ 3/2) :
    R ≤ (9/2)*d^2 ∧ (9/2 : ℝ) < 2*(√(L^2-K^2)-A) := by
  refine ⟨?_, below_compatibility_threshold hK (by linarith only [hL]) ?_⟩
  · have h := mul_le_mul_of_nonneg_left (max_le hs hr) (by positivity : 0 ≤ 2*d)
    nlinarith only [h, hR]
  · linarith only [hL, hA]

end

end KKM.SprayAngularFanBound

#print axioms KKM.SprayAngularFanBound.base_defect
#print axioms KKM.SprayAngularFanBound.apex_defect_bound
#print axioms KKM.SprayAngularFanBound.variance_times_deficit
#print axioms KKM.SprayAngularFanBound.tilted_value_from_tube
#print axioms KKM.SprayAngularFanBound.paired_response_upper
#print axioms KKM.SprayAngularFanBound.below_compatibility_threshold
#print axioms KKM.SprayAngularFanBound.symmetric_line_distance
#print axioms KKM.SprayAngularFanBound.gain_scale_localization
#print axioms KKM.SprayAngularFanBound.fan_tilt_bound
#print axioms KKM.SprayAngularFanBound.reference_lipschitz_budgets
#print axioms KKM.SprayAngularFanBound.profile_norm_sq_bound
#print axioms KKM.SprayAngularFanBound.strip_response_below
#print axioms KKM.SprayAngularFanBound.fan_ratio_four
