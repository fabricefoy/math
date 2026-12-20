import MatrixPowerMeanCurvature
import Mathlib.Analysis.Convex.Deriv

/-! Continuous hyperbolic interpolation weights and the scalar comparison
that provides a height barrier uniformly through all hull stages. -/

open Filter Set
open scoped Topology

namespace KKM.MatrixPowerMeanWeights

noncomputable section

/-- The zero-length branch is the continuous extension of the ratio. -/
def weight (d t : ℝ) : ℝ := if d = 0 then t else Real.sinh (d*t)/Real.sinh d

@[simp] theorem weight_zero_length (t : ℝ) : weight 0 t = t := by simp [weight]
@[simp] theorem weight_left (d : ℝ) : weight d 0 = 0 := by simp [weight]
@[simp] theorem weight_right (d : ℝ) : weight d 1 = 1 := by
  by_cases hd : d = 0 <;> simp [weight, hd, Real.sinh_ne_zero]

theorem weight_neg (d t : ℝ) : weight (-d) t = weight d t := by simp [weight,neg_mul]

theorem weight_abs (d t : ℝ) : weight |d| t = weight d t := by
  rcases le_total 0 d with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, *, weight_neg]

theorem continuous_weight (t : ℝ) : Continuous (fun d => weight d t) := by
  rw [continuous_iff_continuousAt]
  intro d
  by_cases hd : d = 0
  · subst d
    let slopeAtZero (a : ℝ) (d : ℝ) := Real.sinh (d*a)/d
    have hlim (a : ℝ) : Tendsto (slopeAtZero a) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
      have h := ((Real.hasDerivAt_sinh (0*a)).comp 0 ((hasDerivAt_id (0:ℝ)).mul_const a))
      have hn : HasDerivAt (Real.sinh ∘ fun x : ℝ => x*a) a 0 := by
        simpa only [mul_one, zero_mul, Real.cosh_zero, one_mul] using h
      have hh := hasDerivAt_iff_tendsto_slope.mp hn
      have he : slope (Real.sinh ∘ fun x : ℝ => x*a) 0 = slopeAtZero a := by
        funext w
        simp [slope_def_field, slopeAtZero, Function.comp_def]
      simpa only [he, mul_one, zero_mul, Real.cosh_zero, one_mul] using hh
    have hratio := (hlim t).div (hlim 1) one_ne_zero
    change Tendsto (fun d => slopeAtZero t d / slopeAtZero 1 d) (𝓝[≠] (0:ℝ)) (𝓝 (t/1)) at hratio
    rw [div_one] at hratio
    rw [ContinuousAt, show 𝓝 (0:ℝ) = 𝓝[≠] (0:ℝ) ⊔ pure 0 from
      (nhdsNE_sup_pure 0).symm, tendsto_sup]
    refine ⟨?_, by simpa using tendsto_pure_nhds (fun d => weight d t) (0:ℝ)⟩
    rw [weight_zero_length]
    apply hratio.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    simp [weight,hn,slopeAtZero,div_div_div_cancel_right₀ hn]
  · have ht : ContinuousAt (fun x : ℝ => Real.sinh (x*t)/Real.sinh x) d :=
      (Real.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousAt.div
        Real.continuous_sinh.continuousAt (Real.sinh_ne_zero.mpr hd)
    have he : (fun x => weight x t) =ᶠ[𝓝 d] fun x => Real.sinh (x*t)/Real.sinh x := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show d ∈ {0}ᶜ from hd)] with x hx
      exact if_neg (show x ≠ 0 from hx)
    exact ht.congr he.symm

theorem weight_nonneg {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) : 0 ≤ weight d t := by
  by_cases h : d=0
  · simpa [h] using ht
  · rw [weight, if_neg h]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hd ht))
      (Real.sinh_nonneg_iff.mpr hd)

theorem weight_pos {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) : 0 < weight d t := by
  rcases hd.eq_or_lt with rfl | hd
  · simpa using ht
  · rw [weight,if_neg hd.ne']
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hd ht)) (Real.sinh_pos_iff.mpr hd)

private def weightDeriv (d t : ℝ) : ℝ :=
  if d = 0 then 1 else d*Real.cosh (d*t)/Real.sinh d

theorem hasDerivAt_weight (d t : ℝ) :
    HasDerivAt (weight d) (weightDeriv d t) t := by
  by_cases hd : d = 0
  · subst d
    rw [show weight 0 = id from funext weight_zero_length]
    simpa [weightDeriv] using hasDerivAt_id t
  · have h := ((Real.hasDerivAt_sinh (d*t)).comp t ((hasDerivAt_id t).const_mul d)).div_const
      (Real.sinh d)
    simpa [show weight d = _ from funext fun x => if_neg hd,weightDeriv,hd,Function.comp_def,id_eq,mul_comm] using h

private theorem hasDerivAt_weightDeriv (d t : ℝ) :
    HasDerivAt (weightDeriv d) (d^2*weight d t) t := by
  by_cases hd : d = 0
  · subst d
    simpa [show weightDeriv 0 = (fun _ => 1) by funext x; simp [weightDeriv]] using hasDerivAt_const t (1:ℝ)
  · have h := (((Real.hasDerivAt_cosh (d*t)).comp t ((hasDerivAt_id t).const_mul d)).const_mul d).div_const
      (Real.sinh d)
    rw [show weightDeriv d = _ from funext fun x => if_neg hd]
    convert h using 1
    simp [weight,hd,Function.comp_def,id_eq]
    ring

theorem hasDerivAt_deriv_weight (d t : ℝ) :
    HasDerivAt (deriv (weight d)) (d^2*weight d t) t := by
  rw [show deriv (weight d) = weightDeriv d from funext fun x => (hasDerivAt_weight d x).deriv]
  exact hasDerivAt_weightDeriv d t

/-- Increasing the nonnegative rate decreases each interior weight.
A negative minimum of their difference would have negative second
derivative, by the scalar equations. -/
theorem weight_antitone {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    weight b t ≤ weight a t := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  let f := fun x => weight a x - weight b x
  let f' := fun x => weightDeriv a x - weightDeriv b x
  have hf (x : ℝ) : HasDerivAt f (f' x) x :=
    (hasDerivAt_weight a x).sub (hasDerivAt_weight b x)
  have hf' (x : ℝ) : HasDerivAt f' (a^2*weight a x-b^2*weight b x) x :=
    (hasDerivAt_weightDeriv a x).sub (hasDerivAt_weightDeriv b x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  by_contra! h
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ hc.continuousOn
  have hm' : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y := fun y hy => hm hy
  have hneg : f x < 0 := lt_of_le_of_lt (hm' t ht) (sub_neg.mpr h)
  have hx' : x ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩ <;>
      intro he
    · have he' : x = 0 := he.symm
      simp [f, he'] at hneg
    · simp [f, he] at hneg
  have hb : 0 < b := ha.trans_lt hab
  have hsecond : a^2*weight a x-b^2*weight b x < 0 := by
    have hn := weight_nonneg ha hx'.1.le
    have hp := weight_pos hb.le hx'.1
    have hsq : 0 < b^2-a^2 := by nlinarith
    dsimp [f] at hneg
    nlinarith [mul_pos hsq hp, mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hneg.le)]
  have hdf : deriv f = f' := funext fun y => (hf y).deriv
  have hcont : Continuous (fun y => a^2*weight a y-b^2*weight b y) :=
    continuous_iff_continuousAt.mpr fun y =>
      ((hasDerivAt_weight a y).const_mul (a^2) |>.sub
        ((hasDerivAt_weight b y).const_mul (b^2))).continuousAt
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 ∧ a^2*weight a y-b^2*weight b y < 0 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hx'.1 hx'.2).and
      (hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hsecond))
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  let l := x-r/2
  let u := x+r/2
  have hlam (y : ℝ) (hy : y ∈ Icc l u) :
      y ∈ Ioo (0:ℝ) 1 ∧ a^2*weight a y-b^2*weight b y < 0 := by
    apply hrN
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [l,u] at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hconc := strictConcaveOn_of_deriv2_neg (convex_Icc l u) (f := f) hc.continuousOn
    (fun y hy => by
      change deriv (deriv f) y < 0
      rw [hdf,(hf' y).deriv]
      exact (hlam y (interior_subset hy)).2)
  have hlu : l < u := by dsimp [l,u]; linarith
  have hl := left_mem_Icc.mpr hlu.le
  have hu := right_mem_Icc.mpr hlu.le
  have hs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :=
    hconc.2 hl hu hlu.ne ha hb hab
  have hmid := hs (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1/2:ℝ)*l+(1/2:ℝ)*u = x by dsimp [l,u]; ring] at hmid
  have h1 := hm' l ⟨(hlam l hl).1.1.le,(hlam l hl).1.2.le⟩
  have h2 := hm' u ⟨(hlam u hu).1.1.le,(hlam u hu).1.2.le⟩
  have hc' : f x ≤ (1/2:ℝ)*f l + (1/2:ℝ)*f u := calc
    f x = (1/2:ℝ)*f x+(1/2:ℝ)*f x := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by norm_num))
  exact (not_lt_of_ge hc') hmid

theorem weight_le_fraction {d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1) :
    weight d t ≤ t := by simpa using weight_antitone (a := 0) le_rfl hd ht

theorem weight_lt_fraction {d t : ℝ} (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) :
    weight d t < t := by
  have hc : Continuous (weight d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_weight d x).continuousAt
  have hcv : StrictConvexOn ℝ (Icc (0:ℝ) 1) (weight d) :=
    strictConvexOn_of_deriv2_pos (convex_Icc _ _) hc.continuousOn (fun x hx => by
      change 0 < deriv (deriv (weight d)) x
      rw [(hasDerivAt_deriv_weight d x).deriv,interior_Icc] at *
      exact mul_pos (sq_pos_of_pos hd) (weight_pos hd.le hx.1))
  have hi := hcv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, weight_left, weight_right] using hi

theorem exp_interpolate (d t : ℝ) :
    weight d (1-t) + weight d t * Real.exp d = Real.exp (d*t) := by
  by_cases hd : d = 0
  · subst d
    simp
  · simp only [weight, if_neg hd]
    have he : Real.sinh (d*(1-t)) + Real.sinh (d*t)*Real.exp d =
        Real.exp (d*t)*Real.sinh d := by
      rw [show d*(1-t)=d-d*t by ring, Real.sinh_sub, ← Real.cosh_add_sinh d,
        ← Real.cosh_add_sinh (d*t)]
      ring
    field_simp [Real.sinh_ne_zero.mpr hd]
    linarith only [he]

end
end KKM.MatrixPowerMeanWeights
