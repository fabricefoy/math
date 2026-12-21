import ComplexHyperbolicSignedContact

open Set Filter Complex
open scoped Topology ComplexConjugate

namespace KKM.ComplexInwardProjectionAlgebra

noncomputable section

abbrev V := Fin 2 → ℂ

def denominator (z : V) : ℝ :=
  ‖(1 : ℂ) - (z 0)^2 - (z 1)^2‖ + ((1 : ℂ) - (z 0)^2 - (z 1)^2).re

def slope (z : V) : ℝ := ((1 : ℂ) - (z 0)^2 - (z 1)^2).im / denominator z

def projection (z : V) (i : Fin 2) : ℝ := (z i).re + slope z * (z i).im

def InBall (z : V) : Prop := normSq (z 0) + normSq (z 1) < 1

private theorem real_denominator (z : V) :
    ((1 : ℂ) - (z 0)^2 - (z 1)^2).re =
       1 - (z 0).re^2 - (z 1).re^2 + (z 0).im^2 + (z 1).im^2 := by
  simp only [pow_two,sub_re,one_re,mul_re]
  ring

theorem denominator_gt (z : V) (hz : InBall z) :
    2*((z 0).im^2 + (z 1).im^2) < denominator z := by
  have h := Complex.re_le_norm ((1 : ℂ) - (z 0)^2 - (z 1)^2)
  rw [real_denominator] at h
  change Complex.normSq (z 0) + Complex.normSq (z 1) < 1 at hz
  simp only [Complex.normSq_apply] at hz
  unfold denominator
  rw [real_denominator]
  nlinarith [sq_nonneg (z 0).im,sq_nonneg (z 1).im]

theorem denominator_pos (z : V) (hz : InBall z) : 0 < denominator z :=
  lt_of_le_of_lt (by positivity) (denominator_gt z hz)

theorem slope_mul_denominator (z : V) (hz : InBall z) :
    slope z * denominator z = -2*((z 0).re*(z 0).im + (z 1).re*(z 1).im) := by
  rw [slope,div_mul_cancel₀ _ (denominator_pos z hz).ne']
  simp only [pow_two,sub_im,one_im,mul_im]
  ring

theorem projection_zero_iff (z : V) (hz : InBall z) :
    projection z = 0 ↔ (z 0).re = 0 ∧ (z 1).re = 0 := by
  constructor
  · intro h
    have h₀ : (z 0).re = -slope z * (z 0).im := by
      have h' := congrFun h 0
      change (z 0).re + slope z * (z 0).im = 0 at h'
      linarith
    have h₁ : (z 1).re = -slope z * (z 1).im := by
      have h' := congrFun h 1
      change (z 1).re + slope z * (z 1).im = 0 at h'
      linarith
    have hh := slope_mul_denominator z hz
    rw [h₀,h₁] at hh
    have hp : slope z * (denominator z - 2*((z 0).im^2 + (z 1).im^2)) = 0 := by
      linear_combination hh
    have hs := (mul_eq_zero.mp hp).resolve_right (sub_pos.mpr (denominator_gt z hz)).ne'
    simpa [hs] using And.intro h₀ h₁
  · rintro ⟨h₀,h₁⟩
    have h := slope_mul_denominator z hz
    rw [h₀,h₁] at h
    have hs : slope z = 0 := (mul_eq_zero.mp (by simpa using h)).resolve_right (denominator_pos z hz).ne'
    funext i
    fin_cases i <;> simp [projection,hs,h₀,h₁]

theorem support_components {z : V} (hz : InBall z) (hre : (z 0).re = 0)
    (hproj : projection z 0 < 0) :
    (z 0).im ≠ 0 ∧ (z 1).re ≠ 0 ∧ (z 1).im ≠ 0 := by
  have hm : slope z * (z 0).im < 0 := by simpa [projection,hre] using hproj
  have hn : slope z ≠ 0 := fun h => by simp [h] at hm
  have hs := slope_mul_denominator z hz
  rw [hre,zero_mul,zero_add] at hs
  have h₀ : (z 0).im ≠ 0 := fun h => by simp [h] at hm
  have h₁ : (z 1).re ≠ 0 := by
    intro h
    simp only [h,zero_mul,mul_zero,neg_zero] at hs
    exact (mul_ne_zero hn (denominator_pos z hz).ne') hs
  have h₂ : (z 1).im ≠ 0 := by
    intro h
    simp only [h,zero_mul,mul_zero,neg_zero] at hs
    exact (mul_ne_zero hn (denominator_pos z hz).ne') hs
  exact ⟨h₀,h₁,h₂⟩

private theorem slope_continuousAt_zero : ContinuousAt slope (0 : V) := by
  unfold slope denominator
  fun_prop (disch := norm_num)

theorem real_support_of_projection {Q : Set V}
    (hradial : ∀ z ∈ Q, ∀ t : ℝ, 0 < t → t < 1 → (t : ℂ) • z ∈ Q)
    (hs : ∀ z ∈ Q, projection z 0 ≤ 0) : ∀ z ∈ Q, (z 0).re ≤ 0 := by
  intro z hz
  have hc : ContinuousAt (fun t : ℝ => slope ((t : ℂ) • z)) 0 := by
    apply slope_continuousAt_zero.comp_of_eq _ (by simp)
    fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, (z 0).re + slope ((t : ℂ) • z) * (z 0).im ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    have htpos : 0 < t := ht
    have he := hs _ (hradial z hz t htpos ht')
    unfold projection at he
    simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add] at he
    apply nonpos_of_mul_nonpos_right _ htpos
    convert he using 1
    ring
  have ht := hc.const_mul (z 0).im
  have hlim : ContinuousAt (fun t : ℝ => (z 0).re + slope ((t : ℂ) • z) * (z 0).im) 0 :=
    continuousAt_const.add (hc.mul continuousAt_const)
  simpa only [Complex.ofReal_zero,zero_smul,slope,Pi.zero_apply,pow_two,mul_zero,sub_zero,
    one_im,zero_div,zero_mul,add_zero] using
    le_of_tendsto (hlim.tendsto.mono_left nhdsWithin_le_nhds) hh

/-- The signed contact excludes a nonzero imaginary fiber. The
phase inequality is the first variation of the hyperbolic join. -/
theorem zero_fiber_of_inward_contact {Q : Set V}
    (hunit : ∀ z ∈ Q, InBall z) (h₀ : (0 : V) ∈ Q)
    (hradial : ∀ z ∈ Q, ∀ t : ℝ, 0 < t → t < 1 → (t : ℂ) • z ∈ Q)
    (hconj : ∀ z ∈ Q, (fun i => conj (z i)) ∈ Q)
    (hs : ∀ z ∈ Q, projection z 0 ≤ 0)
    (hphase : ∀ z ∈ Q, ∀ w ∈ Q, (z 0).re = 0 →
      (((1 : ℂ) - (z 0 * conj (w 0) + z 1 * conj (w 1))) * (w 0 - z 0)).re ≤ 0)
    (hsegment : ∀ z ∈ Q, ∀ w ∈ Q,
      (z 0 * conj (w 0) + z 1 * conj (w 1)).im = 0 →
      ∀ t : ℝ, 0 < t → t < 1 → ((1-t : ℝ) : ℂ) • z + (t : ℂ) • w ∈ Q)
    {z : V} (hz : z ∈ Q) (hrez : (z 0).re = 0) (hpz : projection z 0 < 0) :
    {w ∈ Q | projection w = 0} = {0} := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hw₀⟩ := hw
    have hws := (projection_zero_iff w (hunit _ hw)).mp hw₀
    have hwneg : -w ∈ Q := by
      have he : (fun i => conj (w i)) = -w := by
        funext i
        apply Complex.ext
        · fin_cases i <;> simp [hws.1,hws.2]
        · simp
      rw [← he]
      exact hconj w hw
    have hsmall : ∀ t : ℝ, |t| < 1 → (t : ℂ) • w ∈ Q := by
      intro t ht
      rcases lt_trichotomy t 0 with hn | rfl | hp
      · have hh := hradial _ hwneg (-t) (neg_pos.mpr hn) (by rwa [abs_of_neg hn] at ht)
        simpa [ofReal_neg,neg_smul,smul_neg] using hh
      · simpa using h₀
      · exact hradial _ hw t hp ((le_abs_self t).trans_lt ht)
    have ⟨hη,hξ,hζ⟩ := support_components (hunit _ hz) hrez hpz
    let F := fun t : ℝ => -t * ((z 1).re * (w 1).im) * (t * (w 0).im - (z 0).im)
    have hF : HasDerivAt F ((z 1).re * (w 1).im * (z 0).im) 0 := by
      unfold F
      convert (((hasDerivAt_id (0 : ℝ)).neg.mul_const ((z 1).re * (w 1).im)).mul
        (((hasDerivAt_id (0 : ℝ)).mul_const (w 0).im).sub_const (z 0).im)) using 1
      simp
    have hmax : IsLocalMax F 0 := by
      apply Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
      intro t ht
      have ht' : |t| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
      have hh := hphase z hz ((t : ℂ) • w) (hsmall t ht') hrez
      simp only [Pi.smul_apply,smul_eq_mul,mul_re,mul_im,conj_re,conj_im,ofReal_re,
        ofReal_im,map_mul,conj_ofReal,add_im,hws.1,hws.2,hrez,sub_re,sub_im,one_im,one_re,zero_mul,mul_zero,
        zero_add,sub_zero,add_zero,zero_sub] at hh
      change F t ≤ F 0
      unfold F
      rw [neg_zero,zero_mul,zero_mul]
      convert hh using 1 <;> ring
    have hz' := hmax.hasDerivAt_eq_zero hF
    have hw₁ : (w 1).im = 0 := by
      have hh := (mul_eq_zero.mp hz').resolve_right hη
      exact (mul_eq_zero.mp hh).resolve_left hξ
    have hw₁' : w 1 = 0 := Complex.ext hws.2 hw₁
    classical
    by_contra hne
    have hω : (w 0).im ≠ 0 := by
      intro h
      apply hne
      apply mem_singleton_iff.mpr
      funext i
      fin_cases i
      · exact Complex.ext hws.1 h
      · exact hw₁'
    let σ := -((z 1).re * (z 1).im)
    have hσ : σ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hξ hζ)
    let τ := if 0 < σ * (w 0).im then (1 / 2 : ℝ) else -1 / 2
    have hτ : |τ| < 1 := by
      by_cases h : 0 < σ * (w 0).im <;> norm_num [τ,h,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    let b := (τ : ℂ) • w
    have hb : b ∈ Q := hsmall τ hτ
    have hb₁ : b 1 = 0 := by simp [b,hw₁']
    have hb₀ : (b 0).re = 0 := by simp [b,mul_re,hws.1]
    have hbsgn : 0 < σ * (b 0).im := by
      simp only [b,Pi.smul_apply,smul_eq_mul,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
      by_cases h : 0 < σ * (w 0).im
      · have ht : τ = 1/2 := if_pos h
        rw [ht,← mul_left_comm]
        exact mul_pos (by norm_num) h
      · have ht : τ = -1/2 := if_neg h
        rw [ht,← mul_left_comm]
        exact mul_pos_of_neg_of_neg (by norm_num)
          (lt_of_le_of_ne (le_of_not_gt h) (mul_ne_zero hσ hω))
    have him : (b 0 * conj (z 0) + b 1 * conj (z 1)).im = 0 := by
      simp [hb₁,mul_im,conj_im,hb₀,hrez]
    let γ := fun t : ℝ => ((1-t : ℝ) : ℂ) • b + (t : ℂ) • z
    have hγ (t : ℝ) (ht : 0 < t) (ht' : t < 1) : γ t ∈ Q :=
      hsegment b hb z hz him t ht ht'
    have hre (t : ℝ) : (γ t 0).re = 0 := by simp [γ,add_re,mul_re,hb₀,hrez]
    have h₁re (t : ℝ) : (γ t 1).re = t * (z 1).re := by simp [γ,hb₁,mul_re]
    have h₁im (t : ℝ) : (γ t 1).im = t * (z 1).im := by simp [γ,hb₁,mul_im]
    have hγim : ContinuousAt (fun t : ℝ => σ * (γ t 0).im) 0 := by
      unfold γ
      fun_prop
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < σ * (γ t 0).im := by
      apply hγim.tendsto (Ioi_mem_nhds _)
      simpa [γ] using hbsgn
    have hx : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
        (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t htpos ht₁ ht
      have ht₀ : 0 < t := ht
      have hq := hs _ (hγ t ht₀ ht₁)
      have hden := denominator_pos _ (hunit _ (hγ t ht₀ ht₁))
      rw [projection,hre,zero_add] at hq
      have hmul := mul_nonpos_of_nonpos_of_nonneg hq hden.le
      have he := slope_mul_denominator _ (hunit _ (hγ t ht₀ ht₁))
      rw [hre,zero_mul,zero_add,h₁re,h₁im] at he
      have he' : slope (γ t) * (γ t 0).im * denominator (γ t) =
          (2*t^2) * (σ * (γ t 0).im) := by
        rw [mul_right_comm,he]
        dsimp [σ]
        ring
      rw [he'] at hmul
      exact (not_lt_of_ge hmul) (mul_pos (by positivity) htpos)
    obtain ⟨_,hfalse⟩ := hx.exists
    exact hfalse
  · intro hw
    have he := mem_singleton_iff.mp hw
    subst w
    exact ⟨h₀,(projection_zero_iff 0 (hunit 0 h₀)).mpr (by simp)⟩

#print axioms zero_fiber_of_inward_contact
#print axioms projection_zero_iff
#print axioms support_components
#print axioms real_support_of_projection

end

end KKM.ComplexInwardProjectionAlgebra
