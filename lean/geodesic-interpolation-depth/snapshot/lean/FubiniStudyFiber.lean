import FubiniStudyReflected
import FubiniStudyMirror

/-! The real mirror and the obstruction to a nontrivial fiber at a
supporting point of the reflected projective hull. -/

open Filter Set
open scoped InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mirror_frame_lift (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ)
    (ha : 0 < (mirrorDenominator z₁ z₂).re) :
    let a := mirrorDenominator z₁ z₂
    (‖a‖ : ℂ) • frameLift F z₁ z₂ + a • frameLift F (star z₁) (star z₂) =
      ((‖a‖ : ℂ)+a) • frameLift F ((mirrorCoordinates z₁ z₂).1 : ℂ) ((mirrorCoordinates z₁ z₂).2 : ℂ) := by
  let a := mirrorDenominator z₁ z₂
  let D := (‖a‖ : ℂ)+a
  have hD₀ : 0 < ‖a‖+a.re := add_pos_of_nonneg_of_pos (norm_nonneg _) ha
  have hD : D ≠ 0 := by
    intro he
    apply hD₀.ne'
    simpa [D,Complex.add_re] using congrArg Complex.re he
  have h₁ : ((‖a‖ : ℂ)*z₁+a*star z₁) = D*((mirrorCoordinates z₁ z₂).1 : ℂ) := by
    rw [mul_comm D]
    exact (div_eq_iff hD).mp (mirror_coordinate_formula a z₁ hD₀)
  have h₂ : ((‖a‖ : ℂ)*z₂+a*star z₂) = D*((mirrorCoordinates z₁ z₂).2 : ℂ) := by
    rw [mul_comm D]
    exact (div_eq_iff hD).mp (mirror_coordinate_formula a z₂ hD₀)
  change (‖a‖ : ℂ) • frameLift F z₁ z₂ + a • frameLift F (star z₁) (star z₂) =
      D • frameLift F ((mirrorCoordinates z₁ z₂).1 : ℂ) ((mirrorCoordinates z₁ z₂).2 : ℂ)
  simp only [frameLift,smul_add,smul_smul,← h₁,← h₂,D,add_smul]
  abel

/-- The real mirror is obtained by a phase-aligned join of a ray and
its conjugate in a real homogeneous frame. -/
theorem mirror_frame_mem {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E) {z₁ z₂ : ℂ}
    (hz : framePoint F z₁ z₂ ∈ Q) (hzc : framePoint F (star z₁) (star z₂) ∈ Q)
    (ha : 0 < (mirrorDenominator z₁ z₂).re) :
    framePoint F ((mirrorCoordinates z₁ z₂).1 : ℂ) ((mirrorCoordinates z₁ z₂).2 : ℂ) ∈ Q := by
  let a := mirrorDenominator z₁ z₂
  let D := (‖a‖ : ℂ)+a
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr (fun he => ha.ne' (by simp [← show a = mirrorDenominator z₁ z₂ from rfl,he]))
  have hD₀ : 0 < ‖a‖+a.re := add_pos ha₀ ha
  have hD : D ≠ 0 := by
    intro he
    apply hD₀.ne'
    simpa [D,Complex.add_re] using congrArg Complex.re he
  by_cases he : framePoint F z₁ z₂ = framePoint F (star z₁) (star z₂)
  · obtain ⟨h₁,h₂⟩ := framePoint_injective F he
    have hz₁ : z₁.im = 0 := by
      have h := congrArg Complex.im h₁
      simp only [Complex.star_def,Complex.conj_im] at h
      linarith
    have hz₂ : z₂.im = 0 := by
      have h := congrArg Complex.im h₂
      simp only [Complex.star_def,Complex.conj_im] at h
      linarith
    have he₁ : ((mirrorCoordinates z₁ z₂).1 : ℂ) = z₁ := by
      apply Complex.ext <;> simp [mirrorCoordinates,hz₁]
    have he₂ : ((mirrorCoordinates z₁ z₂).2 : ℂ) = z₂ := by
      apply Complex.ext <;> simp [mirrorCoordinates,hz₂]
    rwa [he₁,he₂]
  have hpair : ⟪frameLift F z₁ z₂,frameLift F (star z₁) (star z₂)⟫_ℂ = star a := by
    rw [frameLift_inner]
    simp only [a,mirrorDenominator,star_add,star_one,star_pow,pow_two,star_mul]
  have hm := raw_mix_inRays hQ (frameLift_ne_zero F z₁ z₂)
    (frameLift_ne_zero F (star z₁) (star z₂)) hz hzc he
    (hpair.trans_ne (fun h => (norm_pos_iff.mp ha₀) (by simpa using congrArg star h))) ha₀
  rw [hpair,star_star] at hm
  rw [mirror_frame_lift F z₁ z₂ ha] at hm
  exact (frameLift_mem F _ _).mp ((inRays_smul hD).mp hm)

private theorem basis_pair (F : OrthonormalBasis (Fin 3) ℂ E) (i j : Fin 3) :
    ⟪F i,F j⟫_ℂ = if i = j then 1 else 0 := (orthonormal_iff_ite.mp F.orthonormal) i j

private noncomputable def imaginaryDirection (F : OrthonormalBasis (Fin 3) ℂ E) (u v : ℝ) : E :=
  (((u : ℂ)*Complex.I) • F 1 + ((v : ℂ)*Complex.I) • F 2)

private theorem imaginaryDirection_x (F : OrthonormalBasis (Fin 3) ℂ E) (u v : ℝ) :
    ⟪F 0,imaginaryDirection F u v⟫_ℂ = 0 := by
  norm_num [imaginaryDirection,inner_add_right,inner_smul_right,basis_pair,show (0 : Fin 3) ≠ 2 by decide]

private theorem imaginaryDirection_A (F : OrthonormalBasis (Fin 3) ℂ E) (u v : ℝ) :
    ⟪imaginaryDirection F u v,F 1⟫_ℂ = -(u : ℂ)*Complex.I := by
  simp only [imaginaryDirection,inner_add_left,inner_smul_left,basis_pair,star_mul,
    Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  norm_num [show (2 : Fin 3) ≠ 1 by decide]

/-- A tight chart point projecting strictly below the support line
forces the direction of every two-sided imaginary fiber to lie in the
first coordinate axis. This is the Hopf transport derivative applied
to an actual chord. -/
theorem imaginary_fiber_axis {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E) {u v : ℝ}
    (hW : ‖imaginaryDirection F u v‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hZ : let x := frameUnit F 0
          let w : UnitLift E := ⟨imaginaryDirection F u v,hW⟩
          ∀ t ∈ Icc (-ε) ε, ray (circleLift x w (imaginaryDirection_x F u v) t) ∈ Q)
    (hS : Supports Q (F 0) (F 1))
    {z₁ z₂ : ℂ} (hz : framePoint F z₁ z₂ ∈ Q) (hreal : z₁.re = 0)
    (ha : 0 < (mirrorDenominator z₁ z₂).re) (hbelow : (mirrorCoordinates z₁ z₂).1 < 0) :
    v = 0 := by
  let x := frameUnit F 0
  let w : UnitLift E := ⟨imaginaryDirection F u v,hW⟩
  let P := F 1 + ((u : ℂ)*Complex.I) • (w : E)
  let Y := frameLift F z₁ z₂
  have hxw : ⟪(x : E),(w : E)⟫_ℂ = 0 := imaginaryDirection_x F u v
  have hxP : ⟪(x : E),P⟫_ℂ = 0 := by
    rw [show (x : E) = F 0 from rfl]
    have h : ⟪F 0,F 1⟫_ℂ = 0 := by norm_num [basis_pair]
    simp only [P,inner_add_right,inner_smul_right,h,show ⟪F 0,(w : E)⟫_ℂ = 0 from hxw,
      mul_zero,add_zero]
  have hww : ⟪(w : E),(w : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,w.2]
  have hwP : ⟪(w : E),P⟫_ℂ = 0 := by
    simp only [P,inner_add_right,inner_smul_right,hww,mul_one,
      show ⟪(w : E),F 1⟫_ℂ = _ from imaginaryDirection_A F u v]
    ring
  have hN : P + (((-u : ℝ) : ℂ)*Complex.I) • (w : E) = F 1 := by
    simp [P,neg_mul,neg_smul]
  have hAY : ⟪F 1,Y⟫_ℂ = z₁ := frameLift_coord_one F _ _
  have hy : (⟪P + (((-u : ℝ) : ℂ)*Complex.I) • (w : E),Y⟫_ℂ).re = 0 := by
    rwa [hN,hAY]
  have hs' : Supports Q (x : E) (P + (((-u : ℝ) : ℂ)*Complex.I) • (w : E)) := hN.symm ▸ hS
  have hxy : ⟪(x : E),Y⟫_ℂ = 1 := frameLift_zero_coord F z₁ z₂
  have hout := tight_ray_chord_pairing hQ hxw hxP hwP (-u) hε hZ hs'
    ((frameLift_mem F _ _).mpr hz) hxy hy
  have hwY : ⟪(w : E),Y⟫_ℂ = -(u : ℂ)*Complex.I*z₁ + -(v : ℂ)*Complex.I*z₂ := by
    have hBY : ⟪F 2,Y⟫_ℂ = z₂ := frameLift_coord_two F _ _
    change ⟪imaginaryDirection F u v,Y⟫_ℂ = _
    simp only [imaginaryDirection,inner_add_left,inner_smul_left,hAY,hBY]
    apply Complex.ext <;>
      simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,zero_sub,mul_one] <;>
      ring
  obtain ⟨hη,hξ,_⟩ := tight_mirror_nonzero hreal ha hbelow
  rw [hN,hAY,hwY] at hout
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,hreal,mul_zero,zero_mul,
    sub_zero,zero_sub,add_zero,zero_add,neg_zero,mul_one,neg_mul] at hout
  have hzero : z₁.im*(v*z₂.re) = 0 := by linear_combination -hout
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hη)).resolve_right hξ

/-- The final fiber contradiction uses an actual affine short join
from a sufficiently small point of the imaginary first axis. -/
theorem imaginary_axis_fiber_contradiction {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E)
    (hMirror : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ Q →
      0 < (mirrorDenominator z₁ z₂).re ∧ (mirrorCoordinates z₁ z₂).1 ≤ 0)
    {r η ξ ζ : ℝ}
    (hr : 0 < r*ξ*ζ) (hd : 0 < 1+r*η)
    (hR : framePoint F ((r : ℂ)*Complex.I) 0 ∈ Q)
    (hY : framePoint F ((η : ℂ)*Complex.I) ((ξ : ℂ)+(ζ : ℂ)*Complex.I) ∈ Q) : False := by
  let d := 1+r*η
  let f (t : ℝ) := (1-t)*r+t*η
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hF : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f t*ξ*ζ := by
    have he : f 0*ξ*ζ = r*ξ*ζ := by simp [f]
    have ht : ContinuousAt (fun t => f t*ξ*ζ) 0 :=
      (hf.continuousAt.mul continuousAt_const).mul continuousAt_const
    exact (ht.tendsto.eventually_const_lt (he.symm ▸ hr)).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,hpos⟩ := (hI.and hF).exists
  have hpair : ⟪frameLift F ((r : ℂ)*Complex.I) 0,
        frameLift F ((η : ℂ)*Complex.I) ((ξ : ℂ)+(ζ : ℂ)*Complex.I)⟫_ℂ = (d : ℂ) := by
    rw [frameLift_inner]
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,star_zero,
      zero_mul,add_zero,d,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
    linear_combination -(r : ℂ) * (η : ℂ) * Complex.I_mul_I
  have hm := frame_affine_segment hQ F hR hY hd hpair ht.1 ht.2
  have hfirst : ((1-t : ℝ) : ℂ)*((r : ℂ)*Complex.I)+(t : ℂ)*((η : ℂ)*Complex.I)
      = (f t : ℂ)*Complex.I := by dsimp [f]; push_cast; ring
  rw [hfirst,mul_zero,zero_add] at hm
  obtain ⟨hA,hneg⟩ := hMirror _ _ hm
  let a := mirrorDenominator ((f t : ℂ)*Complex.I) ((t : ℂ)*((ξ : ℂ)+(ζ : ℂ)*Complex.I))
  have ha : 0 < ‖a‖+a.re := add_pos_of_nonneg_of_pos (norm_nonneg _) hA
  have him : a.im = 2*t^2*ξ*ζ := by
    simp only [a,mirrorDenominator,pow_two,Complex.add_im,Complex.add_re,Complex.one_im,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,zero_sub,add_zero,zero_add,mul_one]
    ring
  change (((f t : ℂ)*Complex.I).re + a.im/(‖a‖+a.re)*((f t : ℂ)*Complex.I).im) ≤ 0 at hneg
  simp only [him,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one] at hneg
  apply (not_lt_of_ge hneg)
  rw [div_mul_eq_mul_div]
  apply div_pos _ ha
  have ht2 : 0 < t^2 := sq_pos_of_pos ht.1
  nlinarith only [mul_pos ht2 hpos]

#print axioms mirror_frame_mem
#print axioms imaginary_fiber_axis
#print axioms imaginary_axis_fiber_contradiction

/-- A supporting line of the real slice supplies a genuine projective
normal, by applying the mirror test to small radial points. -/
theorem reflected_support_from_real_slice {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E) (h0 : framePoint F 0 0 ∈ Q)
    (hsmall : ∀ p ∈ Q, fsDist (framePoint F 0 0) p < Real.pi/4)
    (hreflect : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ Q → framePoint F (star z₁) (star z₂) ∈ Q)
    (hreal : ∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ Q → x ≤ 0) :
    Supports Q (F 0) (F 1) := by
  apply supports_of_chart_nonpos
  intro p hp
  let z₁ := chartCoordinate (F 0) (F 1) p
  let z₂ := chartCoordinate (F 0) (F 2) p
  have hh := hsmall p hp
  rw [framePoint_origin] at hh
  have he : framePoint F z₁ z₂ = p := framePoint_of_nonorthogonal F p (hh.trans (by linarith [Real.pi_pos]))
  have hz : framePoint F z₁ z₂ ∈ Q := he ▸ hp
  have hpair : ⟪frameLift F 0 0,frameLift F z₁ z₂⟫_ℂ = 1 := by
    rw [frameLift_inner]; simp
  apply radial_mirror_support z₁ z₂
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hI] with t ht
  have hq := frame_affine_segment hQ F h0 hz (d := 1) zero_lt_one (by simpa only [Complex.ofReal_one] using hpair) ht.1 ht.2
  simp only [mul_zero,zero_add] at hq
  have hA := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ hq))
  exact hreal _ _ (mirror_frame_mem hQ F hq (hreflect _ _ hq) hA)

/-- An interior chord through an extreme point of the real mirror
slice becomes two-sided imaginary in the recentered chart. -/
theorem real_slice_chord_imaginary {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E)
    (hsmall : ∀ p ∈ Q, fsDist (framePoint F 0 0) p < Real.pi/4)
    (hreflect : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ Q → framePoint F (star z₁) (star z₂) ∈ Q)
    (hext : ∀ a b : ℝ, framePoint F (a : ℂ) (b : ℂ) ∈ Q →
      framePoint F (-a : ℝ) (-b : ℝ) ∈ Q → a = 0 ∧ b = 0)
    {V : UnitLift E} (hV : ⟪F 0,(V : E)⟫_ℂ = 0) {t : ℝ}
    (ht : 0 < t) (ht' : t < Real.pi/2)
    (hp : ray (circleLift (frameUnit F 0) V hV t) ∈ Q)
    (hm : ray (circleLift (frameUnit F 0) V hV (-t)) ∈ Q) :
    (⟪F 1,(V : E)⟫_ℂ).re = 0 ∧ (⟪F 2,(V : E)⟫_ℂ).re = 0 := by
  let z₁ := (Real.tan t : ℂ)*⟪F 1,(V : E)⟫_ℂ
  let z₂ := (Real.tan t : ℂ)*⟪F 2,(V : E)⟫_ℂ
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht'⟩
  have htan : 0 < Real.tan t := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])) hc
  have hz : framePoint F z₁ z₂ ∈ Q := (frame_circle_coords F hV hc.ne').symm ▸ hp
  have hz' : framePoint F (-z₁) (-z₂) ∈ Q := by
    have he := frame_circle_coords F hV (show Real.cos (-t) ≠ 0 by simpa only [Real.cos_neg] using hc.ne')
    rw [Real.tan_neg,Complex.ofReal_neg,neg_mul,neg_mul] at he
    exact he.symm ▸ hm
  have h₁ := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ hz))
  have h₂ := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ hz'))
  have hw := mirror_frame_mem hQ F hz (hreflect _ _ hz) h₁
  have hw' := mirror_frame_mem hQ F hz' (hreflect _ _ hz') h₂
  rw [mirrorCoordinates_neg] at hw'
  have hout := hext _ _ hw (by simpa only [Prod.fst_neg,Prod.snd_neg] using hw')
  have hzero : mirrorCoordinates z₁ z₂ = (0,0) := Prod.ext hout.1 hout.2
  obtain ⟨hA,hB⟩ := (mirror_origin_fiber h₁).mp hzero
  simp only [z₁,z₂,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hA hB
  exact ⟨(mul_eq_zero.mp hA).resolve_left htan.ne',(mul_eq_zero.mp hB).resolve_left htan.ne'⟩

/-- A two-sided imaginary chord cannot coexist with a tight point
whose mirror projection is strictly below the real support. -/
theorem imaginary_fiber_excludes_tight {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E) {u v : ℝ}
    (hW : ‖imaginaryDirection F u v‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hZ : let w : UnitLift E := ⟨imaginaryDirection F u v,hW⟩
          ∀ t ∈ Icc (-ε) ε, ray (circleLift (frameUnit F 0) w (imaginaryDirection_x F u v) t) ∈ Q)
    (hS : Supports Q (F 0) (F 1))
    (hMirror : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ Q →
      0 < (mirrorDenominator z₁ z₂).re ∧ (mirrorCoordinates z₁ z₂).1 ≤ 0)
    {z₁ z₂ : ℂ} (hz : framePoint F z₁ z₂ ∈ Q) (hreal : z₁.re = 0)
    (hbelow : (mirrorCoordinates z₁ z₂).1 < 0) : False := by
  let η := z₁.im
  let ξ := z₂.re
  let ζ := z₂.im
  have ha := (hMirror _ _ hz).1
  obtain ⟨hη,hξ,hζ⟩ := tight_mirror_nonzero hreal ha hbelow
  have hv := imaginary_fiber_axis hQ F hW hε hZ hS hz hreal ha hbelow
  have hwv : imaginaryDirection F u v = ((u : ℂ)*Complex.I) • F 1 := by simp [imaginaryDirection,hv]
  have hu : u ≠ 0 := by intro he; rw [hwv,he] at hW; simp at hW
  let δ := min ε (Real.pi/4)
  have hδ : 0 < δ := lt_min hε (by linarith [Real.pi_pos])
  let w : UnitLift E := ⟨imaginaryDirection F u v,hW⟩
  have hc (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,min_le_right ε (Real.pi/4),Real.pi_pos],
      by linarith [ht.2,min_le_right ε (Real.pi/4),Real.pi_pos]⟩
  let R (t : ℝ) := Real.tan t*u
  have hAxis (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      framePoint F ((R t : ℂ)*Complex.I) 0 ∈ Q := by
    have h := hZ t ⟨by linarith [ht.1,min_le_left ε (Real.pi/4)],by linarith [ht.2,min_le_left ε (Real.pi/4)]⟩
    have he := frame_circle_coords F (V := w) (imaginaryDirection_x F u v) (hc t ht).ne'
    have h₁ : ⟪F 1,(w : E)⟫_ℂ = ((u : ℂ)*Complex.I) := by
      change ⟪F 1,imaginaryDirection F u v⟫_ℂ = _
      simp [hwv,inner_smul_right,basis_pair]
    have h₂ : ⟪F 2,(w : E)⟫_ℂ = 0 := by
      change ⟪F 2,imaginaryDirection F u v⟫_ℂ = _
      simp [hwv,inner_smul_right,basis_pair,show (2 : Fin 3) ≠ 1 by decide]
    rw [h₁,h₂,mul_zero,← mul_assoc,← Complex.ofReal_mul] at he
    exact he.symm ▸ h
  have hcont : ContinuousAt R 0 :=
    ((Real.continuousAt_tan (x := 0)).mpr (by simp)).mul continuousAt_const
  have hR₀ : R 0 = 0 := by simp [R]
  have hlimit : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1+R t*η := by
    have h : ContinuousAt (fun t : ℝ => 1+R t*η) 0 :=
      continuousAt_const.add (hcont.mul continuousAt_const)
    exact h.tendsto.eventually_const_lt (by simpa only [hR₀,zero_mul,add_zero] using (zero_lt_one : (0:ℝ)<1))
  have hsome : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 δ ∧ 0 < 1+R t*η ∧ 0 < 1+R (-t)*η := by
    have hlimit' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1+R (-t)*η :=
      (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
        simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto) hlimit
    filter_upwards [Ioo_mem_nhdsGT hδ,nhdsWithin_le_nhds hlimit,nhdsWithin_le_nhds hlimit'] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨t,ht,hdt,hdt'⟩ := hsome.exists
  have ht' : t ∈ Ioo (-δ) δ := ⟨by linarith [ht.1],ht.2⟩
  have ht'' : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have htan : 0 < Real.tan t := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,min_le_right ε (Real.pi/4),Real.pi_pos])) (hc t ht')
  have hprod : R t*ξ*ζ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htan.ne' hu) hξ) hζ
  have hY₁ : z₁ = (η : ℂ)*Complex.I := by apply Complex.ext <;> simp [η,hreal,Complex.mul_re,Complex.mul_im]
  have hY₂ : z₂ = (ξ : ℂ)+(ζ : ℂ)*Complex.I := by apply Complex.ext <;> simp [ξ,ζ,Complex.mul_re,Complex.mul_im]
  rw [hY₁,hY₂] at hz
  by_cases he : 0 < R t*ξ*ζ
  · exact imaginary_axis_fiber_contradiction hQ F hMirror he hdt (hAxis t ht') hz
  · have he' : 0 < R (-t)*ξ*ζ := by
      have hh := lt_of_le_of_ne (le_of_not_gt he) hprod
      simp only [R,Real.tan_neg,neg_mul] at *
      linarith only [hh]
    exact imaginary_axis_fiber_contradiction hQ F hMirror he' hdt' (hAxis (-t) ht'') hz

#print axioms reflected_support_from_real_slice
#print axioms real_slice_chord_imaginary
#print axioms imaginary_fiber_excludes_tight

/-- If the recentered first supporting point belongs to the finite hull,
the old support is strict on all generators and the hull contains a
nontrivial imaginary second-axis interval. -/
theorem reflected_hull_first_contact {G : Set (ℙ ℂ E)}
    (F : OrthonormalBasis (Fin 3) ℂ E) (o : ℙ ℂ E) {ρ : ℝ}
    (hρ : 4*ρ < Real.pi/2)
    (htrap : ∀ p ∈ HullStageDescent.hull chordInterp G, fsDist o p ≤ ρ)
    (h0 : framePoint F 0 0 ∈ HullStageDescent.hull chordInterp G)
    (hreflect : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ HullStageDescent.hull chordInterp G →
      framePoint F (star z₁) (star z₂) ∈ HullStageDescent.hull chordInterp G)
    (hreal : ∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ HullStageDescent.hull chordInterp G → x ≤ 0)
    (hext : ∀ a b : ℝ, framePoint F (a : ℂ) (b : ℂ) ∈ HullStageDescent.hull chordInterp G →
      framePoint F (-a : ℝ) (-b : ℝ) ∈ HullStageDescent.hull chordInterp G → a = 0 ∧ b = 0)
    (hG : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ G → (mirrorCoordinates z₁ z₂).1 < 0) :
    (∀ p ∈ G, (chartCoordinate (F 0) (F 1) p).re < 0) ∧
      ∃ y : ℝ, 0 < y ∧ framePoint F 0 ((y : ℂ)*Complex.I) ∈ HullStageDescent.hull chordInterp G := by
  let H := HullStageDescent.hull chordInterp G
  let x := frameUnit F 0
  have hQ : ShortConvex H := chordHull_shortConvex _
  have hρ₀ : 0 ≤ ρ := (fsDist_nonneg _ _).trans (htrap _ h0)
  have hx : ray x ∈ H := (framePoint_origin F) ▸ h0
  have hdist : ∀ p ∈ H, ∀ q ∈ H, fsDist p q < Real.pi/4 := by
    intro p hp q hq
    have ht := fsDist_triangle p o q
    rw [fsDist_comm p o] at ht
    linarith [htrap p hp,htrap q hq]
  have hsmall : ∀ p ∈ H, fsDist (framePoint F 0 0) p < Real.pi/4 :=
    fun p hp => hdist _ h0 _ hp
  have hS := reflected_support_from_real_slice hQ F h0 hsmall hreflect hreal
  have hMirror (z₁ z₂ : ℂ) (hz : framePoint F z₁ z₂ ∈ H) :
      0 < (mirrorDenominator z₁ z₂).re ∧ (mirrorCoordinates z₁ z₂).1 ≤ 0 := by
    have hden := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ hz))
    exact ⟨hden,hreal _ _ (mirror_frame_mem hQ F hz (hreflect _ _ hz) hden)⟩
  have hxG : ray x ∉ G := by
    intro hn
    have he := hG 0 0 (by rwa [framePoint_origin])
    simp [mirrorCoordinates] at he
  obtain ⟨W,hW,l,r,hlpi,hl,hr,hrpi,hchord⟩ := centered_hull_chord hx hxG
    (fun p hp q hq => (hdist p hp q hq).trans (by linarith [Real.pi_pos]))
  let e := min (-l) r / 2
  have he : 0 < e := half_pos (lt_min (neg_pos.mpr hl) hr)
  have hepi : e < Real.pi/2 := by
    dsimp [e]; linarith [min_le_right (-l) r,Real.pi_pos]
  have hI (t : ℝ) (ht : t ∈ Icc (-e) e) : ray (circleLift x W hW t) ∈ H := by
    apply hchord
    have hl' := min_le_left (-l) r
    have hr' := min_le_right (-l) r
    dsimp only [e] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hWr := real_slice_chord_imaginary hQ F hsmall hreflect hext hW he hepi
    (hI e ⟨by linarith,le_rfl⟩) (hI (-e) ⟨le_rfl,by linarith⟩)
  let u := (⟪F 1,(W : E)⟫_ℂ).im
  let v := (⟪F 2,(W : E)⟫_ℂ).im
  have hWu : ⟪F 1,(W : E)⟫_ℂ = (u : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [u,hWr.1,Complex.mul_re,Complex.mul_im]
  have hWv : ⟪F 2,(W : E)⟫_ℂ = (v : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [v,hWr.2,Complex.mul_re,Complex.mul_im]
  have hWe : (W : E) = imaginaryDirection F u v := by
    apply F.repr.injective
    ext i
    simp only [OrthonormalBasis.repr_apply_apply]
    fin_cases i
    · exact hW.trans (imaginaryDirection_x F u v).symm
    · change ⟪F 1,(W : E)⟫_ℂ = _
      rw [hWu]
      norm_num [imaginaryDirection,inner_add_right,inner_smul_right,basis_pair,show (1 : Fin 3) ≠ 2 by decide]
    · change ⟪F 2,(W : E)⟫_ℂ = ⟪F 2,imaginaryDirection F u v⟫_ℂ
      rw [hWv]
      norm_num [imaginaryDirection,inner_add_right,inner_smul_right,basis_pair,show (2 : Fin 3) ≠ 1 by decide]
  have hN : ‖imaginaryDirection F u v‖ = 1 := hWe ▸ W.2
  have hgen : G ⊆ H := fun p hp => mem_iUnion.mpr ⟨0,hp⟩
  have hstrict : ∀ p ∈ G, (chartCoordinate (F 0) (F 1) p).re < 0 := by
    intro p hp
    let z₁ := chartCoordinate (F 0) (F 1) p
    let z₂ := chartCoordinate (F 0) (F 2) p
    have hdist' := (hsmall p (hgen hp)).trans (by linarith [Real.pi_pos] : Real.pi/4 < Real.pi/2)
    rw [framePoint_origin] at hdist'
    have hpt : framePoint F z₁ z₂ = p := framePoint_of_nonorthogonal F p hdist'
    have hpQ : framePoint F z₁ z₂ ∈ H := hpt ▸ hgen hp
    have hbelow := hG z₁ z₂ (hpt ▸ hp)
    have hnp : z₁.re ≤ 0 := by
      have hY := hS _ ((frameLift_mem F _ _).mpr hpQ)
      simpa only [rayPair,frameLift_zero_coord,frameLift_coord_one,star_one,mul_one] using hY
    refine lt_of_le_of_ne hnp fun hEq => ?_
    have hwEq : (⟨imaginaryDirection F u v,hN⟩ : UnitLift E) = W := Subtype.ext hWe.symm
    exact imaginary_fiber_excludes_tight hQ F hN he
      (fun t ht => by simpa only [hwEq] using hI t ht) hS hMirror hpQ hEq hbelow
  refine ⟨hstrict,?_⟩
  have hc : 0 < Real.cos e := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hepi⟩
  have htan : 0 < Real.tan e := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi he (by linarith [Real.pi_pos])) hc
  have hu : u = 0 := by
    by_contra hne
    let p := ray (circleLift x W hW e)
    have hp : p ∈ H := hI e ⟨by linarith,le_rfl⟩
    have hY := frame_circle_coords F hW hc.ne'
    have hco := (framePoint_coords F ((Real.tan e : ℂ)*⟪F 1,(W : E)⟫_ℂ)
      ((Real.tan e : ℂ)*⟪F 2,(W : E)⟫_ℂ)).1
    rw [hY,hWu] at hco
    change chartCoordinate (F 0) (F 1) p = _ at hco
    have hAx : ⟪F 1,(x : E)⟫_ℂ = 0 := by norm_num [x,frameUnit,basis_pair]
    have hr' : (chartCoordinate (F 0) (F 1) p).re = 0 := by
      rw [hco]
      simp [Complex.mul_re,Complex.mul_im]
    have hs' : 0 < u*(chartCoordinate (F 0) (F 1) p).im := by
      rw [hco]
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
      nlinarith only [mul_pos htan (sq_pos_of_ne_zero hne)]
    obtain ⟨z,hz,hz₀,_⟩ := signed_hull_generator hQ hρ htrap hgen hx hAx hS hp hr' hs'
    exact (hstrict z hz).ne hz₀
  have hv : v ≠ 0 := by intro hv; rw [hu,hv] at hN; simp [imaginaryDirection] at hN
  have haxis (t : ℝ) (ht : t ∈ Icc (-e) e) (hct : Real.cos t ≠ 0) :
      framePoint F 0 (((Real.tan t*v : ℝ) : ℂ)*Complex.I) ∈ H := by
    have h := frame_circle_coords F hW hct
    rw [hWu,hWv,hu,Complex.ofReal_zero,zero_mul,mul_zero,← mul_assoc,← Complex.ofReal_mul] at h
    exact h.symm ▸ hI t ht
  by_cases hpos : 0 < v
  · exact ⟨_,mul_pos htan hpos,haxis e ⟨by linarith,le_rfl⟩ hc.ne'⟩
  · have hneg : v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hv
    have hprod : 0 < Real.tan (-e)*v := by rw [Real.tan_neg]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr htan) hneg
    exact ⟨_,hprod,haxis (-e) ⟨le_rfl,by linarith⟩ (by simpa only [Real.cos_neg] using hc.ne')⟩

#print axioms reflected_hull_first_contact

end KKM.FubiniStudy
