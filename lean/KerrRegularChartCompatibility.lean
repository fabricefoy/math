import KerrMetricEuclidean
import KerrRegularInclusion

open KKM KKM.Kerr KKM.KerrQuotient
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

noncomputable def collapsedBL (q : X) : KerrCollapsed :=
  (Complex.mk (Real.sqrt (q 1-rPlus)*Real.cos (rate*q 0))
      (Real.sqrt (q 1-rPlus)*Real.sin (rate*q 0)),
    middleWrite (q 2,q 3+twist*q 0))

theorem fullExteriorBlow_project (p : ClosedKerrOrbit) (q : X)
    (hq : p.val = project period (2*Real.pi) twist q) (hx : q 2*q 2 < 1) :
    fullExteriorBlow p = collapsedBL q := by
  have hp : 2*Real.pi / period = rate := by
    apply (div_eq_iff period_pos.ne').2
    calc
      _ = period * rate := period_rate.symm
      _ = _ := mul_comm _ _
  have ht : AddCircle.homeomorphCircle period_pos.ne' (q 0 : AddCircle period) =
      Circle.exp (rate*q 0) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, hp]
  have hs : 2*Real.pi / (2*Real.pi) = 1 := div_self (by positivity)
  have hφ : AddCircle.homeomorphCircle (by positivity : 2*Real.pi ≠ 0)
      ((q 3+twist*q 0 : ℝ) : AddCircle (2*Real.pi)) = Circle.exp (q 3+twist*q 0) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, hs, one_mul]
  have hx' : (project period (2*Real.pi) twist q).2.2.1 = q 2 := rfl
  have hr' : (project period (2*Real.pi) twist q).2.1 = q 1 := rfl
  apply Prod.ext
  · change polarBlowdown (⟨Real.sqrt (p.val.2.1-rPlus),_⟩,
      AddCircle.homeomorphCircle period_pos.ne' p.val.1) = _
    simp only [hq, hr']
    change polarBlowdown (⟨Real.sqrt (q 1-rPlus),_⟩,
      AddCircle.homeomorphCircle period_pos.ne' (q 0)) = _
    rw [ht]
    apply Complex.ext
    · change (((Real.sqrt (q 1-rPlus) : ℝ) : ℂ) * (Circle.exp _ : ℂ)).re = _
      rw [Circle.coe_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re]
      simp [collapsedBL]
    · change (((Real.sqrt (q 1-rPlus) : ℝ) : ℂ) * (Circle.exp _ : ℂ)).im = _
      rw [Circle.coe_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im]
      simp [collapsedBL]
  · apply Subtype.ext
    change (polarBlowdown (angularRadiusNN
      ⟨p.val.2.2.1,p.property.2⟩,
      AddCircle.homeomorphCircle (by positivity : 2*Real.pi ≠ 0) p.val.2.2.2),
      p.val.2.2.1) = (middleWrite (q 2,q 3+twist*q 0)).val
    rw [middleWrite_val _ hx]
    simp only [hq, hx']
    change (polarBlowdown (angularRadiusNN ⟨q 2,_⟩,
      AddCircle.homeomorphCircle (by positivity : 2*Real.pi ≠ 0)
        ((q 3+twist*q 0 : ℝ) : AddCircle (2*Real.pi))), q 2) = _
    rw [hφ]
    apply Prod.ext
    · apply Complex.ext
      · change ((((Real.sqrt (1-(q 2)^2) : ℝ) : ℂ) *
          (Circle.exp _ : ℂ)).re = _)
        rw [Circle.coe_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re]
        simp [diskFromMiddle, pow_two]
      · change ((((Real.sqrt (1-(q 2)^2) : ℝ) : ℂ) *
          (Circle.exp _ : ℂ)).im = _)
        rw [Circle.coe_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im]
        simp [diskFromMiddle, pow_two]
    · rfl

theorem regularInclusion_project (p : RegularOrbit) (q : X)
    (hq : (p : KerrOrbit) = project period (2*Real.pi) twist q)
    (hx : q 2*q 2 < 1) : regularInclusion p = collapsedBL q := by
  have hp := (KerrQuotient.regularOrbits_eq_image)
  have hr : rPlus ≤ (p : KerrOrbit).2.1 := by
    have h : (p : KerrOrbit) ∈ (regularOrbits : Set KerrOrbit) := p.property
    rw [hp] at h
    obtain ⟨z,hz,he⟩ := h
    rw [← he]
    exact hz.1.le
  have hh : (p : KerrOrbit).2.2.1 ∈ Icc (-1 : ℝ) 1 := by
    have he : (p : KerrOrbit).2.2.1 = q 2 := congrArg (fun z : KerrOrbit => z.2.2.1) hq
    rw [he]
    constructor <;> nlinarith
  change fullExteriorBlow ⟨(p : KerrOrbit),hr,hh⟩ = _
  exact fullExteriorBlow_project _ q hq hx

#print axioms fullExteriorBlow_project
#print axioms regularInclusion_project
end KKM.KerrBolt
